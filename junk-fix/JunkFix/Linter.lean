/-
JunkFix: the linter.

For each theorem, one warning that counts the junk values its statement can reach, names each one,
and gives the fix: the exact hypotheses to add after the last binder of the signature. The same
fix comes three ways:

* in the warning text, for people;
* as a "Try this" suggestion, which the editor offers as a one-click code action;
* as one line starting `junkfix:` followed by JSON, for scripts (`tools/junkfix.py` applies
  every such line and rebuilds).

Opt-in: importing `JunkFix` registers the linter, and `set_option linter.junkFix true` (or
`weak.linter.junkFix = true` in a lakefile) turns it on. It only ever warns.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.TryThis
public meta import Lean.Linter.Basic
public meta import JunkFix.Analyze

public meta section

open Lean Meta Elab Term Command

namespace JunkFix

register_option linter.junkFix : Bool := {
  defValue := false
  descr := "JunkFix: warn when a theorem's statement can reach a junk value (x / 0 = 0, \
    Real.log 0 = 0, truncated ℕ subtraction, ...), with the exact hypotheses that remove it."
}

register_option linter.junkFix.style : String := {
  defValue := "auto"
  descr := "JunkFix: how the fix writes each new hypothesis. `auto` (default): \
    `(hx : 0 < x := by positivity)`, which proves itself at most call sites; `plain`: `(hx : 0 < x)`."
}

register_option linter.junkFix.defs : Bool := {
  defValue := false
  descr := "JunkFix: also check the types and bodies of definitions, not only theorem statements."
}

register_option linter.junkFix.discharge : Bool := {
  defValue := true
  descr := "JunkFix: try tactics (linter.junkFix.tactics) on a guard before reporting it."
}

/-- Does the file's environment parse this tactic? (`positivity` needs Mathlib.) -/
def tacticAvailable (env : Environment) (tac : String) : Bool :=
  (Parser.runParserCategory env `tactic tac).toOption.isSome

/-- The hypothesis name for a guard: `hx` for a guard on `x`, `hab` on `a` and `b`. -/
def hypName (vars : Array Name) (taken : Array String) : String := Id.run do
  let base := "h" ++ String.join (vars.toList.map fun n => n.eraseMacroScopes.toString)
  let base := if base == "h" then "hjunk" else base
  let mut n := base
  while taken.contains n do n := n ++ "'"
  return n

/-- The text of one new binder. -/
def binderText (env : Environment) (style : String) (name : String) (m : Missing) : String :=
  match style, m.guard.tactic with
  | "auto", some t =>
    if tacticAvailable env t then s!"({name} : {m.text} := by {t})" else s!"({name} : {m.text})"
  | _, _ => s!"({name} : {m.text})"

/-- Names bound before the colon of a signature. -/
partial def binderNames (stx : Syntax) : Array Name :=
  go stx #[]
where
  go (s : Syntax) (acc : Array Name) : Array Name := Id.run do
    let mut acc := acc
    for c in s.getArgs do
      if c.isAtom && (c.getAtomVal == ":" || c.getAtomVal == ":=") then return acc
      if c.isIdent then acc := acc.push c.getId
      else acc := go c acc
    return acc

/-- The theorem's signature syntax: the place after which new binders go, and the names already bound. -/
structure SigInfo where
  anchor : Syntax
  names : Array Name

def sigInfo? (cmd : Syntax) : Option SigInfo := do
  let declId ← cmd.find? (·.isOfKind ``Lean.Parser.Command.declId)
  let sig ← cmd.find? fun s =>
    s.isOfKind ``Lean.Parser.Command.declSig || s.isOfKind ``Lean.Parser.Command.optDeclSig
  let binders := sig[0].getArgs
  let names := binders.foldl (fun acc b => acc ++ binderNames b) #[]
  let anchor := if binders.isEmpty then declId else binders.back!
  return { anchor, names }

/-- A fix as data: insert `text` at `pos`. -/
structure Edit where
  pos : Position
  text : String

def posJson (p : Position) : List (String × Json) := [("line", toJson p.line), ("col", toJson p.column)]

/-- The report for one declaration: the message, the edit, the JSON line. -/
structure Report where
  decl : Name
  st : St
  edit? : Option Edit
  binders : Array String
  /-- Characters the fix adds (the cost in verbosity). -/
  chars : Nat
  /-- Characters of the signature as written, from the name to the end of the statement. -/
  sigChars : Nat := 0

def Report.toJson (r : Report) (file : String) (declPos? : Option Position) : Json :=
  let sites := r.st.findings.map fun f => Json.mkObj [
      ("code", Json.str f.site.code), ("kind", Json.str f.site.kind),
      ("use", Json.str f.text), ("convention", Json.str f.site.convention),
      ("missing", Json.arr (f.missing.map (Json.str ·.text))),
      ("fixable", Json.bool (f.site.guards.size > 0 && f.missing.all (·.sigBound))),
      ("manual", if f.site.guards.isEmpty then Json.str f.site.manualFix else Json.null)]
  let edits := match r.edit? with
    | some e => #[Json.mkObj (posJson e.pos ++ [("insert", Json.str e.text)])]
    | none => #[]
  Json.mkObj ([("tool", Json.str "junkfix"), ("v", Lean.toJson (1 : Nat)),
    ("decl", Json.str r.decl.toString), ("file", Json.str file)] ++
    (match declPos? with | some p => [("at", Json.mkObj (posJson p))] | none => []) ++
    [("count", Lean.toJson r.st.findings.size), ("sites", Json.arr sites),
     ("edits", Json.arr edits), ("hypotheses", Lean.toJson r.binders.size),
     ("inner", Json.arr (r.st.inner.map Json.str)), ("chars", Lean.toJson r.chars),
     ("sigChars", Lean.toJson r.sigChars)])

def Report.message (r : Report) : MessageData := Id.run do
  let n := r.st.findings.size
  let mut m := m!"`{r.decl}` can reach {n} junk value{if n == 1 then "" else "s"}:"
  for f in r.st.findings do
    m := m ++ m!"\n  [{f.site.code}] `{f.text}`: {f.site.convention}"
    if f.site.guards.isEmpty then m := m ++ m!"\n         fix: {f.site.manualFix}"
  if !r.binders.isEmpty then
    let hs := " ".intercalate r.binders.toList
    m := m ++ m!"\nFix: add {hs} after the last binder."
  if !r.st.inner.isEmpty then
    let gs := ", ".intercalate (r.st.inner.toList.map (s!"`{·}`"))
    m := m ++ m!"\nAlso needed, inside the statement where the variable is bound: {gs}."
  return m

/-- Analyze one declaration and build its report. `sig?` is its signature, when we have the syntax. -/
def reportFor (declName : Name) (sig? : Option SigInfo) : TermElabM (Option Report) := do
  let env ← getEnv
  let opts ← getOptions
  let some info := env.find? declName | return none
  let isThm := info matches .thmInfo _
  let checkDefs := linter.junkFix.defs.get opts
  unless isThm || (checkDefs && info matches .defnInfo _) do return none
  let sigNames := sig?.map (·.names) |>.getD #[]
  let discharge := linter.junkFix.discharge.get opts
  let mut st ← analyzeType info.type sigNames discharge
  if checkDefs then
    if let some v := info.value? then
      unless isThm do
        let st2 ← analyzeType v sigNames discharge
        st := { st with findings := st.findings ++ st2.findings, inner := st.inner ++ st2.inner }
  if st.findings.isEmpty then return none
  let style := linter.junkFix.style.get opts
  let mut taken := sigNames.map (·.toString)
  let mut binders := #[]
  for m in st.planned do
    let n := hypName m.vars taken
    taken := taken.push n
    binders := binders.push (binderText env style n m)
  let chars := binders.foldl (fun c b => c + b.length + 1) 0
  let edit? ← match sig? with
    | some s =>
      match s.anchor.getTailPos? with
      | some p =>
        if binders.isEmpty then pure none
        else pure (some { pos := (← getFileMap).toPosition p,
                          text := String.join (binders.toList.map (" " ++ ·)) : Edit })
      | none => pure none
    | none => pure none
  return some { decl := privateToUserName declName, st, edit?, binders, chars }

/-- Declarations a command introduced: a `TermInfo` binder whose expression is the constant. -/
def newDecls (trees : PersistentArray InfoTree) : Array Name := Id.run do
  let mut out := #[]
  for t in trees do
    out := out ++ (t.collectNodesBottomUp fun _ i _ acc =>
      match i with
      | .ofTermInfo ti => if ti.isBinder && ti.expr.isConst then ti.expr.constName! :: acc else acc
      | _ => acc).toArray
  return out

def junkFixLinter : Linter where
  run := withSetOptionIn fun stx => do
    unless Linter.getLinterValue linter.junkFix (← Linter.getLinterOptions) do return
    if (← get).messages.hasErrors then return
    let decls := (newDecls (← getInfoTrees)).filter fun n => !n.isInternal
    let decls := decls.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
    -- Module files can elaborate the header out of reach of the info trees: fall back to the name.
    let decls ← if !decls.isEmpty then pure decls else do
      let some idStx := stx.find? (·.isOfKind ``Lean.Parser.Command.declId) | return
      let id := idStx[0].getId
      let env ← getEnv
      let ns ← getCurrNamespace
      let cands := [ns ++ id, id, mkPrivateName env (ns ++ id), mkPrivateName env id]
      match cands.find? env.contains with
      | some n => pure #[n]
      | none => return
    if decls.isEmpty then return
    let sig? := if decls.size == 1 then sigInfo? stx else none
    let file ← getFileName
    for d in decls do
      let some r ← liftTermElabM (reportFor d sig?) | continue
      let ref := (stx.find? (·.isOfKind ``Lean.Parser.Command.declId)).getD stx
      let sigStx? := stx.find? fun s =>
        s.isOfKind ``Lean.Parser.Command.declSig || s.isOfKind ``Lean.Parser.Command.optDeclSig
      let src := (← getFileMap).source
      let sigChars := match ref.getPos?, sigStx?.bind (·.getTailPos?) with
        | some a, some b => (String.Pos.Raw.extract src a b).length
        | _, _ => 0
      let r := { r with sigChars }
      let declPos? := ref.getPos?.map (← getFileMap).toPosition
      let json := (r.toJson file declPos?).compress
      Linter.logLint linter.junkFix ref (r.message ++ m!"\njunkfix:{json}")
      if let some s := sig? then
        if let some e := r.edit? then
          let src := (← getFileMap).source
          if let (some a, some b) := (s.anchor.getPos?, s.anchor.getTailPos?) then
            let orig := String.Pos.Raw.extract src a b
            liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion s.anchor
              (orig ++ e.text : Lean.Meta.Tactic.TryThis.SuggestionText)
              (origSpan? := some s.anchor) (header := "Junk-free signature: ")

initialize addLinter junkFixLinter

end JunkFix
