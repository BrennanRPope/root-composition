/-
JunkFix: finding the junk values a statement can reach.

`analyzeType` walks an elaborated statement. Each binder it passes becomes a local hypothesis, so a
use deep inside sees every hypothesis in scope there: the theorem's own binders, the left side of
an implication, the other half of an `∧`, the branch condition of an `if`, and `i ∈ s` inside
`∑ i ∈ s` and `∏ i ∈ s`. A use is reported only when one of its guards is not proved from those,
first by matching a hypothesis, then by a short list of tactics run under a small heartbeat budget.
-/
module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Util.CollectFVars
public meta import JunkFix.Rules

public meta section

open Lean Meta Elab Term

namespace JunkFix

register_option linter.junkFix.tactics : String := {
  defValue := "assumption | omega | positivity | norm_num | fun_prop"
  descr := "JunkFix: tactics tried, in order, to prove a guard before reporting it (separated by ` | `). \
    A tactic the file's imports don't provide is skipped."
}

register_option linter.junkFix.heartbeats : Nat := {
  defValue := 20000
  descr := "JunkFix: heartbeat budget (in thousands) for each tactic attempt on a guard."
}

/-- A guard that the hypotheses in scope don't prove. -/
structure Missing where
  guard : Guard
  /-- The guard as source text, ready to paste. -/
  text : String
  /-- User names of the variables it mentions. -/
  vars : Array Name
  /-- All its variables are bound in the declaration's own signature (so the fix can go there). -/
  sigBound : Bool

/-- One junk-prone use the statement can reach. -/
structure Finding where
  site : Site
  /-- The use as text. -/
  text : String
  missing : Array Missing

/-- `0 < x`, `0 ≤ x`, `x ≠ 0`, `b ≤ a` and the hypotheses that prove each one at a glance. -/
def variants (g : Expr) : MetaM (Array Expr) := do
  let g ← whnfR g
  let mut out := #[g]
  match g.getAppFn.constName?, g.getAppArgs with
  | some ``Not, #[eq] =>                      -- `x ≠ 0` unfolds to `¬ x = 0`
    if let some (α, x, z) := eq.eq? then
      out := out.push (← mkAppM ``Ne #[z, x])
      try out := out.push (← mkAppM ``LT.lt #[z, x]) catch _ => pure ()
      try out := out.push (← mkAppM ``LT.lt #[x, z]) catch _ => pure ()
      try out := out.push (← mkAppM `NeZero #[x]) catch _ => pure ()
      let _ := α
  | some ``LE.le, #[_, _, a, b] =>
    try out := out.push (← mkAppM ``LT.lt #[a, b]) catch _ => pure ()
  | _, _ => pure ()
  return out

/-- Is `e` a numeral `n` with `n > 0`? -/
def posLit? (e : Expr) : Bool :=
  match e.nat? with
  | some n => n > 0
  | none => match e.rawNatLit? with
    | some n => n > 0
    | none => false

/-- `0 < 3`, `3 ≠ 0`, `0 ≤ 3`: settled without tactics. -/
def litGuard (g : Expr) : MetaM Bool := do
  let g ← whnfR g
  match g.getAppFn.constName?, g.getAppArgs with
  | some ``Not, #[eq] =>
    if let some (α, x, _) := eq.eq? then return posLit? x && (← charZero α)
    return false
  | some ``LT.lt, #[_, _, _, x] => return posLit? x
  | some ``LE.le, #[_, _, z, x] => return posLit? x || (z.nat? == some 0 && x.nat?.isSome)
  | _, _ => return false

/-- The hypotheses in scope, with `∧` split and `autoParam`/`optParam` wrappers removed. -/
def hypTypes : MetaM (Array Expr) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    let mut todo := [t.cleanupAnnotations]
    while !todo.isEmpty do
      let t := todo.head!
      todo := todo.tail!
      match t.and? with
      | some (p, q) => todo := p :: q :: todo
      | none => out := out.push t
  return out

/-- Does some hypothesis in scope state the guard (or something that gives it at a glance)? -/
def matchesHyp (g : Expr) (extra : Array Expr := #[]) : MetaM Bool := do
  let vs ← variants g
  let hs := (← hypTypes) ++ extra
  withNewMCtxDepth <| withReducible do
    for h in hs do
      for v in vs do
        if ← isDefEq h v then return true
    -- a `[NeZero x]` instance in scope
    for v in vs do
      if v.isAppOf `NeZero then
        if (← synthInstance? v).isSome then return true
    return false

/-- Try to prove `goal` with one tactic, given as text. Nothing it does survives. -/
def tryTactic (goal : Expr) (tac : String) : TermElabM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | return false
  let hb := linter.junkFix.heartbeats.get (← getOptions)
  withoutModifyingState do
    tryCatchRuntimeEx
      -- The budget counts from now: the command has already spent heartbeats elaborating.
      (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) do
        let mv ← mkFreshExprMVar goal
        let gs ← Tactic.run mv.mvarId! (Tactic.evalTactic stx)
        unless gs.isEmpty do return false
        let pf ← instantiateMVars mv
        return !pf.hasExprMVar && (pf.find? (·.isSorry)).isNone)
      (fun _ => return false)

def tacticList (opts : Options) : List String :=
  (linter.junkFix.tactics.get opts).splitOn " | " |>.map (fun t => t.trimAscii.toString)
    |>.filter (· ≠ "")

/-- Does the guard hold here? -/
partial def guardHolds (g : Expr) (discharge : Bool) : TermElabM Bool := do
  if ← litGuard g then return true
  if ← matchesHyp g then return true
  if discharge then
    for t in tacticList (← getOptions) do
      if ← tryTactic g t then return true
    -- On ℕ, `1 ≤ x` is `0 < x`, which `positivity` proves (`1 ≤ 2 ^ n`).
    let g' ← whnfR g
    if g'.isAppOfArity ``LE.le 4 && (← whnfR g'.getAppArgs[0]!).isConstOf ``Nat &&
        g'.getAppArgs[2]!.nat? == some 1 then
      return ← guardHolds (← mkAppM ``LT.lt #[mkNatLit 0, g'.getAppArgs[3]!]) discharge
  return false

def ppOpts (o : Options) : Options :=
  o |>.setBool `pp.coercions.types true |>.setBool `pp.unicode.fun true
    |>.setBool `pp.mvars false |>.set `format.width (1000 : Nat)

def ppText (e : Expr) : MetaM String :=
  withOptions ppOpts do return toString (← ppExpr e)

structure Ctx where
  /-- Names bound in the declaration's own signature (before its colon). -/
  sigNames : Array Name
  discharge : Bool

structure St where
  findings : Array Finding := #[]
  /-- The hypotheses the fix will add to the signature, strongest kept, duplicates dropped. -/
  planned : Array Missing := #[]
  /-- Guards on variables bound inside the statement (no signature fix; counted for the cost). -/
  inner : Array String := #[]

abbrev M := ReaderT Ctx (StateRefT St TermElabM)

/-- Does hypothesis `h` give guard `g` at a glance? -/
def gives (h g : Expr) : MetaM Bool := do
  let vs ← variants g
  withNewMCtxDepth <| withReducible do
    for v in vs do
      if ← isDefEq h v then return true
    return false

/-- Add a signature hypothesis to the plan, unless a planned one already gives it; drop planned
ones it gives (so `0 < x` replaces an earlier `x ≠ 0`). -/
def plan (m : Missing) : M Unit := do
  let st ← get
  for p in st.planned do
    if ← gives p.guard.prop m.guard.prop then return
  let mut kept := #[]
  for p in st.planned do
    unless ← gives m.guard.prop p.guard.prop do kept := kept.push p
  set { st with planned := kept.push m }

def record (s : Site) : M Unit := do
  let ctx ← read
  if let some w := s.whole then
    if s.guards.size > 1 || !(s.guards.any (·.prop == w)) then
      if ← guardHolds w ctx.discharge then return
  let mut missing := #[]
  for g in s.guards do
    unless ← guardHolds g.prop ctx.discharge do
      let fvs := (collectFVars {} (← instantiateMVars g.prop)).fvarIds
      -- Type variables and instances (often from `variable`) are not what the guard is about.
      let fvs ← fvs.filterM fun f => do
        let d ← f.getDecl
        return !d.binderInfo.isInstImplicit && !(← whnfR d.type).isSort
      let vars ← fvs.mapM fun f => return (← f.getDecl).userName
      let sigBound := vars.all fun n => !n.hasMacroScopes && ctx.sigNames.contains n
      -- With no variable in it, a guard like `2 ≠ 0` must name its type, or it reads as ℕ.
      let text ← if fvs.isEmpty then withOptions (·.setBool `pp.numericTypes true) (ppText g.prop)
        else ppText g.prop
      missing := missing.push { guard := g, text, vars, sigBound }
  if missing.isEmpty && !s.guards.isEmpty then return
  for m in missing do
    if m.sigBound then plan m
    else unless (← get).inner.contains m.text do modify fun st => { st with inner := st.inner.push m.text }
  let f : Finding := { site := s, text := ← ppText s.expr, missing }
  modify fun st => { st with findings := st.findings.push f }

/-- The membership proposition `i ∈ s`, whichever argument order `Membership.mem` has. -/
def memProp (s i : Expr) : MetaM (Option Expr) := do
  try return some (← mkAppM ``Membership.mem #[s, i]) catch _ =>
  try return some (← mkAppM ``Membership.mem #[i, s]) catch _ => return none

partial def visit (e : Expr) : M Unit := do
  match e with
  | .forallE n t b bi =>
    visit t
    withLocalDecl n bi t fun x => visit (b.instantiate1 x)
  | .lam n t b bi =>
    visit t
    withLocalDecl n bi t fun x => visit (b.instantiate1 x)
  | .letE n t v b _ =>
    visit t; visit v
    withLetDecl n t v fun x => visit (b.instantiate1 x)
  | .mdata _ b => visit b
  | .proj _ _ b => visit b
  | .app .. => visitApp e
  | _ => pure ()
where
  visitApp (e : Expr) : M Unit := do
    let fn := e.getAppFn
    let args := e.getAppArgs
    -- `if c then t else f`: `t` sees `c`, `f` sees `¬c`
    if fn.isConstOf ``ite && args.size == 5 then
      visit args[1]!
      withLocalDeclD `h args[1]! fun _ => visit args[3]!
      withLocalDeclD `h (mkNot args[1]!) fun _ => visit args[4]!
      return
    -- `p ∧ q`: the statement asserts `p`, so `q` may use it
    if fn.isConstOf ``And && args.size == 2 then
      visit args[0]!
      withLocalDeclD `h args[0]! fun _ => visit args[1]!
      return
    -- `∑ i ∈ s, f i` and `∏ i ∈ s, f i`: the body sees `i ∈ s`
    if (fn.isConstOf `Finset.sum || fn.isConstOf `Finset.prod) && args.size == 5 then
      let s := args[3]!
      visit s
      if let .lam n t b bi := args[4]! then
        withLocalDecl n bi t fun i => do
          if let some mem ← memProp s i then
            withLocalDeclD `hmem mem fun _ => visit (b.instantiate1 i)
          else visit (b.instantiate1 i)
        return
    if let some s ← detect e then record s
    let info ← getFunInfoNArgs fn args.size
    for i in [:args.size] do
      if h : i < info.paramInfo.size then
        let pi := info.paramInfo[i]
        if pi.isInstImplicit || pi.isImplicit || pi.isStrictImplicit then continue
      visit args[i]!
    unless fn.isConst do visit fn

/-- Every junk-prone use the statement `type` can reach, with the guards still missing, and the
plan of hypotheses that removes them. -/
def analyzeType (type : Expr) (sigNames : Array Name) (discharge : Bool) : TermElabM St := do
  let ((), out) ← ((visit type).run { sigNames, discharge }).run {}
  return out

end JunkFix
