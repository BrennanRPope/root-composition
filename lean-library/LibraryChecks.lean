/-
  LibraryChecks: the checks every build runs, written once for both Lean packages (Dec 25, 2026)
  ==============================================================================================

  The mathematics (this package) and the physics built on it (lean-causal-composition) are checked the same way. Each
  command below takes the module root it checks, so each package's own Check.lean is a short list of commands. Until
  Dec 25, 2026 they were written inside lean-library/Check.lean, for its one library.
-/
import Lean

open Lean Elab Command

/-
  Nothing from outside. A library may reach only Lean's own core, itself and the libraries named after it. The math
  library names none, so the build fails if a math file ever reaches the physics library, by whatever route (Lake
  already refuses it, since the math package does not know the physics one). The physics library names the math one.
-/
elab "#check_reaches_only " roots:ident+ : command => do
  let allowed := [`Init, `Std, `Lean, `LibraryChecks] ++ roots.toList.map (·.getId)
  let bad := (← getEnv).header.moduleNames.filter fun m => !allowed.contains m.getRoot
  if bad.isEmpty then
    logInfo m!"Only {roots.toList.map (·.getId)} and Lean's core are reached."
  else
    throwError m!"modules from outside {roots.toList.map (·.getId)} are reached (a math file must never import a physics one; see docs/MATH-AND-PHYSICS.md): {bad.toList.take 20}"

/-
  Every theorem in the library uses only Lean's three standard axioms (propext, Classical.choice, Quot.sound) and no
  `sorry`. Writes the list of theorems to build/theorems.tsv (module, name, axioms).
-/
elab "#check_library_theorems " root:ident : command => do
  let root := root.getId
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array String := #[]
  let mut bad : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless root.isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      unless ci matches ConstantInfo.thmInfo _ do continue
      if n.isInternalDetail then continue
      -- skip lemmas Lean generates itself (equation, match and constructor lemmas):
      -- only declarations written in a source file have a source range
      let some _ ← liftCoreM (findDeclarationRanges? n) | continue
      let axs ← liftCoreM (collectAxioms n)
      if axs.any (fun a => !ok.contains a) then bad := bad.push n
      rows := rows.push s!"{mod}\t{n}\t{", ".intercalate (axs.toList.map toString)}"
  let sorted := rows.qsort (· < ·)
  IO.FS.createDirAll "build"  -- build/ is gitignored, so a fresh clone may lack it
  IO.FS.writeFile "build/theorems.tsv" ("\n".intercalate sorted.toList ++ "\n")
  if bad.isEmpty then
    logInfo m!"{sorted.size} theorems, all using only the standard axioms, no sorry."
  else
    throwError m!"theorems using sorry or other axioms: {bad}"


/-
  Every library file is built and checked. build.sh compiles only what the root file reaches through its imports
  (directly or through other library files), so a file nothing imports would skip every check in this file.
  The root file (FusedAlgebra.lean, CausalComposition.lean) is the one list of a library's files.
-/
elab "#check_every_file_reached " root:ident : command => do
  let root := root.getId
  let env ← getEnv
  let loaded := env.header.moduleNames.map toString
  let mut missing : Array String := #[]
  for f in ← System.FilePath.walkDir (System.FilePath.mk root.toString) do
    unless f.extension == some "lean" do continue
    let m := ".".intercalate (f.withExtension "").components
    unless loaded.contains m do missing := missing.push m
  if missing.isEmpty then
    logInfo m!"Every file under {root}/ is reached from {root}.lean."
  else
    throwError m!"{missing.size} files under {root}/ are not imported by {root}.lean, so they were not built or checked (add an import line there): {missing.qsort (· < ·)}"


/-
  No real numbers in Root Composition Language (decided Dec 14, 2026, checked on every build). The language lives in
  the math library, so this command takes no root.

  Every declaration in the language's files (tree 9.2.5 and its pages, and 0.7 for the line `Aff` and its
  `slope` field) is followed through everything it uses, directly or through the lemmas it calls, down to Lean's own
  core. The check fails if any of them reaches a real-number or floating-point type (a name part `Real`, `NNReal`,
  `ENNReal`, `EReal`, `Complex`, `Float` or `Float32`) or anything outside Lean's core and this library (which is
  how Mathlib would show up). Moves that reach one today go in `tools/real_free_known.txt`, one Lean name a line,
  as the to-do list; a name on that list that no longer reaches real numbers fails too, so the list stays current.
  See docs/REAL-FREE.md.
-/
elab "#check_real_free" : command => do
  let env ← getEnv
  let isRcl (m : Name) : Bool :=
    let s := m.toString
    s.startsWith "FusedAlgebra.Foundations.Lean_9_2_5" || s == "FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept"
  let banned : List String := ["Real", "NNReal", "ENNReal", "EReal", "Complex", "Float", "Float32"]
  let okModule (m : Name) : Bool :=
    let r := m.getRoot
    r == `Init || r == `Std || r == `Lean || r == `FusedAlgebra
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let isBad (n : Name) : Bool :=
    n.components.any (fun c => banned.contains c.toString) ||
      (match modOf n with | some m => !okModule m | none => false)
  -- Root Composition Language's own declarations
  -- Tactic code (the automation that writes proofs, like try_moves) runs inside Lean's own elaborator, whose
  -- machinery uses Float for timing; it is code about proofs, not mathematics, so it is counted apart, not checked.
  let metaPrefixes : List Name := [`Lean.Expr, `Lean.Syntax, `Lean.TSyntax, `Lean.Meta, `Lean.Elab, `Lean.Core,
    `Lean.Macro, `Lean.MacroM, `Lean.ParserDescr, `Lean.TrailingParserDescr, `Lean.Parser, `IO, `EIO, `BaseIO]
  let isMetaCode (ci : ConstantInfo) : Bool :=
    ci.type.getUsedConstants.any (fun c => metaPrefixes.any (fun p => p.isPrefixOf c))
  let mut roots : Array Name := #[]
  let mut tacticCode : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless isRcl mod do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      if isMetaCode ci then tacticCode := tacticCode + 1; continue
      roots := roots.push n
  -- everything they reach, and who uses whom
  let mut seen : Std.HashSet Name := {}
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  let mut stack : Array Name := roots
  let mut bad : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isBad n then bad := bad.push n; continue
    let some ci := env.find? n | continue
    for d in ci.getUsedConstantsAsSet do
      usedBy := usedBy.insert d ((usedBy.getD d #[]).push n)
      unless seen.contains d do stack := stack.push d
  -- walk back from every bad name to the declarations that reach it
  let mut reaches : Std.HashMap Name Name := {}
  let mut back : Array (Name × Name) := bad.map (fun b => (b, b))
  while h : back.size > 0 do
    let (n, b) := back.back
    back := back.pop
    if reaches.contains n then continue
    reaches := reaches.insert n b
    for u in usedBy.getD n #[] do
      unless reaches.contains u do back := back.push (u, b)
  let known : List Name :=
    (← IO.FS.readFile "tools/real_free_known.txt").splitOn "\n"
      |>.map (fun l => String.ofList (l.toList.filter (fun c => !c.isWhitespace))) |>.filter (fun l => !l.isEmpty && !l.startsWith "#") |>.map String.toName
  let mut newBad : Array String := #[]
  let mut count : Nat := 0
  for n in roots do
    if n.isInternalDetail then continue
    match reaches.get? n with
    | some b => unless known.contains n do newBad := newBad.push s!"{n} (reaches {b})"
    | none => count := count + 1
  let stale := known.filter (fun n => !(reaches.contains n))
  unless newBad.isEmpty do
    throwError m!"Root Composition Language reaches real numbers (fix it, or list it in tools/real_free_known.txt as a to-do):\n{"\n".intercalate newBad.toList}"
  unless stale.isEmpty do
    throwError m!"tools/real_free_known.txt lists names that no longer reach real numbers (take them off): {stale}"
  logInfo m!"No real numbers: {count} Root Composition Language declarations checked down to Lean's core ({tacticCode} pieces of tactic code counted apart); {known.length} on the known list."


/-
  No choice (decided Dec 17, 2026: everything in Root Composition is constructive and does not rely on choice; a plain
  rule since Dec 22, 2026, when the last declarations that reached choice were rewritten or removed). Every declaration
  written in this library is followed through everything it uses, directly or through the lemmas it calls, down to
  Lean's own core. A declaration that reaches `Classical.choice` (through the axiom itself, excluded middle
  `Classical.em`, a proof by contradiction, `grind`, `omega`, or a core lemma that uses one of these) fails the build;
  there is no list of exceptions. `propext` and `Quot.sound` are allowed. Tactic code is counted apart, as in the
  real-free check. Any declarations found are written to build/choice-uses.txt and a count by page to
  build/choice-by-page.tsv. See docs/CHOICE-FREE.md.
-/
elab "#check_choice_free " root:ident : command => do
  let root := root.getId
  let env ← getEnv
  let metaPrefixes : List Name := [`Lean.Expr, `Lean.Syntax, `Lean.TSyntax, `Lean.Meta, `Lean.Elab, `Lean.Core,
    `Lean.Macro, `Lean.MacroM, `Lean.ParserDescr, `Lean.TrailingParserDescr, `Lean.Parser, `IO, `EIO, `BaseIO]
  let isMetaCode (ci : ConstantInfo) : Bool :=
    ci.type.getUsedConstants.any (fun c => metaPrefixes.any (fun p => p.isPrefixOf c))
  -- which constants reach Classical.choice, worked out once for everything (iterative, so deep chains are fine)
  let mut dep : Std.HashMap Name Bool := {}
  let mut roots : Array Name := #[]
  let mut modOf : Std.HashMap Name Name := {}
  let mut tacticCode : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless root.isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      -- private helpers count too: their stored names hold a module prefix that reads as internal, so it is taken off
      if ((privateToUserName? n).getD n).isInternalDetail then continue
      let some ci := env.find? n | continue
      let some _ ← liftCoreM (findDeclarationRanges? n) | continue
      if isMetaCode ci then tacticCode := tacticCode + 1; continue
      roots := roots.push n
      modOf := modOf.insert n mod
  for root in roots do
    if dep.contains root then continue
    let mut stack : Array (Name × Bool) := #[(root, false)]
    while h : stack.size > 0 do
      let (n, done) := stack.back
      stack := stack.pop
      if done then
        let mut r := n == ``Classical.choice
        if let some ci := env.find? n then
          for c in ci.getUsedConstantsAsSet do
            if dep.getD c false then r := true; break
        dep := dep.insert n r
      else
        if dep.contains n then continue
        dep := dep.insert n false
        stack := stack.push (n, true)
        if let some ci := env.find? n then
          for c in ci.getUsedConstantsAsSet do
            unless dep.contains c do stack := stack.push (c, false)
  let uses := (roots.filter (dep.getD · false)).map toString |>.qsort (· < ·)
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/choice-uses.txt" (String.join (uses.toList.map (· ++ "\n")))
  -- by page: module, declarations reaching choice, declarations in all
  let mut byMod : Std.HashMap Name (Nat × Nat) := {}
  for n in roots do
    let m := modOf.getD n .anonymous
    let (u, t) := byMod.getD m (0, 0)
    byMod := byMod.insert m (if dep.getD n false then u + 1 else u, t + 1)
  let pageRows := (byMod.toList.map fun (m, (u, t)) => s!"{m}\t{u}\t{t}").toArray.qsort (· < ·)
  IO.FS.writeFile "build/choice-by-page.tsv"
    ("module\tuses_choice\tdeclarations\n" ++ String.join (pageRows.toList.map (· ++ "\n")))
  unless uses.isEmpty do
    throwError m!"{uses.size} declarations reach Classical.choice (prove them without choice; see docs/CHOICE-FREE.md for what reaches it and the choice-free replacements): {uses.toList.take 50}"
  logInfo m!"Choice: none of the {roots.size} declarations reaches Classical.choice ({tacticCode} pieces of tactic code counted apart)."


/-
  No repeated facts (one proof per fact; decided Dec 14, 2026, checked since Dec 25, 2026). A theorem repeats an earlier one
  when it says the same thing: its whole statement is the earlier statement with its variables renamed or put in another
  order. The check looks in two places: at every library theorem that a proof cites, and at theorems whose statements are
  exactly the same term. A special case is not a repeat: a variable fixed (dial 2 where the earlier fact has any dial), or two
  variables made one. Neither is the same equation turned round. The same sentence with only more asked of it, a hypothesis
  added or a narrower kind of number (any field where the earlier fact has any ring), is a repeat: the earlier fact can be
  cited just as it is.

  The first library named is the one checked; the others are compared with it, so a physics theorem that repeats a math one
  is caught too. The build fails on a repeat, unless it is one of the older ones listed in the package's
  tools/repeated_facts_known.txt. That list only shrinks: a name on it that no longer repeats anything fails too. Two proofs
  of one fact that neither cite each other nor have exactly the same term as statement are not caught. See docs/LINTERS.md.
-/

/-- Whether the theorem S, on its own, already says what the theorem T says: S's statement, with T's own variables put in for
    S's, one for one, is T's statement, and T has every hypothesis that S asks for. Abbreviations are
    unfolded, other definitions are not. -/
def saysTheSame (S T : Name) : MetaM Bool := Meta.withReducible do
  let s ← getConstInfo S
  let t ← getConstInfo T
  Meta.forallTelescopeReducing t.type fun vars goal => do
    let (holes, kinds, says) ← Meta.forallMetaTelescopeReducing
      (s.instantiateTypeLevelParams (← Meta.mkFreshLevelMVars s.levelParams.length))
    unless ← Meta.isDefEq says goal do return false
    let mut variables : List Expr := []
    let mut hypotheses : List Expr := []
    for hole in holes, kind in kinds do
      if kind.isInstImplicit then continue
      if ← Meta.isProof hole then hypotheses := hole :: hypotheses else variables := hole :: variables
    -- each variable of S has to be one of T's own, and no two of them the same one, or T is a special case
    let renamed : MetaM Bool := do
      let values ← variables.mapM fun v => return (← instantiateMVars v).eta
      return values.all (·.isFVar) && values.eraseDups.length == values.length
    -- T has every hypothesis of S. Matching one can settle a variable that only the hypotheses mention, so every way is tried
    let rec granted : List Expr → MetaM Bool
      | [] => renamed
      | h :: rest => do
        let wanted ← instantiateMVars (← Meta.inferType h)
        vars.anyM fun v => do
          let before ← saveState
          if ← Meta.isDefEq (← Meta.inferType v) wanted <&&> granted rest then return true
          before.restore; return false
    granted hypotheses.reverse

elab "#check_no_repeated_facts " roots:ident+ : command => do
  let roots := roots.map (·.getId)
  let env ← getEnv
  -- every theorem with a source line: its module and its line
  let mut place : Std.HashMap Name (Nat × Nat) := {}
  let mut mine : Array Name := #[]
  let mut byStatement : Std.HashMap Expr (Array Name) := {}
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless roots.any (·.isPrefixOf mod) do continue
    let own := roots[0]!.isPrefixOf mod
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo t) := env.find? n | continue
      if ((privateToUserName? n).getD n).isInternalDetail then continue
      let some r ← liftCoreM (findDeclarationRanges? n) | continue
      place := place.insert n (i, r.range.pos.line)
      byStatement := byStatement.insert t.type ((byStatement.getD t.type #[]).push n)
      if own then mine := mine.push n
  -- what a module reaches through its imports
  let imported (i : Nat) : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut next := #[i]
    while h : next.size > 0 do
      let j := next.back
      next := next.pop
      for m in env.header.moduleData[j]!.imports do
        unless seen.contains m.module || !roots.any (·.isPrefixOf m.module) do
          seen := seen.insert m.module
          if let some j := env.getModuleIdx? m.module then next := next.push j
    return seen
  -- The first of several theorems with the same statement: the one that no other comes before, in another package, in an
  -- imported file or higher up in the same one. Files that don't import each other go by name, not by the order they load in.
  let firstOf (same : Array Name) : Option Name := do
    let placed := same.filterMap fun n => place[n]?.map fun (i, line) => (n, i, line, env.header.moduleNames[i]!)
    let earliest := placed.filter fun (_, i, line, m) =>
      let reached := imported i
      !placed.any fun (_, j, line', m') => reached.contains m' || (i == j && line' < line)
        || (roots[0]!.isPrefixOf m && !roots[0]!.isPrefixOf m')
    let (n, _) ← (earliest.qsort fun (_, _, _, a) (_, _, _, b) => a.lt b)[0]?
    return n
  let mut repeats : Array (String × Name) := #[]
  for n in mine do
    let some (.thmInfo t) := env.find? n | continue
    let same := byStatement.getD t.type #[]
    let mut first := if same.size > 1 then (firstOf same).filter (· != n) else none
    if first.isNone then
      for s in t.value.getUsedConstants do
        if s != n && place.contains s then
          if ← liftTermElabM (saysTheSame s n) then first := some s; break
    if let some s := first then repeats := repeats.push (toString n, s)
  let sorted := repeats.qsort (·.1 < ·.1)
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/repeated-facts.tsv" (String.join (sorted.toList.map fun (n, s) => s!"{n}\t{s}\n"))
  let known := ((← IO.FS.readFile "tools/repeated_facts_known.txt").splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let new := sorted.filter fun (n, _) => !known.contains n
  let gone := known.filter fun n => !sorted.any (·.1 == n)
  let withModule (n : Name) : String := s!"{(privateToUserName? n).getD n} ({(env.getModuleIdxFor? n).elim "" fun i => toString env.header.moduleNames[i]!})"
  unless new.isEmpty do
    throwError m!"{new.size} theorems say what an earlier one already says. Drop each one and cite the earlier fact in its place (one proof per fact; docs/LINTERS.md):\n{"\n".intercalate (new.toList.map fun (n, s) => s!"  {n} repeats {withModule s}")}"
  unless gone.isEmpty do
    throwError m!"no longer repeats, so take them off tools/repeated_facts_known.txt: {gone}"
  logInfo m!"Repeated facts: no new one ({known.length} older ones still listed in tools/repeated_facts_known.txt)."


/-
  Move and field docs (each move's docs give an explanation in plain words and a formal one; turned on Dec 17, 2026).
  For every move in docs/move-labels.tsv and every field in
  docs/fields.tsv, some declaration of that name (a theorem, a definition, or the tactic's syntax) must carry a doc
  comment with a plain-words part ("Plain words:", "In plain words:" or "Layman's:") and a formal part ("Formal:"
  or "Formally:"). Warning only. See docs/LINTERS.md.
-/
elab "#check_move_docs " root:ident : command => do
  let root := root.getId
  let env ← getEnv
  let firstCol (path : String) : IO (List String) := do
    return ((← IO.FS.readFile path).splitOn "\n").drop 1 |>.filter (· ≠ "") |>.map
      (fun l => String.ofList ((l.splitOn "\t").head!.toList.filter (fun c => c != '\r')))
  let moves := (← firstCol "../docs/move-labels.tsv").map (fun m => (m.replace " " "_").replace "-" "_")
  let fields ← firstCol "../docs/fields.tsv"
  let plain := ["Plain words:", "In plain words:", "Layman's:", "Layman:"]
  let formal := ["Formal:", "Formally:"]
  let has (d : String) (keys : List String) : Bool := keys.any (fun k => (d.splitOn k).length > 1)
  -- every documented declaration of the library, by its full name
  let mut docs : Array (String × String) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    unless root.isPrefixOf env.header.moduleNames[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternalDetail then continue
      if let some d ← liftCoreM (findDocString? env n) then docs := docs.push (n.toString, d)
  let mut missing : Array String := #[]
  let mut missingMoves : Nat := 0
  for (item, isMove) in moves.map (·, true) ++ fields.map (·, false) do
    -- a move may be written as a theorem, a family of theorems (name_suffix) or tactic syntax; a field as Type.field
    -- (tactic syntax gets a capitalised kind name, so moves match without case); a field passes on its own doc
    -- comment or on its structure's
    let parent := String.intercalate "." ((item.splitOn ".").dropLast)
    let fits (n : String) : Bool :=
      if isMove then (n.toLower.splitOn item.toLower).length > 1
      else n == item || n.endsWith ("." ++ item) || n == parent || n.endsWith ("." ++ parent)
    let found := docs.filter (fun (n, _) => fits n)
    unless found.any (fun (_, d) => has d plain && has d formal) do
      missing := missing.push (if found.isEmpty then s!"{item} (no doc comment found)" else item)
      if isMove then missingMoves := missingMoves + 1
  if missing.isEmpty then
    logInfo m!"Every move and field has a plain-words and a formal explanation ({moves.length} moves, {fields.length} fields)."
  else
    logWarning m!"{missingMoves} of {moves.length} moves and {missing.size - missingMoves} of {fields.length} fields lack a plain-words or a formal part in their doc comment: {missing}"


/-- Every theorem and definition of the libraries `roots` that rests on `piece`: it uses the piece in its statement or its proof, directly or
through others. What Lean records as used is what counts, never a comment. -/
def restingOn (env : Environment) (roots : List Name) (piece : Name) : Std.HashSet Name := Id.run do
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  for h : i in [0:env.header.moduleNames.size] do
    unless roots.any (·.isPrefixOf env.header.moduleNames[i]) do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      for d in ci.getUsedConstantsAsSet do usedBy := usedBy.insert d ((usedBy.getD d #[]).push n)
  let mut resting : Std.HashSet Name := {}
  let mut next := usedBy.getD piece #[]
  while h : next.size > 0 do
    let n := next.back
    next := next.pop
    if resting.contains n then continue
    resting := resting.insert n
    next := next ++ usedBy.getD n #[]
  return resting

/-- The rows of a table in docs/: no header line, no comments, every cell trimmed. -/
def tableRows (path : System.FilePath) : IO (List (List String)) := do
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter fun l => !l.trimAscii.isEmpty && !l.startsWith "#"
  return (lines.drop 1).map fun l => (l.splitOn "\t").map (·.trimAscii.toString)

/-- The page code a Lean file's name carries: `CausalComposition.Topics.Lean_3_3_3_4_5__Name` is 3.3.3.4.5. -/
def pageCode (module : Name) : Option (List Nat) :=
  match module with
  | .str _ s => if s.startsWith "Lean_" then (((s.drop 5).toString.splitOn "__").head!.splitOn "_").mapM (·.toNat?) else none
  | _ => none

/-- Whether a page belongs to a group: the group's own page and everything under it. A group written with a plus, 4.4.32+, takes in every
later page beside it too, so that the next one is in the group from the day it is made. -/
def inGroup (group : String) (page : List Nat) : Bool :=
  match (((group.takeWhile (· != '+')).toString).splitOn ".").mapM (·.toNat?) with
  | some code => if group.endsWith "+" then
      code.dropLast.isPrefixOf page && (match page[code.length - 1]? with | some n => code.getLast! ≤ n | none => false)
    else code.isPrefixOf page
  | none => false

/-
  Both sides. A piece that quantum theory and gravity are meant to share has to do a job for both, or the two halves of the
  work drift apart. docs/shared-pieces.tsv names each piece with one proved quantum result and one proved relativity result.
  This follows the proofs and fails unless each of the two really rests on the piece: a name in the table is never enough.

  A side that nothing proved fills yet is written `-`, with what it would take, and passes only while the piece is on
  tools/one_sided_known.txt. That list only shrinks: a piece whose two sides are filled has to come off.

  No piece is left out quietly. docs/shared-pieces-files.tsv names the page groups where shared pieces are made, and says for
  every Lean file in them whether it holds a piece, serves one side by design or is a link, which takes something from each side and isn't offered as a piece.
  A file it doesn't mention fails the build. Whether a job is a real one is for the reviewer (docs/REVIEW.md): a step that a proof never uses counts as resting on the piece. See docs/BOTH-SIDES.md.
  The theorems resting on each piece go to build/shared-pieces.tsv, which tools/both_sides_score.py reads.
-/
elab "#check_both_sides " roots:ident+ : command => do
  let roots := roots.toList.map (·.getId)
  let env ← getEnv
  let isTheorem (n : String) : Bool := env.find? n.toName matches some (.thmInfo _)
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!
  let known := ((← IO.FS.readFile "tools/one_sided_known.txt").splitOn "\n").map (·.trimAscii.toString) |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut wrong : Array String := #[]
  let mut missing : Array String := #[]
  let mut pieces : Array Name := #[]
  let mut table : Array String := #[]
  for row in ← tableRows "../docs/shared-pieces.tsv" do
    let [piece, page, quantum, quantumJob, relativity, relativityJob] := row
      | wrong := wrong.push s!"docs/shared-pieces.tsv: a row needs six cells: {row}"; continue
    unless isTheorem piece do wrong := wrong.push s!"{piece} is no theorem of the libraries"; continue
    if pieces.contains piece.toName then wrong := wrong.push s!"{piece} is listed twice"
    pieces := pieces.push piece.toName
    unless ((moduleOf piece.toName).bind pageCode).any fun code => ".".intercalate (code.map toString) == page do
      wrong := wrong.push s!"{piece} isn't in the Lean file of page {page}"
    let resting := restingOn env roots piece.toName
    table := table ++ (resting.toArray.filter fun n => env.find? n matches some (.thmInfo _)).map fun n => s!"{piece}\t{(privateToUserName? n).getD n}"
    let mut empty := false
    for (side, result, job) in [("quantum", quantum, quantumJob), ("relativity", relativity, relativityJob)] do
      if job.isEmpty then wrong := wrong.push s!"{piece}: say in plain words what its {side} side does, or what it would take"
      if result == "-" then
        empty := true
        if known.contains piece then missing := missing.push s!"{piece} has no {side} side yet: {job}"
        else wrong := wrong.push s!"{piece} serves one side only: its {side} side is missing"
      else if !isTheorem result then wrong := wrong.push s!"{piece}: its {side} result {result} is no theorem of the libraries"
      else if !resting.contains result.toName then wrong := wrong.push s!"{piece}: its {side} result {result} doesn't rest on it"
    if quantum == relativity && quantum != "-" then wrong := wrong.push s!"{piece}: one result can't stand for both sides"
    if !empty && known.contains piece then wrong := wrong.push s!"{piece} has both sides now, so take it off tools/one_sided_known.txt"
  for piece in known do
    unless pieces.contains piece.toName do wrong := wrong.push s!"{piece} is on tools/one_sided_known.txt and not in docs/shared-pieces.tsv"
  -- every Lean file in the page groups says what it is
  let files ← tableRows "../docs/shared-pieces-files.tsv"
  for row in files do unless row.length == 3 do wrong := wrong.push s!"docs/shared-pieces-files.tsv: a row needs three cells: {row}"
  let groups := files.filterMap fun | [code, "group", _] => some code | _ => none
  let said := files.filterMap fun | [code, kind, why] => if kind == "group" then none else some (code, kind, why) | _ => none
  let mut pages : Array String := #[]
  for module in env.header.moduleNames do
    unless roots.any (·.isPrefixOf module) do continue
    let some code := pageCode module | continue
    let page := ".".intercalate (code.map toString)
    pages := pages.push page
    if groups.any (inGroup · code) && !said.any (·.1 == page) then
      wrong := wrong.push s!"{module} isn't in docs/shared-pieces-files.tsv: say whether it holds a shared piece, serves one side or links the two"
  for (page, kind, why) in said do
    unless pages.contains page do wrong := wrong.push s!"docs/shared-pieces-files.tsv: page {page} has no Lean file in the libraries"
    unless ["piece", "quantum", "relativity", "link"].contains kind do wrong := wrong.push s!"docs/shared-pieces-files.tsv: page {page} is a {kind}, which is none of piece, quantum, relativity and link"
    if why.isEmpty then wrong := wrong.push s!"docs/shared-pieces-files.tsv: say why page {page} is a {kind}"
    let holds := pieces.any fun p => ((moduleOf p).bind pageCode).any fun code => ".".intercalate (code.map toString) == page
    if kind == "piece" && !holds then wrong := wrong.push s!"docs/shared-pieces-files.tsv: page {page} holds a piece, and docs/shared-pieces.tsv has none from it"
    if kind != "piece" && holds then wrong := wrong.push s!"docs/shared-pieces-files.tsv: page {page} is a {kind}, and docs/shared-pieces.tsv has a piece from it"
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/shared-pieces.tsv" (String.join ((table.qsort (· < ·)).toList.map (· ++ "\n")))
  unless wrong.isEmpty do throwError m!"Both sides (docs/BOTH-SIDES.md):\n{"\n".intercalate (wrong.toList.map ("  " ++ ·))}"
  let list := "\n".intercalate (missing.toList.map ("  MISS " ++ ·))
  logInfo m!"Both sides: {pieces.size} shared pieces, {pieces.size - known.length} with a proved quantum result and a proved relativity result that rest on them.{if list.isEmpty then "" else "\n" ++ list}"

/-
  Recipes read their core move. docs/move-labels.tsv sorts the moves into four lists, and a recipe names the core move
  it comes from. For each recipe this follows everything its Lean theorems use, directly or through the lemmas they
  call, and says whether the core move is among it. Warning only: a recipe may keep its own proof where the core would
  make it longer (page 9.2.5.9, "What didn't fit"). See docs/LINTERS.md.
-/
elab "#check_recipes " root:ident : command => do
  let root := root.getId
  let env ← getEnv
  let rows := ((← IO.FS.readFile "../docs/move-labels.tsv").splitOn "\n").drop 1 |>.filterMap fun l =>
    match l.splitOn "\t" with
    | [m, _, _, _, "recipe", _, core] => some (m, core.trimAscii.toString)
    | _ => none
  let underscored (m : String) : String := (m.replace " " "_").replace "-" "_"
  let mut library : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if root.isPrefixOf env.header.moduleNames[i] then
      library := library ++ env.header.moduleData[i]!.constNames.filter (!·.isInternalDetail)
  let named (m : String) : Array Name := library.filter fun n =>
    match n with | .str _ s => s.startsWith (underscored m) | _ => false
  let inLibrary : NameSet := library.foldl (·.insert ·) {}
  let mut own : Array String := #[]
  for (m, core) in rows do
    let goals := named core
    let mut seen : NameSet := {}
    let mut todo := (named m).toList
    let mut found := false
    while !found && !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if goals.contains n then found := true; break
      let some ci := env.find? n | continue
      for c in ci.getUsedConstantsAsSet.toList do
        -- internal helper lemmas are followed too, so a proof split into parts still counts
        if (inLibrary.contains c || c.isInternalDetail) && !seen.contains c then todo := c :: todo
    unless found do own := own.push s!"{m} (recipe of {core})"
  if own.isEmpty then
    logInfo m!"Every recipe's proof reads its core move ({rows.length} recipes)."
  else
    logWarning m!"{own.size} of {rows.length} recipes have a proof of their own instead of reading their core move: {own}"

