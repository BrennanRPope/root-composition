/-
  Lists the library's definitions that hand back a value, one line each: module, name, line. Run by
  tools/untested_definitions.py, which works out which of them no unit test uses. Left out, since there is no value to
  compare: theorems, conditions (a Prop), types, instances, tactic code, and what Lean writes by itself. Left out too: private
  definitions, which a test in another file can't use, and those marked `partial` or `opaque`, which Lean stores as
  constants that can't be unfolded, not as definitions.
-/
import FusedAlgebra

open Lean Meta Elab Command

/-- Lean's own machinery: a definition that takes or returns one of these is tactic or command code. -/
private def leanCodeNames : List Name := [`Lean.Expr, `Lean.Syntax, `Lean.TSyntax, `Lean.Meta, `Lean.Elab, `Lean.Core,
  `Lean.Macro, `Lean.MacroM, `Lean.ParserDescr, `Lean.TrailingParserDescr, `Lean.Parser, `IO, `EIO, `BaseIO]

run_cmd do
  let env ← getEnv
  for i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]!
    unless (`FusedAlgebra).isPrefixOf module do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.defnInfo d) := env.find? n | continue
      if isPrivateName n || n.isInternalDetail || env.isProjectionFn n then continue
      let some range ← liftCoreM (findDeclarationRanges? n) | continue
      if d.type.getUsedConstants.any (fun c => leanCodeNames.any (·.isPrefixOf c)) then continue
      if (← liftCoreM (isInstance n)) || (← liftCoreM (isInstance n.getPrefix)) then continue
      -- What Lean writes for a type sits at the type's own place in the file.
      if (← liftCoreM (findDeclarationRanges? n.getPrefix)).any (·.range.pos == range.range.pos) then continue
      let isValue ← liftTermElabM <| forallTelescopeReducing d.type fun _ t => return !t.isSort && !(← isProp t)
      if isValue then IO.println s!"{module}\t{n}\t{range.range.pos.line}"
