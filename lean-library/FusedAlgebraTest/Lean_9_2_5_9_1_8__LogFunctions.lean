/-
  Tests of Lean_9_2_5_9_1_8__LogFunctions: a log of steps taken and undone, compacted and counted.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_8__LogFunctions

open Moves.Layers

/-- Steps in the plane can be compared, direction by direction. -/
local instance : DecidableEq (Fin 2 → Int) := decidableEqSteps [0, 1] (by decide)

private def east : Fin 2 → Int := fun i => if i = 0 then 1 else 0
private def north : Fin 2 → Int := fun i => if i = 1 then 1 else 0
private def nowhere : Fin 2 → Int := fun _ => 0

/-- An entry that takes a step, and one that undoes it. -/
private def take (v : Fin 2 → Int) : SignedStep Int (Fin 2) := (false, v)
private def undo (v : Fin 2 → Int) : SignedStep Int (Fin 2) := (true, v)

-- A step next to its own undo goes, whichever comes first, and so do pairs that meet once the ones between them have gone.
#guard compactLog [take east, undo east] = []
#guard compactLog [undo east, take east] = []
#guard compactLog [take east, take north, undo north, undo east] = []

-- With a step between them they stay: east, north, undo east is not just north, because order counts.
#guard compactLog [take east, take north, undo east] = [take east, take north, undo east]

-- The same step twice stays twice, a step of nothing goes, and an empty log stays empty.
#guard compactLog [take east, take east] = [take east, take east]
#guard compactLog [take east, take nowhere, take north] = [take east, take north]
#guard compactLog ([] : List (SignedStep Int (Fin 2))) = []

-- Net count: two taken and one undone make 1. One undone is −1, and a step of nothing counts 0.
#guard netStepCount [take east, take north, undo east] = 1
#guard netStepCount [undo east] = -1
#guard netStepCount [take nowhere] = 0
