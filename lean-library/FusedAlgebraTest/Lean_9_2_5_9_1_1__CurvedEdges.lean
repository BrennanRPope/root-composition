/-
  Tests of Lean_9_2_5_9_1_1__CurvedEdges: a meter that climbs at least as much as a height moves. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_1__CurvedEdges
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Layers

/-- Up 3, down 3, up 4, down 5. -/
private def height : Nat → Fraction
  | 0 => 0 | 1 => 3 | 2 => 0 | 3 => 4 | _ => -1

-- A meter that climbs 3 a step keeps the first two steps, up and down, but neither up 4 nor down 5.
example : IsTotalRise (fun t => 3 * (t : Fraction)) height 2 := by unfold IsTotalRise; decide
example : ¬ IsTotalRise (fun t => 3 * (t : Fraction)) height 3 := by unfold IsTotalRise; decide
example : ¬ IsTotalRise (fun t => 4 * (t : Fraction)) height 4 := by unfold IsTotalRise; decide
example : IsTotalRise (fun t => 5 * (t : Fraction)) height 4 := by unfold IsTotalRise; decide
-- Only the steps count, not how far they lead in all: 3 a step, four times up or four times down.
example : IsTotalRise (fun t => 3 * (t : Fraction)) (fun t => 100 + 3 * (t : Fraction)) 4 := by unfold IsTotalRise; decide
example : IsTotalRise (fun t => 3 * (t : Fraction)) (fun t => 100 - 3 * (t : Fraction)) 4 := by unfold IsTotalRise; decide
-- The height's own total rise, 3, 6, 10, 15, keeps every step, and a meter that falls keeps none.
example : IsTotalRise (fun | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 10 | _ => 15 : Nat → Fraction) height 4 := by unfold IsTotalRise; decide
example : ¬ IsTotalRise (fun t => -(3 * (t : Fraction))) height 2 := by unfold IsTotalRise; decide
-- Where the meter starts doesn't count, and over no steps any meter will do.
example : IsTotalRise (fun t => 7 + 3 * (t : Fraction)) height 2 := by unfold IsTotalRise; decide
example : IsTotalRise (fun t => -(t : Fraction)) height 0 := by unfold IsTotalRise; decide
