/-
  Unit tests for 9.2.5.9.1.4, the filling rule in every layer: every way of interleaving two words, layer aggregates with a 1 in front,
  and the even steps of a curve. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_4__FillEveryLayer
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

/-- The letter that two letters make when they land on each other: 5 for each of the first, 1 for each of the second. -/
private def meet (first second : Nat) : Nat := 5 * first + second

-- 1 and 2 either way round, 12 + 21, and twice the merged letter 7.
#guard interleaveSum 2 meet [1] digits [2] = 47
#guard interleaveAfter 2 meet 1 [] (fun F word => F word) digits [2] = 47
-- 123 + 132 + 312 = 567. Landing on the 1 leaves 8, 2, and landing on the 2 leaves 1, 13, read as 23.
#guard interleaveSum 0 meet [1, 2] digits [3] = 567
#guard interleaveSum 2 meet [1, 2] digits [3] = 567 + 2 * (82 + 23)
#guard interleaveSum 2 meet [1] digits [2, 3] = 123 + 213 + 231 + 2 * (73 + 28)
-- Two words of two: six ways without a landing, six with one, and one with two.
#guard interleaveSum 0 meet [1, 2] digits [3, 4] = 1234 + 1324 + 1342 + 3124 + 3142 + 3412
#guard interleaveSum 1 meet [1, 2] digits [3, 4] = 13578 + (824 + 842 + 392 + 234 + 144 + 324) + 94
#guard interleaveSum 10 meet [1, 2] digits [3, 4] = 13578 + 10 * 2760 + 100 * 94
#guard interleaveAfter 10 meet 1 [2] (interleaveSum 10 meet [2]) digits [3, 4] = 13578 + 10 * 2760 + 100 * 94
-- With an empty word there is nothing to interleave.
#guard (interleaveSum 2 meet [] digits [1, 2], interleaveSum 2 meet [1, 2] digits [], interleaveSum 2 meet [] digits []) = (12, 12, 0)

-- Cut 1 and 2 in every way: 1·22 + 5·8 + 2·17 + 6·3.
#guard cutBoth (fun u v => 1 + digits u + 2 * digits v) (fun u v => 3 + 5 * digits u + 7 * digits v) [1] [2] = 114
-- And 1, 3 against 2: 1·82 + 5·68 + 2·32 + 6·18 + 14·17 + 18·3.
#guard cutBoth (fun u v => 1 + digits u + 2 * digits v) (fun u v => 3 + 5 * digits u + 7 * digits v) [1, 3] [2] = 886

-- The walk goes right 5 and up 2 in all, with faces 8 and 30 on dial 2 (page 9.2.5.9.1): its slope is 1 in front, then twice each entry.
#guard [[], [0], [1], [0, 1], [1, 0]].map ((layerAggregatesThroughCorners 2 walkCorner 3).slope 2) = [1, 10, 4, 16, 60]

-- One step of 3 on dial 2: its slope is 6 at one letter and 0 at two, and 6·6 is six times the merged letter's 6, not five times.
example : Interleaves 6 (fun _ _ => 0) ((step fun _ : Fin 1 => (3 : Int)).slope 2) := step_interleaves (by decide)
example : ¬ Interleaves 5 (fun _ _ => 0) ((step fun _ : Fin 1 => (3 : Int)).slope 2) := fun h => absurd (h.mul [0] [0]) (by decide)
-- 0 at every word multiplies by interleaving, but it has no 1 in front.
example : ¬ Interleaves 6 (fun _ _ => 0) (fun _ : List (Fin 1) => (0 : Int)) := fun h => absurd h.one (by decide)
-- The relation that composing keeps says the same of a step: on dial 2 its weight is 6, and not 5.
example : (composeKeepsInterleaving 2 6 fun _ _ : Fin 1 => 0).rel (step fun _ => (3 : Int)) () := step_interleaves (by decide)
example : ¬ (composeKeepsInterleaving 2 5 fun _ _ : Fin 1 => 0).rel (step fun _ => (3 : Int)) () :=
  fun h => absurd (Interleaves.mul h [0] [0]) (by decide)

-- A word read as one letter: 2·3·3, and 1 for no letters.
#guard ([[0, 1, 1], [1], []].map (productOfDirections fun direction => if direction = 0 then 2 else 3) : List Int) = [18, 3, 1]

-- t² from 0 to 2 in four even steps: every step is 1/2 across, and it climbs 1/4, 3/4, 5/4, 7/4.
#guard [0, 1, 2, 3].map (fun t => (squareCurve.evenStep 2 t false, squareCurve.evenStep 2 t true)) =
  [(1 / 2, 1 / 4), (1 / 2, 3 / 4), (1 / 2, 5 / 4), (1 / 2, 7 / 4)]
-- From 1/2 to 1 in two even steps: 1/4 across each, and up from 1/4 to 9/16 and on to 1.
#guard [0, 1].map (fun t => (middlePart.evenStep 1 t false, middlePart.evenStep 1 t true)) = [(1 / 4, 5 / 16), (1 / 4, 7 / 16)]
