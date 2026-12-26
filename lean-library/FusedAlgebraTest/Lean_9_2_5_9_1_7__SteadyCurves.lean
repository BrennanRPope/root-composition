/-
  Unit tests for 9.2.5.9.1.7, what a curve that keeps moving grows: half strides, totals over directions, paired words, and the reading of a
  walk step by step. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_7__SteadyCurves
import FusedAlgebraTest.SmallCurves

open Moves Moves.Layers SmallCurves

/-- The corners of the small walk as fractions. -/
def walkPlace (t direction : Nat) : Fraction := walkCorner t direction

#guard (inTwoStrides [(false, fun _ : Fin 1 => (3 : Int)), (true, fun _ => 5)]).map (fun s => (s.1, s.2 0)) = [(false, 3), (false, 3), (true, 5), (true, 5)]

-- 2 and 3 · 3, a direction named twice counted twice, and nothing over no directions.
#guard ([[0, 1], [0, 1, 1], []].map (overDirections · (stepBy 2 3)) : List Int) = [5, 8, 0]
-- 2·5 + 3·(−7).
#guard dot [0, 1] (stepBy 2 3) (stepBy 5 (-7)) = (-11 : Int)

-- Pairs of the letters 1 and 2: 11 + 22, then 1111 + 1122 + 2211 + 2222. One more for each word that is read.
#guard [0, 1, 2].map (pairedTotal [1, 2] · fun word => (digits word : Int) + 1) = [1, 33 + 2, 6666 + 4]
#guard inEqualPairs [1, 2, 3] = [1, 1, 2, 2, 3, 3]

-- The small walk's steps: right 2 and up 1, left 1 and up 3, right 4 and down 2.
#guard [0, 1, 2].map (fun t => (stepOf walkPlace t 0, stepOf walkPlace t 1)) = [(2, 1), (-1, 3), (4, -2)]

-- Its reading at strength 2. The size and the needle: 1 and 0, 0; then 1 and 4, 2; then 1 + 2·(−4 + 6) and 4 − 2, 2 + 6; then 5 + 2·(8 − 16)
-- and 2 + 2·5·4, 8 − 2·5·2.
#guard [0, 1, 2, 3].map (fun s => let reading := develop [0, 1] 2 (stepOf walkPlace) s; (reading.1, reading.2 0, reading.2 1)) =
  [(1, 0, 0), (1, 4, 2), (5, 2, 8), (-11, 42, -12)]

-- Two more steps on top of 1, 2, 3, 4: before the second step 2, 1, before the third 2 − 2, 1 + 6, and the steps meet them at −2 + 3 and −14.
#guard [0, 1, 2, 3].map (twoMore [0, 1] (stepOf walkPlace) fun t => (t : Fraction) + 1) = [0, 0, 1, -13]
-- Up to the fourth step, with the walk going round again. None more is the quantity itself, 5. Two more: before the fourth step 2 − 2 + 12 and
-- 1 + 6 − 6, so 2·12 + 1 on top of the −13. Four more, by all four steps: 1 from the first two, then 4·2 − 2·1.
#guard [0, 1, 2].map (fun n => twoMoreTimes [0, 1] (fun t => stepOf walkPlace (t % 3)) n (fun t => (t : Fraction) + 1) 4) = [5, 12, 6]

example : Within (3 : Fraction) 3 := by unfold Within; decide
example : Within (-3 : Fraction) 3 := by unfold Within; decide
example : ¬ Within (4 : Fraction) 3 := by unfold Within; decide
example : ¬ Within (-4 : Fraction) 3 := by unfold Within; decide
