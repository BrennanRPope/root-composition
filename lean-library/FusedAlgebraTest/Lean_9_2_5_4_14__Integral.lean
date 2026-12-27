/-
  Tests of Lean_9_2_5_4_14__Integral: boxes that halve, left sums, and the area under a curve as a bracket. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_14__Integral

open Moves Moves.Limits Moves.Limits.Integral SmallBrackets

/-! ## The boxes -/

#guard [0, 1, 2, 3].map (boxWidth (2 : Fraction) 5) = [3, 3 / 2, 3 / 4, 3 / 8]
#guard [0, 1, 2, 3].map boxCount = [1, 2, 4, 8]
-- Four boxes from 2 to 5 have five edges, the last at 5. Below 0 the edges still go to the right.
#guard [0, 1, 2, 3, 4].map (boxPoint (2 : Fraction) 5 2) = [2, 11 / 4, 7 / 2, 17 / 4, 5]
#guard [0, 1, 2].map (boxPoint (-3 : Fraction) (-1) 1) = [-3, -2, -1]

/-! ## Left sums

t² from 2 to 5: one box 3 wide is 4 high at its left edge. Two boxes 3/2 wide are 4 and 49/4 high, and four boxes 3/4 wide are 64/16,
121/16, 196/16 and 289/16 high. -/

#guard [0, 1, 2].map (leftSum (fun t : Fraction => t * t) 2 5) = [12, 195 / 8, 1005 / 32]
-- 7·3 times half the box width: 3/2, then 3/4 and 3/8.
#guard [0, 1, 2].map (errBar (2 : Fraction) 5 7) = [63 / 2, 63 / 4, 63 / 8]

/-! ## A bound on the slope -/

/-- A line through 0 with slope m. -/
private def lineThroughZero (m t : Fraction) : Fraction := m * t

-- A line of slope 3 changes by at most 3 times the distance, going up or going down, and by more than 2 times.
example : SlopeBound (lineThroughZero 3) 1 4 3 := fun x y _ _ _ => by unfold lineThroughZero; constructor <;> constructive_linarith
example : SlopeBound (lineThroughZero (-3)) 1 4 3 := fun x y _ _ _ => by unfold lineThroughZero; constructor <;> constructive_linarith
example : ¬ SlopeBound (lineThroughZero 3) 1 4 2 := fun h => absurd (h 1 2 (by decide) (by decide) (by decide)).1 (by decide)
example : ¬ SlopeBound (lineThroughZero (-3)) 1 4 2 := fun h => absurd (h 1 2 (by decide) (by decide) (by decide)).2 (by decide)

/-- Slope 1 from 1 to 2, and slope 5 before and after. -/
private def slopeFiveOutside (t : Fraction) : Fraction := if t < 1 then 5 * t - 4 else if 2 < t then 5 * t - 8 else t

-- Only the points from 1 to 2 are asked. One more on either side, and slope 1 is too little.
example : SlopeBound slopeFiveOutside 1 2 1 := fun x y first inOrder last => by
  unfold slopeFiveOutside;
  rw [ite_eq_right (fun h => by constructive_linarith), ite_eq_right (fun h => by constructive_linarith),
    ite_eq_right (fun h => by constructive_linarith), ite_eq_right (fun h => by constructive_linarith)];
  constructor <;> constructive_linarith
example : ¬ SlopeBound slopeFiveOutside 0 2 1 := fun h => absurd (h 0 1 (by decide) (by decide) (by decide)).1 (by decide)
example : ¬ SlopeBound slopeFiveOutside 1 3 1 := fun h => absurd (h 2 3 (by decide) (by decide) (by decide)).1 (by decide)
-- From 1 to 3 and from 0 to 2 the whole change, 6, is within 3 times the distance, and still the steep part inside is asked.
example : ¬ SlopeBound slopeFiveOutside 1 3 3 := fun h => absurd (h 2 3 (by decide) (by decide) (by decide)).1 (by decide)
example : ¬ SlopeBound slopeFiveOutside 0 2 3 := fun h => absurd (h 0 1 (by decide) (by decide) (by decide)).1 (by decide)

/-! ## The area as a bracket -/

/-- The area under 3t from 2 to 5, with room to spare in the slope bound: 4 where 3 would do. -/
private def underLine : Bracket Fraction :=
  areaUnder (lineThroughZero 3) 2 5 4 (by decide) (by decide) fun x y _ _ _ => by
    unfold lineThroughZero; constructor <;> constructive_linarith

-- The left sums are 18, 99/4 and 225/8, and the error bars 18, 9 and 9/2. The area is 63/2, half of 3·25 − 3·4, and stays inside.
#guard firstThree underLine = [(0, 36), (63 / 4, 135 / 4), (189 / 8, 261 / 8)]
