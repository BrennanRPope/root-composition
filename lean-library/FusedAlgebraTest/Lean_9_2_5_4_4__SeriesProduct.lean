/-
  Tests of Lean_9_2_5_4_4__SeriesProduct: a product of two sums, taken by diagonals. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct

open Moves Moves.Limits Moves.Limits.SeriesProduct

/-- 2, 3, 5, and 0 from there. -/
private def topRow : Nat → Fraction := fun i => [2, 3, 5].getD i 0

/-- 7, 11, 13, and 0 from there. -/
private def leftColumn : Nat → Fraction := fun j => [7, 11, 13].getD j 0

/-! The products, with `topRow` along the top and `leftColumn` down the left:

        2   3   5
    7  14  21  35
   11  22  33  55
   13  26  39  65 -/

-- 14, then 22 + 21, then 26 + 33 + 35.
#guard [0, 1, 2].map (diag topRow leftColumn) = [14, 43, 94]
-- A range too short keeps only part of the third diagonal.
#guard (diagIn topRow leftColumn 2 2 2, diagIn topRow leftColumn 2 3 1, diagIn topRow leftColumn 2 1 3) = (33, 35, 26)
-- Up to the middle diagonal, with it, and what lies past it. In the full square they are 151 and 159, and 310 is 10 times 31.
#guard [0, 1, 2, 3].map (tri topRow leftColumn) = [0, 14, 57, 151]
#guard [0, 1, 2, 3].map (corner topRow leftColumn) = [0, 0, 33, 159]

#guard [3, 1 / 2, 0, -3].map (size (α := Fraction)) = [3, 1 / 2, 0, 3]
