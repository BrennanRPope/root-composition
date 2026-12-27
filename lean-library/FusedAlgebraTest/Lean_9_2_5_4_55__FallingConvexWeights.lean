/-
  Unit tests for 9.2.5.4.55, falling convex weights: the arrows laid end to end, the second difference, and one weighted
  total worked by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_55__FallingConvexWeights

open Moves.Limits.FallingConvexWeights CircleOp CircleOp.E

/-- A quarter turn: 1, i, −1, −i, and round again. -/
private def quarterTurn : ComplexNumber Int := ⟨0, 1⟩

-- 1, 1 + i, i, 0: four quarter turns close up.
#guard [0, 1, 2, 3, 4].map (fun n => ((arrowSum quarterTurn n).re, (arrowSum quarterTurn n).im)) =
  [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
-- 9, 4, 1, 0, 1: 9 − 8 + 1, 4 − 2 + 0, 1 − 0 + 1.
#guard [0, 1, 2].map (secondDifference fun j => ((3 - (j : Int)) * (3 - j))) = [2, 2, 2]
-- Weights whose bend changes, so an index shift shows: 0, 1, 8, 27, 64 give 0 − 2 + 8, 1 − 16 + 27, 8 − 54 + 64.
#guard [0, 1, 2].map (secondDifference fun j => ((j : Int) * j * j)) = [6, 12, 18]
-- Weights 9, 4, 1, 0 on a quarter turn: 9 + 2(4·0 + 1·(−1)) = 7.
#guard (9 : Int) + 2 * rsum (fun j => (3 - ((j : Int) + 1)) * (3 - (j + 1)) * (quarterTurn ^ (j + 1)).re) 3 = 7
-- The same from the bends: squared lengths 1, 2, 1, each times 2, and (0 − 1)·1 left over at the end.
#guard rsum (fun j => secondDifference (fun j => ((3 - (j : Int)) * (3 - j))) j * (arrowSum quarterTurn (j + 1)).squaredNorm) 3
  + (0 - 1) * (arrowSum quarterTurn 3).squaredNorm = 7
