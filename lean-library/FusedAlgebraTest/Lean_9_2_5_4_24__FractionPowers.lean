/-
  Tests of Lean_9_2_5_4_24__FractionPowers: whole powers of a number, roots, and a fraction to a power p/q. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_24__FractionPowers

open Moves Moves.Limits Moves.Limits.FractionPowers SmallBrackets

/-! ## A number to a whole power -/

-- 2, from 1 to 4 and then from 3/2 to 3: each end is raised to the power, since none is below 0.
#guard firstThree (powNum two 0) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (powNum two 1) = [(1, 4), (3 / 2, 3), (2, 2)]
#guard firstThree (powNum two 3) = [(1, 64), (27 / 8, 27), (8, 8)]
-- 1/2 starts at −1, so its square is the product that slides both up by 1 first: 0·0 − 2 − 2 − 1 = −5 below.
#guard firstThree (powNum half 2) = [(-5, 10), (-11 / 4, 4), (1 / 4, 1 / 4)]

/-! ## Roots, by halving. The first argument is one less than the root: 1 for the square root. -/

-- For √2 from 1 to 2: 3/2 squared is 9/4, too much, so the lower half stays. From 1 to 3/2, 5/4 squared is 25/16, so the upper.
#guard halveForRoot 1 (2 : Fraction) (1, 2) = (1, 3 / 2)
#guard halveForRoot 1 (2 : Fraction) (1, 3 / 2) = (5 / 4, 3 / 2)
-- A midpoint that is the root itself becomes the lower end.
#guard halveForRoot 1 (4 : Fraction) (0, 4) = (2, 4)
-- 3/2 cubed is 27/8: more than 2, less than 4. For the first root it is only compared.
#guard [2, 4].map (fun number => halveForRoot 2 (number : Fraction) (1, 2)) = [(1, 3 / 2), (3 / 2, 2)]
#guard halveForRoot 0 (3 : Fraction) (0, 4) = (2, 4)

-- The cuts start at 0 and one more than the number.
#guard [0, 1, 2, 3].map (rootCuts 1 (2 : Fraction)) = [(0, 3), (0, 3 / 2), (3 / 4, 3 / 2), (9 / 8, 3 / 2)]
#guard [0, 1, 2, 3].map (rootCuts 2 (8 : Fraction)) = [(0, 9), (0, 9 / 2), (0, 9 / 4), (9 / 8, 9 / 4)]
-- For √8 the second midpoint is 9/4 too, but its square, 81/16, is less than 8.
#guard [0, 1, 2, 3].map (rootCuts 1 (8 : Fraction)) = [(0, 9), (0, 9 / 2), (9 / 4, 9 / 2), (9 / 4, 27 / 8)]
#guard [0, 1, 2, 3].map (rootCuts 1 (0 : Fraction)) = [(0, 1), (0, 1 / 2), (0, 1 / 4), (0, 1 / 8)]
#guard firstThree (rootNum 1 2 (by decide)) = [(0, 3), (0, 3 / 2), (3 / 4, 3 / 2)]
#guard firstThree (rootNum 2 8 (by decide)) = [(0, 9), (0, 9 / 2), (0, 9 / 4)]

/-! ## A fraction to a power p/q: here the last two arguments are p, and one less than q -/

-- 2^(3/2) is √2 cubed, 2^(1/2) is √2 itself, 2^(0/2) is 1, and 8^(1/3) is the third root of 8.
#guard firstThree (fracPow 2 (by decide) 3 1) = [(0, 27), (0, 27 / 8), (27 / 64, 27 / 8)]
#guard firstThree (fracPow 2 (by decide) 1 1) = [(0, 3), (0, 3 / 2), (3 / 4, 3 / 2)]
#guard firstThree (fracPow 2 (by decide) 0 1) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (fracPow 8 (by decide) 1 2) = [(0, 9), (0, 9 / 2), (0, 9 / 4)]
-- 8^(1/2): 9/4 squared is 81/16, less than 8, so here the lower end moves at the second step. For the third root it doesn't.
#guard firstThree (fracPow 8 (by decide) 1 1) = [(0, 9), (0, 9 / 2), (9 / 4, 9 / 2)]
#guard firstThree (rootNum 1 8 (by decide)) = [(0, 9), (0, 9 / 2), (9 / 4, 9 / 2)]
