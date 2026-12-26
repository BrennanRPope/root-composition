/-
  Tests of Lean_9_2_5_4_25__NegativePowers: one over a number, and a fraction to a power −p/q. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_25__NegativePowers

open Moves Moves.Limits Moves.Limits.NegativePowers SmallBrackets

-- One over 2, known to be at least 1: the ends 1 and 4 change places, and so do 3/2 and 3.
#guard firstThree (invNum two 1 (by decide) (fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (1 : Fraction) ≤ 2))) =
  [(1 / 4, 1), (1 / 3, 2 / 3), (1 / 2, 1 / 2)]
-- One over 1/2, known to be at least 1/2. Its lower ends −1 and −1/2 are held up to half of that, 1/4, so the upper ends are 4.
#guard firstThree (invNum half (1 / 2) (by decide)
    (fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (1 / 2 : Fraction) ≤ 1 / 2))) =
  [(1 / 2, 4), (1, 4), (2, 2)]

-- t/(1 + t) to the power p: 2/3 and its cube for t = 2, and the square of 1/3 for t = 1/2.
#guard [powFloor 2 1, powFloor 2 3, powFloor (1 / 2) 2, powFloor 2 0] = ([2 / 3, 8 / 27, 1 / 9, 1] : List Fraction)

-- 2^(−1/2) is one over √2, whose ends are 0 and 3, 0 and 3/2, 3/4 and 3/2. The floor 2/3 holds the lower ends up to 1/3.
#guard firstThree (fracPowNeg 2 (by decide) 1 1) = [(1 / 3, 3), (2 / 3, 3), (2 / 3, 4 / 3)]
-- 2^(−2/2) is one over the square of that. The floor is 4/9, and half of it 2/9.
#guard firstThree (fracPowNeg 2 (by decide) 2 1) = [(1 / 9, 9 / 2), (4 / 9, 9 / 2), (4 / 9, 16 / 9)]
