/-
  Tests of Lean_9_2_5_4_30__PowerOfNumber: e and a fraction to the power of a number given by shrinking brackets. How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_30__PowerOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.PowerOfNumber SmallBrackets

#guard [0, 1, 2, 7].map (ew (α := Fraction)) = [1, 1, 1, 1]

-- e to the 1/4, with the same distances to each side as its cos (the tests of page 9.2.5.4.10): 1 with 7/8 to each side, then
-- 1 + 1/4 + 1/32 + 1/384 = 493/384 with 1/192.
#guard (firstThree (expOfNumber quarter)).take 2 = [(1 / 8, 15 / 8), (491 / 384, 495 / 384)]
-- e to the 1: six terms, 163/60, with 8/45 to each side. e to the 0 is 1.
#guard ((expOfNumber (ofRat 1)).lo 0, (expOfNumber (ofRat 1)).hi 0) = ((163 / 60 - 8 / 45, 163 / 60 + 8 / 45) : Fraction × Fraction)
#guard firstThree (expOfNumber (ofRat 0)) = [(1, 1), (1, 1), (1, 1)]

-- 2 to the 1 is e to the log 2, which starts from −3/4 to 3/4. The bound is 3/2, where exp starts with five terms. At −3/4 they
-- add up to 971/2048. Twice the next term at 3/2 is 81/640, the ceiling is 181/40 and the width 3/2.
#guard ((powOfNumber (2 : Fraction) (by decide) (ofRat 1)).lo 0, (powOfNumber (2 : Fraction) (by decide) (ofRat 1)).hi 0) =
  ((971 / 2048 - 81 / 640 - 181 / 40 * (3 / 2), 971 / 2048 + 81 / 640 + 181 / 40 * (3 / 2)) : Fraction × Fraction)
-- To the power 0 anything above 0 is 1, and 1 to any power is 1.
#guard firstThree (powOfNumber (2 : Fraction) (by decide) (ofRat 0)) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (powOfNumber 1 (by decide) two) = [(1, 1), (1, 1), (1, 1)]
-- After six steps 2 to the 1 is between 1.9 and 2.1, and 4 to the 1/2 too.
#guard (19 / 10 : Fraction) < (powOfNumber (2 : Fraction) (by decide) (ofRat 1)).lo 6 ∧ (powOfNumber (2 : Fraction) (by decide) (ofRat 1)).hi 6 < 21 / 10
#guard (19 / 10 : Fraction) < (powOfNumber (4 : Fraction) (by decide) (ofRat (1 / 2))).lo 6 ∧
  (powOfNumber (4 : Fraction) (by decide) (ofRat (1 / 2))).hi 6 < 21 / 10
-- 2 to the 1/4 is about 1.1892. From the first ends of 1/4 alone it would be 1, or the square root of 2.
#guard (118 / 100 : Fraction) < (powOfNumber (2 : Fraction) (by decide) quarter).lo 4 ∧
  (powOfNumber (2 : Fraction) (by decide) quarter).hi 4 < 12 / 10
-- 2 to the 1/2 is about 1.4142. From the ends of 1/2 at its first or second step alone it would be 1/2, 4, about 0.707, or 2.
#guard (13 / 10 : Fraction) < (powOfNumber (2 : Fraction) (by decide) half).lo 6 ∧
  (powOfNumber (2 : Fraction) (by decide) half).hi 6 < 3 / 2
