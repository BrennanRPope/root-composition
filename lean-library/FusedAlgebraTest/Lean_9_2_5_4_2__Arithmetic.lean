/-
  Tests of Lean_9_2_5_4_2__Arithmetic: adding, scaling and multiplying numbers given by brackets. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_2__Arithmetic
import FusedAlgebraTest.SmallBrackets

open Moves Moves.Limits Moves.Limits.Bracket SmallBrackets

/-! ## Adding and taking away -/

-- Lower end with lower end, upper end with upper end: 1 + 2 and 4 + 7, then 3/2 + 4 and 3 + 6, then 2 + 5.
#guard firstThree (add two five) = [(3, 11), (11 / 2, 9), (7, 7)]
#guard firstThree (add two minusThree) = [(-4, 3), (-5 / 2, 1), (-1, -1)]
-- A bracket of zero width only slides the other one.
#guard firstThree (add half (ofRat 3)) = [(2, 5), (5 / 2, 4), (7 / 2, 7 / 2)]

-- The negative turns the bracket round: from 1 to 4 becomes from −4 to −1. With 0 between the ends it stays there.
#guard firstThree (neg two) = [(-4, -1), (-3, -3 / 2), (-2, -2)]
#guard firstThree (neg half) = [(-2, 1), (-1, 1 / 2), (-1 / 2, -1 / 2)]
#guard firstThree (neg (ofRat 3)) = [(-3, -3), (-3, -3), (-3, -3)]

-- The lowest that 2 − 5 can be is 1 − 7, and the highest is 4 − 2.
#guard firstThree (sub two five) = [(-6, 2), (-9 / 2, -1), (-3, -3)]
#guard firstThree (sub five two) = [(-2, 6), (1, 9 / 2), (3, 3)]
-- A number less itself is 0 only once the bracket has closed: before that the two brackets don't know they are the same.
#guard firstThree (sub two two) = [(-3, 3), (-3 / 2, 3 / 2), (0, 0)]

/-! ## Scaling by a fraction -/

#guard firstThree (scaleOfNonneg 3 (by decide) two) = [(3, 12), (9 / 2, 9), (6, 6)]
#guard firstThree (scaleOfNonneg 3 (by decide) half) = [(-3, 6), (-3 / 2, 3), (3 / 2, 3 / 2)]
#guard firstThree (scale 3 two) = [(3, 12), (9 / 2, 9), (6, 6)]
#guard firstThree (scale (1 / 2) two) = [(1 / 2, 2), (3 / 4, 3 / 2), (1, 1)]
-- Below 0 the ends change places: −2 times 4 is the lower one.
#guard firstThree (scale (-2) two) = [(-8, -2), (-6, -3), (-4, -4)]
#guard firstThree (scale (-2) half) = [(-4, 2), (-2, 1), (-1, -1)]
#guard firstThree (scale (-2) minusThree) = [(2, 10), (4, 8), (6, 6)]
-- Times 0 the bracket has zero width at once.
#guard firstThree (scale 0 half) = [(0, 0), (0, 0), (0, 0)]

/-! ## Multiplying -/

-- With no end below 0: lower times lower, upper times upper.
#guard firstThree (mulOfNonneg two five (by decide) (by decide)) = [(2, 28), (6, 18), (10, 10)]
#guard firstThree (mulOfNonneg two (ofRat 0) (by decide) (by decide)) = [(0, 0), (0, 0), (0, 0)]
-- 1, from 0 to 4 and then from 1/2 to 2: a lower end of exactly 0 is allowed.
#guard firstThree (mulOfNonneg (closingOn 1 0 4 (1 / 2) 2 (by decide)) two (by decide) (by decide)) =
  [(0, 16), (3 / 4, 6), (2, 2)]

-- Any signs: both numbers slide up by minus their first lower end, are multiplied, and the slides are taken off again. When
-- both start above 0, that gives the same ends.
#guard firstThree (mul two five) = [(2, 28), (6, 18), (10, 10)]
-- Two negative ends each. The slides are 5 and 7, so the first ends are 0·0 + 5·2 + 7·1 − 35 = −18 and
-- 4·5 + 5·7 + 7·5 − 35 = 55. The true products run from 2 to 35: the bracket is wider than it has to be, and closes on 15.
#guard firstThree (mul minusThree minusFive) = [(-18, 55), (0, 32), (15, 15)]
-- 0 between the ends of one. The slides are 5 and 1: 0·0 − 5·2 + 1·1 − 5 = −14 and 4·3 + 5·1 + 1·5 − 5 = 17.
#guard firstThree (mul minusThree half) = [(-14, 17), (-15 / 2, 15 / 2), (-3 / 2, -3 / 2)]
-- And of both: 0·0 − 2 − 2 − 1 = −5 and 3·3 + 1 + 1 − 1 = 10.
#guard firstThree (mul half half) = [(-5, 10), (-11 / 4, 4), (1 / 4, 1 / 4)]
-- One above 0 and one below. The slides are −1 and 5: 0·0 − 5 − 5·4 + 5 = −20 and 3·4 − 1 − 5·1 + 5 = 11.
#guard firstThree (mul two minusThree) = [(-20, 11), (-27 / 2, 3 / 2), (-6, -6)]
-- Two brackets of zero width give a third.
#guard firstThree (mul (ofRat 2) (ofRat (-3))) = [(-6, -6), (-6, -6), (-6, -6)]
#guard firstThree (mul (ofRat 0) half) = [(0, 0), (0, 0), (0, 0)]
