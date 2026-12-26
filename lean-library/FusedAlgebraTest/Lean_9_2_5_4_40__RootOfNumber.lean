/-
  Tests of Lean_9_2_5_4_40__RootOfNumber: the roots of a number given by shrinking brackets. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_40__RootOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.RootOfNumber SmallBrackets

-- The first argument is one less than the root: 1 for the square root. Step k halves k times for each end of the bracket.

-- 1/2 has the lower ends −1, −1/2 and 1/2. The first two are taken as 0. For 1/2 the cuts are 0 to 3/2, 0 to 3/4, 3/8 to 3/4.
#guard [0, 1, 2, 3].map (rootLo 1 half) = [0, 0, 3 / 8, 9 / 16]
-- 0, from −9 to 1 and then from −5 to 1: were −5 not taken as 0, the third root would halve from 0 to −4 and move to −2.
#guard [0, 1, 2].map (rootLo 2 (closingOn 0 (-9) 1 (-5) 1 (by decide))) = [0, 0, 0]
-- Its upper ends are 2, 1 and 1/2: no halving of 0 to 3, one of 0 to 2, two of 0 to 3/2, and three.
#guard [0, 1, 2, 3].map (rootHi 1 half) = [3, 2, 3 / 4, 3 / 4]
-- For the third root 3/4 is not too much, since 27/64 is less than 1/2.
#guard ([0, 1, 2].map (rootLo 2 half), [0, 1, 2].map (rootHi 2 half)) = ([0, 0, 3 / 4], [3, 2, 9 / 8])

-- How far off a step can be: the slope of t² at 3 is 6, times 3/4 after two halvings of 3. The slope of t³ at 2 is 12.
#guard [rootError 1 3 0, rootError 1 3 2, rootError 2 2 1] = ([18, 9 / 2, 12] : List Fraction)

#guard firstThree (rootOfNumber 1 half (fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (0 : Fraction) ≤ 1 / 2))) =
  [(0, 3), (0, 2), (3 / 8, 3 / 4)]
#guard firstThree (rootOfNumber 1 two (fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (0 : Fraction) ≤ 2))) =
  [(0, 5), (0, 2), (3 / 4, 3 / 2)]
