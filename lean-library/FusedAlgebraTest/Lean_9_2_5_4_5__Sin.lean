/-
  Tests of Lean_9_2_5_4_5__Sin: sin of a fraction as a number given by shrinking brackets, and the patterns behind sin and cos.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_5__Sin

open Moves Moves.Limits Moves.Limits.Trig SmallBrackets

/-- The first five values of a run of fractions. -/
private def firstFive (a : Nat → Fraction) : List Fraction := [a 0, a 1, a 2, a 3, a 4]

/-! ## The terms of sin -/

-- t, t³/3!, t⁵/5! and t⁷/7!, before the signs. At −2 each has the minus sign.
#guard (firstFive (sinTerm 2)).take 4 = [2, 4 / 3, 4 / 15, 8 / 315]
#guard (firstFive (sinTerm (-2))).take 4 = [-2, -4 / 3, -4 / 15, -8 / 315]
#guard firstFive (sinTerm 0) = [0, 0, 0, 0, 0]

/-! ## sin -/

/-- 1 − 1/3! + 1/5! − 1/7! + 1/9! − 1/11! + 1/13! − 1/15!. -/
private def eightTerms : Fraction :=
  1 - 1 / 6 + 1 / 120 - 1 / 5040 + 1 / 362880 - 1 / 39916800 + 1 / 6227020800 - 1 / 1307674368000

-- sin 1 starts with eight terms, twice the four that exp 1 starts with, and the ends are the cuts from there on. 1/17! is next.
#guard ((sin 1).lo 0, (sin 1).hi 0) = (eightTerms, eightTerms + 1 / 355687428096000)
#guard (sin 1).lo 1 = eightTerms + 1 / 355687428096000 - 1 / 121645100408832000
-- sin (−1) is the same bracket turned over, and sin 0 has zero width.
#guard ((sin (-1)).lo 0, (sin (-1)).hi 0) = (-eightTerms - 1 / 355687428096000, -eightTerms)
#guard firstThree (sin 0) = [(0, 0), (0, 0), (0, 0)]
-- sin (1/2) starts with six terms, twice the three of exp (1/2).
#guard (sinOfNonneg (1 / 2 : Fraction) (by decide)).lo 0 =
  1 / 2 - 1 / 48 + 1 / 3840 - 1 / 645120 + 1 / 185794560 - 1 / 81749606400

/-! ## The patterns of the signs, and the terms with their signs -/

#guard firstFive sg = [1, -1, 1, -1, 1]
#guard firstFive cw = [1, 0, -1, 0, 1]
#guard firstFive sw = [0, 1, 0, -1, 0]
#guard firstFive (pw 3) = [1, 3, 9, 27, 81]
#guard firstFive (pw (-1 / 2)) = [1, -1 / 2, 1 / 4, -1 / 8, 1 / 16]
-- exp 2 has the terms 1, 2, 2, 4/3 and 2/3. cos takes every other one from the first on, sin from the second on.
#guard firstFive (cp 2) = [1, 0, -2, 0, 2 / 3]
#guard firstFive (sp 2) = [0, 2, 0, -4 / 3, 0]
#guard firstFive (sp (-2)) = [0, -2, 0, 4 / 3, 0]
