/-
  Tests of Lean_9_2_5_4_6__Log: log of every fraction above 0, as a number given by shrinking brackets. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_6__Log

open Moves Moves.Limits Moves.Limits.LogAll SmallBrackets

/-- The first three values of a run of fractions. -/
private def firstValues (a : Nat → Fraction) : List Fraction := [a 0, a 1, a 2]

-- z = (y − 1)/(y + 1) is 0 at 1, and 1/y gives the opposite of y.
#guard [3, 1 / 3, 2, 1].map (zOf (α := Fraction)) = [1 / 2, -1 / 2, 1 / 3, 0]

-- 2z, 2z³/3 and 2z⁵/5, and their sums.
#guard firstValues (atTerm (1 / 2)) = [1, 1 / 12, 1 / 80]
#guard firstValues (atTerm (-1 / 2)) = [-1, -1 / 12, -1 / 80]
#guard firstValues (atTerm (1 / 3)) = [2 / 3, 2 / 81, 2 / 1215]
#guard firstValues (atSum (1 / 2)) = [0, 1, 13 / 12]
#guard firstValues (atSum (-1 / 3)) = [0, -2 / 3, -56 / 81]

-- What is left, at most: 2·(1/2)/(1 − 1/4) = 4/3, then a quarter of that each time. The sign of z doesn't matter.
#guard firstValues (tail (1 / 2)) = [4 / 3, 1 / 3, 1 / 12]
#guard firstValues (tail (-1 / 2)) = [4 / 3, 1 / 3, 1 / 12]
#guard firstValues (tail (1 / 3)) = [3 / 4, 1 / 12, 1 / 108]

-- log 3: the sums 0, 1 and 13/12, with 4/3, 1/3 and 1/12 to each side. log (1/3) is the same turned over, and log 1 is 0.
#guard firstThree (log 3 (by decide)) = [(-4 / 3, 4 / 3), (2 / 3, 4 / 3), (1, 7 / 6)]
#guard firstThree (log (1 / 3) (by decide)) = [(-4 / 3, 4 / 3), (-4 / 3, -2 / 3), (-7 / 6, -1)]
#guard firstThree (log 2 (by decide)) = [(-3 / 4, 3 / 4), (7 / 12, 3 / 4), (221 / 324, 227 / 324)]
#guard firstThree (log 1 (by decide)) = [(0, 0), (0, 0), (0, 0)]
