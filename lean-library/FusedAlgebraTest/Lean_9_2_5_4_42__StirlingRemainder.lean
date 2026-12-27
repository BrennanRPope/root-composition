/-
  Tests of Lean_9_2_5_4_42__StirlingRemainder: how far log n! is from (n + 1/2)·log n − n, and what that settles to. The number
  given is one less than n. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_42__StirlingRemainder

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.StirlingRemainder SmallBrackets

/-- The bracket lies inside these two ends at that step. -/
private def isInside (low high : Fraction) (step : Nat) (bracket : Bracket Fraction) : Bool :=
  low < bracket.lo step ∧ bracket.hi step < high

-- log 5 − (3 + 1/2)·log 3 + 3, about 0.7643, with 5 in place of 3! so that the two can't stand for each other.
#guard isInside (76 / 100) (77 / 100) 9 (gapAt (3 : Fraction) 5 (by decide) (by decide))

-- For 1 it is 1. For 2 and 3 it is about 0.9603 and 0.9466.
#guard firstThree (gap 0) = [(1, 1), (1, 1), (1, 1)]
#guard isInside (955 / 1000) (965 / 1000) 10 (gap 1)
#guard isInside (94 / 100) (95 / 100) 10 (gap 2)

-- From 1 to 2 it falls by 3/2·log 2 − 1, about 0.0397, and from 2 to 3 by 5/2·log(3/2) − 1, about 0.0137.
#guard isInside (39 / 1000) (40 / 1000) 12 (fall 0)
#guard isInside (13 / 1000) (14 / 1000) 12 (fall 1)

-- For n = 1, 2 and 3: 1 over 12n, and 1 over 12n + 1.
#guard [0, 1, 2].map (ceilStair (α := Fraction)) = [1 / 12, 1 / 24, 1 / 36]
#guard [0, 1, 2].map (floorStair (α := Fraction)) = [1 / 13, 1 / 25, 1 / 37]

-- The settling run: its values are the gaps above, and the first stair says how much can still be missing.
#guard [0, 1, 2].map (gaps (α := Fraction)).tail = [1 / 12, 1 / 24, 1 / 36]
#guard ((gaps (α := Fraction)).area 1).hi 2 = (gap (α := Fraction) 1).hi 2
-- It starts at 1 with 1/12 to each side, and settles to about 0.9189.
#guard ((logFactorialConstant (α := Fraction)).lo 0, (logFactorialConstant (α := Fraction)).hi 0) = (11 / 12, 13 / 12)
