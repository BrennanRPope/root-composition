/-
  Tests of Lean_9_2_5_4__Limits: numbers given by shrinking brackets of fractions, their order, and e. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets

open Moves Moves.Limits SmallBrackets

/-! ## A fraction as a number -/

-- A bracket of zero width: both ends are the fraction, at every step.
#guard firstThree (Bracket.ofRat 3) = [(3, 3), (3, 3), (3, 3)]
#guard firstThree (Bracket.ofRat (-1 / 2)) = [(-1 / 2, -1 / 2), (-1 / 2, -1 / 2), (-1 / 2, -1 / 2)]

/-! ## The order

`x ≤ y` is short for `Bracket.Le x y`. It speaks of every step, so a proof says that it holds: the first two steps one by one,
and the rest at once, where both brackets have closed. -/

example : Bracket.Le two five := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 5)
-- The brackets of 5 and 2 overlap at the first step, from 2 to 4. At the next one 4 is above 3.
example : ¬ Bracket.Le five two := fun h => absurd (h 1) (by decide)
-- Below 0 the order isn't turned round: −5 is below −3.
example : Bracket.Le minusFive minusThree := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (-5 : Fraction) ≤ -3)
example : ¬ Bracket.Le minusThree minusFive := fun h => absurd (h 2) (by decide)
-- 2 as a closing bracket and 2 as a fraction are each at most the other, though their ends differ.
example : Bracket.Le two (Bracket.ofRat 2) := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)
example : Bracket.Le (Bracket.ofRat 2) two := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)

/-! ## The side of a fraction that a number is on -/

-- "Above" looks at the upper ends, "below" at the lower ones.
#guard [0, 1, 2].map (LineSide.above.farEnd two) = [4, 3, 2]
#guard [0, 1, 2].map (LineSide.below.farEnd two) = [1, 3 / 2, 2]

-- 2 is above 1 and below 3. It is on both sides of 2, since a number on the line counts.
example : LineSide.above.holdsNumber 1 two := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (1 : Fraction) ≤ 2)
example : ¬ LineSide.above.holdsNumber 3 two := fun h => absurd (h 2) (by decide)
example : LineSide.below.holdsNumber 3 two := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 3)
example : ¬ LineSide.below.holdsNumber 1 two := fun h => absurd (h 2) (by decide)
example : LineSide.above.holdsNumber 2 two := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)
example : LineSide.below.holdsNumber 2 two := fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)

/-! ## e -/

-- The lower ends are 1 + 1 = 2, then 2 + 1/2 = 5/2, then 5/2 + 1/6 = 8/3. The upper ends add 1/(1·1), 1/(2·2) and 1/(6·3).
#guard firstThree e = [(2, 3), (5 / 2, 11 / 4), (8 / 3, 49 / 18)]
