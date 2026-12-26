/-
  Tests of Lean_9_2_5_7__Fraction: the fractions the other tests count with, first as pairs of whole numbers, then as numbers.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves OrderedFieldFacts

/-! ## Pairs: a top over a positive bottom, never put in lowest terms -/

/-- The pair top/bottom. -/
private def pair (top bottom : Int) (positive : 0 < bottom := by decide) : FractionPair := ⟨top, bottom, positive⟩

/-- A pair as (top, bottom), so that two can be compared as written. -/
private def topAndBottom (p : FractionPair) : Int × Int := (p.num, p.den)

-- 1/2 + 3/4 = (4 + 6)/8 and −5/3 + 1/2 = (−10 + 3)/6.
#guard topAndBottom ((pair 1 2).add (pair 3 4)) = (10, 8)
#guard topAndBottom ((pair (-5) 3).add (pair 1 2)) = (-7, 6)
#guard topAndBottom ((pair 2 3).mul (pair 5 7)) = (10, 21)
#guard topAndBottom ((pair (-2) 3).mul (pair 3 4)) = (-6, 12)
#guard topAndBottom (pair 2 3).neg = (-2, 3)
#guard topAndBottom (pair (-2) 3).neg = (2, 3)
-- Upside down, with the sign kept on top. The edge: 0/5 goes to 0/1.
#guard topAndBottom (pair 2 3).inv = (3, 2)
#guard topAndBottom (pair (-2) 3).inv = (-3, 2)
#guard topAndBottom (pair 1 3).inv = (3, 1)
#guard topAndBottom (pair (-1) 3).inv = (-3, 1)
#guard topAndBottom (pair 0 5).inv = (0, 1)
#guard topAndBottom (FractionPair.ofInt (-7)) = (-7, 1)

-- The least whole number at or above a pair: 7/3 is just over 2, 6/3 is 2 exactly, 1/3 is just over 0.
#guard (pair 7 3).ceilPair = 3
#guard (pair 6 3).ceilPair = 2
#guard (pair 1 3).ceilPair = 1
#guard (pair 5 1).ceilPair = 5
-- At 0 and below it is 0.
#guard (pair 0 3).ceilPair = 0
#guard (pair (-7) 3).ceilPair = 0

/-! ## Fractions: pairs that name the same number are one -/

-- Equal fractions are equal however they are written, and different ones are told apart. Every other test leans on this.
#guard Fraction.mk (pair 2 4) = Fraction.mk (pair 1 2)
#guard Fraction.mk (pair 1 2) ≠ Fraction.mk (pair 1 3)
#guard Fraction.mk (pair 1 2) ≠ Fraction.mk (pair (-1) 2)
#guard (2 : Fraction) / 4 = 1 / 2
#guard (1 : Fraction) / 2 ≠ 1 / 3

-- Whole numbers, however they come in, sit over 1.
#guard Fraction.ofInt (-3) = Fraction.mk (pair (-3) 1)
#guard ((-3 : Int) : Fraction) = Fraction.mk (pair (-3) 1)
#guard ((4 : Nat) : Fraction) = Fraction.mk (pair 4 1)
#guard (4 : Fraction) = Fraction.mk (pair 4 1)

-- 1/2 + 1/3 = 5/6, 1/2 − 1/3 = 1/6, 1/2 · 2/3 = 1/3, and −3 upside down is −1/3.
#guard (1 : Fraction) / 2 + 1 / 3 = 5 / 6
#guard (1 : Fraction) / 2 - 1 / 3 = 1 / 6
#guard (1 : Fraction) / 2 * (2 / 3) = 1 / 3
#guard (-3 : Fraction)⁻¹ = -1 / 3
-- The same by the functions behind the signs, with the answers written as pairs.
#guard Fraction.add (1 / 2) (1 / 3) = Fraction.mk (pair 5 6)
#guard Fraction.mul (-1 / 2) (2 / 3) = Fraction.mk (pair (-1) 3)
#guard Fraction.neg (2 / 3) = Fraction.mk (pair (-2) 3)
#guard Fraction.inv (-2 / 3) = Fraction.mk (pair (-3) 2)
-- The edge: 0 upside down is 0, and dividing by 0 gives 0, by convention.
#guard Fraction.inv 0 = 0
#guard (5 : Fraction) / 0 = 0

-- Order, across the signs too. A fraction is at or below itself, and not below itself, however it is written.
#guard (1 : Fraction) / 3 < 1 / 2
#guard (2 : Fraction) / 3 < 3 / 4
#guard (-1 : Fraction) / 2 < -1 / 3
#guard (-1 : Fraction) / 2 < 1 / 3
#guard ¬ (3 : Fraction) / 4 < 2 / 3
#guard ¬ (1 : Fraction) / 3 < -1 / 2
#guard ¬ (1 : Fraction) / 2 < 2 / 4
#guard (1 : Fraction) / 3 ≤ 1 / 2
#guard (2 : Fraction) / 3 ≤ 3 / 4
#guard (-1 : Fraction) / 2 ≤ -1 / 3
#guard (1 : Fraction) / 2 ≤ 2 / 4
#guard ¬ (1 : Fraction) / 2 ≤ 1 / 3
#guard ¬ (3 : Fraction) / 4 ≤ 2 / 3
#guard ¬ (1 : Fraction) / 3 ≤ -1 / 2

/-! ## Powers and multiples -/

#guard Fraction.pow (2 / 3) 3 = 8 / 27
#guard Fraction.pow (-1 / 2) 3 = -1 / 8
#guard ((2 : Fraction) / 3) ^ (2 : Nat) = 4 / 9
-- The edges: the power 1 changes nothing, and the power 0 is 1, also for 0.
#guard Fraction.pow (2 / 3) 1 = 2 / 3
#guard Fraction.pow (2 / 3) 0 = 1
#guard Fraction.pow 0 0 = 1
-- A power below 0 is the power above 0 upside down.
#guard Fraction.zpow (2 / 3) 2 = 4 / 9
#guard Fraction.zpow (2 / 3) (-1) = 3 / 2
#guard Fraction.zpow (2 / 3) (-2) = 9 / 4
#guard Fraction.zpow (2 / 3) 0 = 1
#guard Fraction.zpow 0 (-1) = 0
#guard (-2 : Fraction) ^ (-3 : Int) = -1 / 8

#guard (3 : Nat) • ((1 : Fraction) / 2) = 3 / 2
#guard (-3 : Int) • ((1 : Fraction) / 2) = -3 / 2

/-! ## The least whole number at or above a fraction -/

-- It does not matter how the fraction is written: 14/6 is 7/3.
#guard Fraction.ceilNat (7 / 3) = 3
#guard Fraction.ceilNat (14 / 6) = 3
#guard Fraction.ceilNat 2 = 2
#guard Fraction.ceilNat 0 = 0
#guard Fraction.ceilNat (-1 / 2) = 0
#guard WholeNumbersUnbounded.wholeAbove ((7 : Fraction) / 3) = 3

/-! ## A fraction as a point of an ordered field: put into the fractions themselves, it lands on itself -/

#guard Fraction.castPair (α := Fraction) (pair 6 4) = 3 / 2
#guard Fraction.castPair (α := Fraction) (pair (-1) 3) = -1 / 3
#guard Fraction.castPair (α := Fraction) (pair 0 5) = 0
#guard Fraction.cast (α := Fraction) (3 / 4) = 3 / 4
#guard Fraction.cast (α := Fraction) (-2) = -2
