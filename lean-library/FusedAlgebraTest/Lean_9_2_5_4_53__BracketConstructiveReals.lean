/-
  Tests of Lean_9_2_5_4_53__BracketConstructiveReals: brackets that close in on the same number are one constructive real. How tests
  work here: docs/TESTS.md.

  A constructive real has no ends to print, since many brackets are the same one. So each example is a proof: that two are equal,
  or that they are not, by a step at which their brackets lie apart.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals

open Moves Moves.Limits Moves.Limits.BracketConstructiveReals BracketConstructiveReal SmallBrackets

-- 2 as a closing bracket and 2 as a fraction are one number. 2 and 5 are two: their brackets lie apart from the second step on.
example : mk two = ofQ 2 :=
  sound ⟨fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2),
    fun | 0 => by decide | 1 => by decide | _ + 2 => (by decide : (2 : Fraction) ≤ 2)⟩
example : mk two ≠ mk five := fun h => absurd ((exact h).2 1) (by decide)
example : ofQ (1 / 2 : Fraction) ≠ ofQ (1 / 3) := fun h => absurd ((exact h).1 0) (by decide)
-- A bracket is read as its constructive real where one is asked for.
example : ((two : Bracket Fraction) : BracketConstructiveReal Fraction) = mk two := rfl

/-! The ring's signs, on fractions. -/

example : ofQ (1 / 2 : Fraction) + ofQ (1 / 3) = ofQ (5 / 6) := (ofQ_add _ _).symm.trans (congrArg ofQ (by decide))
example : ofQ (1 / 2 : Fraction) - ofQ (1 / 3) = ofQ (1 / 6) := (ofQ_sub _ _).symm.trans (congrArg ofQ (by decide))
example : ofQ (1 / 2 : Fraction) * ofQ (1 / 3) = ofQ (1 / 6) := (ofQ_mul _ _).symm.trans (congrArg ofQ (by decide))
example : -ofQ (1 / 2 : Fraction) = ofQ (-1 / 2) := show ofQ (-(1 / 2)) = _ from congrArg ofQ (by decide)
example : ((3 : Nat) : BracketConstructiveReal Fraction) = ofQ 3 := congrArg ofQ (by decide)
example : ((-3 : Int) : BracketConstructiveReal Fraction) = ofQ (-3) := congrArg ofQ (by decide)
example : (3 : Nat) • ofQ (1 / 2 : Fraction) = ofQ (3 / 2) := (ofQ_mul _ _).symm.trans (congrArg ofQ (by decide))
example : (-3 : Int) • ofQ (1 / 2 : Fraction) = ofQ (-3 / 2) := (ofQ_mul _ _).symm.trans (congrArg ofQ (by decide))

-- Powers: 1 for the power 0, also of 0, and −8/27 for −2/3 cubed.
example : pow (ofQ (0 : Fraction)) 0 = ofQ 1 := rfl
example : pow (ofQ (-2 / 3 : Fraction)) 3 = ofQ (-8 / 27) := by
  show ofQ 1 * ofQ _ * ofQ _ * ofQ _ = _; rw [← ofQ_mul, ← ofQ_mul, ← ofQ_mul]; exact congrArg ofQ (by decide)
example : ofQ (2 : Fraction) ^ 1 = ofQ 2 := (ofQ_mul _ _).symm.trans (congrArg ofQ (by decide))

-- (1 + 2i)·i = −2 + i, with constructive reals for the two parts.
example : (⟨ofQ 1, ofQ 2⟩ * ⟨0, 1⟩ : BracketConstructiveComplex Fraction) = ⟨ofQ (-2), ofQ 1⟩ := by
  apply CircleOp.ComplexNumber.ext
  · show ofQ 1 * ofQ 0 - ofQ 2 * ofQ 1 = _
    rw [← ofQ_mul, ← ofQ_mul, ← ofQ_sub]
    exact congrArg ofQ (by decide)
  · show ofQ 1 * ofQ 1 + ofQ 2 * ofQ 0 = _
    rw [← ofQ_mul, ← ofQ_mul, ← ofQ_add]
    exact congrArg ofQ (by decide)
