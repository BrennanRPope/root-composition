/-
  Tests of Lean_7_2_2__ComplexNumber: the one complex number of the library, on whole numbers and on fractions.
  Every value is worked out by hand from i·i = −1. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp ComplexNumber Moves

/-- 2 + 3i. -/
private def firstNumber : ComplexNumber Int := ⟨2, 3⟩
/-- 5 − 7i. -/
private def secondNumber : ComplexNumber Int := ⟨5, -7⟩

#guard firstNumber.re = 2
#guard firstNumber.im = 3

-- Part by part.
#guard firstNumber.add secondNumber = ⟨7, -4⟩
#guard firstNumber.sub secondNumber = ⟨-3, 10⟩

-- (2 + 3i)(5 − 7i) = 10 − 14i + 15i + 21 = 31 + i.
#guard firstNumber.mul secondNumber = ⟨31, 1⟩
#guard firstNumber.mul .one = firstNumber
#guard firstNumber.mul .zero = .zero
#guard firstNumber.mul .wall = ⟨-2, -3⟩

-- i turns 2 + 3i to −3 + 2i, and two quarter turns are the half turn.
#guard imaginaryUnit.mul firstNumber = ⟨-3, 2⟩
#guard (imaginaryUnit : ComplexNumber Int).mul imaginaryUnit = .wall

-- The quarter step is one short of i. Taken twice by the operation it makes (−2 + 2i) + (−2i) = −2, half way round.
#guard (quarterStep : ComplexNumber Int) = imaginaryUnit - 1
#guard circ (quarterStep : ComplexNumber Int) quarterStep = ⟨-2, 0⟩

-- (2 + 3i)² = 4 − 9 + 12i, and times 2 + 3i once more: −10 − 36 + (−15 + 24)i.
#guard [0, 1, 2, 3].map firstNumber.pow = [.one, firstNumber, ⟨-5, 12⟩, ⟨-46, 9⟩]

-- The mirror, and 2·2 + 3·3 = 13.
#guard firstNumber.conjugate = ⟨2, -3⟩
#guard firstNumber.squaredNorm = 13
#guard secondNumber.squaredNorm = 74
#guard firstNumber.mul firstNumber.conjugate = ofReal 13

-- The ring's own signs mean the same functions.
#guard firstNumber + secondNumber = ⟨7, -4⟩
#guard firstNumber - secondNumber = ⟨-3, 10⟩
#guard firstNumber * secondNumber = ⟨31, 1⟩
#guard -firstNumber = ⟨-2, -3⟩
#guard firstNumber ^ 3 = ⟨-46, 9⟩
#guard (4 : ComplexNumber Int) = ⟨4, 0⟩
#guard ((3 : Nat) : ComplexNumber Int) = ⟨3, 0⟩
#guard ((-3 : Int) : ComplexNumber Int) = ⟨-3, 0⟩
#guard (3 : Nat) • firstNumber = ⟨6, 9⟩
#guard (-3 : Int) • firstNumber = ⟨-6, -9⟩

-- On fractions: 3/5 + 4/5·i is on the unit circle.
#guard (⟨3 / 5, 4 / 5⟩ : ComplexNumber Fraction).squaredNorm = 1

/-! The unit circle, on the arrow three fifths along and four fifths up. -/

/-- Three fifths along and four fifths up: 9/25 + 16/25 = 1. -/
def threeFourFive : UnitCircle Fraction := ⟨⟨3 / 5, 4 / 5⟩, by decide⟩

-- Twice that turn: 9/25 − 16/25 along and 2·12/25 up.
#guard (threeFourFive * threeFourFive).1 = ⟨-7 / 25, 24 / 25⟩
-- Undone, it is mirrored; with the turn itself nothing is left.
#guard (threeFourFive⁻¹).1 = ⟨3 / 5, -4 / 5⟩
#guard (threeFourFive * threeFourFive⁻¹).1 = 1
-- The edges: no turn, undone; and two quarter turns, which are half a turn.
#guard ((1 : UnitCircle Fraction)⁻¹).1 = 1
#guard (UnitCircle.quarterTurn * UnitCircle.quarterTurn : UnitCircle Int).1 = ⟨-1, 0⟩
