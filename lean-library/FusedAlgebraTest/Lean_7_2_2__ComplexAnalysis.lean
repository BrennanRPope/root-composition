/-
  Tests of Lean_7_2_2__ComplexAnalysis: the unit circle, on the arrow three fifths along and four fifths up.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis

open Moves ComplexAnalysis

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
