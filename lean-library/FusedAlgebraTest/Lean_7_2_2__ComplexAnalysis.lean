/-
  Tests of Lean_7_2_2__ComplexAnalysis: a step of the operation as a Möbius map, by its matrix; and the unit circle, on
  the arrow three fifths along and four fifths up.
  Every value is worked out by hand. The matrices come from b ↦ (a + b + p·a·b)/(1 − q·a·b) at a = N/D, which is
  [[D + p·N, N], [−q·N, D]]. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis

open CircleOp Moves ComplexAnalysis

-- p = 1, q = 0, a = 2 is the operation on dial 1: b ↦ 3b + 2. The step 0 does nothing.
#guard trans (1 : Int) 0 2 1 = ⟨3, 2, 0, 1⟩
#guard trans (1 : Int) 0 0 1 = .one

-- p = 0, q = 1 adds tangents: b ↦ (b + 2)/(1 − 2b).
#guard trans (0 : Int) 1 2 1 = ⟨1, 2, -2, 1⟩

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
