/-
  Tests of Lean_9_2_5_4_53__NonnegPart: "not below zero" in an ordered field, and a size with a bound on both sides. How tests
  work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NonnegPart
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Limits

/-- The fractions that aren't below zero. -/
private def fractionsFromZero : NonnegPart Fraction := .ofLinearOrder

private instance (x : Fraction) : Decidable (fractionsFromZero.nonneg x) := by
  dsimp only [fractionsFromZero, NonnegPart.ofLinearOrder]; infer_instance
private instance (x e : Fraction) : Decidable (fractionsFromZero.sizeAtMost x e) := by
  unfold NonnegPart.sizeAtMost; infer_instance

#guard fractionsFromZero.nonneg (1 / 2)
#guard fractionsFromZero.nonneg 0
#guard ¬ fractionsFromZero.nonneg (-1 / 2)

-- Within 1/2 of zero, both ends counted: 1/3, 1/2 and −1/2 are, 1 and −1 aren't.
#guard fractionsFromZero.sizeAtMost (1 / 3) (1 / 2)
#guard fractionsFromZero.sizeAtMost (1 / 2) (1 / 2)
#guard fractionsFromZero.sizeAtMost (-1 / 2) (1 / 2)
#guard ¬ fractionsFromZero.sizeAtMost 1 (1 / 2)
#guard ¬ fractionsFromZero.sizeAtMost (-1) (1 / 2)
