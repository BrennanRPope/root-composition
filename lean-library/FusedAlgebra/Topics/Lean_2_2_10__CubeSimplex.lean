/-
  2.2.10 Cube, simplex and sphere: the operation's dial runs from cube to simplex
  =========================================================================

  Companion: topics/2__shapes/2_2_10__cube-simplex-sphere/README.md and checks.py (claim C21).
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Proved over the rationals.

  In the corner [0, 1]ⁿ, look at the region x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ ≤ 1.
    - At k = −1 the operation is "at least one of independent chances", 1 − (1 − a)(1 − b), and it never
      leaves [0, 1] (`either_unit`), so the fold of any point of the cube is at most 1: the region is
      the whole cube (`fold_cube`).
    - At k = 0 the operation is plain adding (`fold_simplex`), so the region is x₁ + … + xₙ ≤ 1: the simplex.
  The checks in that folder measure the regions in between numerically; only the two ends are proved here.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace CubeSimplex

open Lean.Grind
open CircleOp

/-- x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ, folded from the identity 0. -/
def foldK (k : Moves.Fraction) : List Moves.Fraction → Moves.Fraction
  | [] => 0
  | x :: xs => circK k x (foldK k xs)

/-- At k = 0 the fold is the plain sum, so its region in the corner is the simplex. -/
theorem fold_simplex (xs : List Moves.Fraction) : foldK 0 xs = sumL xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show circK 0 x (foldK 0 xs) = x + sumL xs
    rw [circK_weight_zero, ih]

/-- At k = −1, two numbers in [0, 1] compose to a number in [0, 1]. -/
theorem either_unit (a b : Moves.Fraction) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ circK (-1) a b ∧ circK (-1) a b ≤ 1 := by
  have h1 := OrderedFieldFacts.mul_nonneg (show (0 : Moves.Fraction) ≤ 1 - a by constructive_linarith) (show (0 : Moves.Fraction) ≤ 1 - b by constructive_linarith)
  have h2 := OrderedFieldFacts.mul_nonneg ha0 (show (0 : Moves.Fraction) ≤ 1 - b by constructive_linarith)
  unfold circK
  constructor <;> constructive_linarith

/-- At k = −1 every point of the cube [0, 1]ⁿ folds to at most 1 (and at least 0): the region is the
    whole cube. -/
theorem fold_cube (xs : List Moves.Fraction) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ foldK (-1) xs ∧ foldK (-1) xs ≤ 1 := by
  induction xs with
  | nil =>
    show (0 : Moves.Fraction) ≤ 0 ∧ (0 : Moves.Fraction) ≤ 1
    constructor <;> constructive_linarith
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    show 0 ≤ circK (-1) x (foldK (-1) xs) ∧ circK (-1) x (foldK (-1) xs) ≤ 1
    exact either_unit x _ hx.1 hx.2 ht.1 ht.2

/-- The k = −1 fold is "at least one of": 1 − the fold is the product of the 1 − xᵢ. -/
theorem fold_either (xs : List Moves.Fraction) : 1 - foldK (-1) xs = prodL (xs.map (fun x => 1 - x)) := by
  induction xs with
  | nil => show (1 : Moves.Fraction) - 0 = 1; constructive_ring
  | cons x xs ih =>
    show 1 - circK (-1) x (foldK (-1) xs) = (1 - x) * prodL (xs.map (fun x => 1 - x))
    rw [← ih]
    unfold circK
    constructive_ring

end CubeSimplex
