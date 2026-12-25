/-
  2.2.10 Cube, simplex and sphere: the operation's dial runs from cube to simplex
  =========================================================================

  Companion: topics/2__shapes/2_2_10__cube-simplex-sphere/README.md and checks.py (claim C21).
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Proved over the rationals.

  In the corner [0, 1]ⁿ, look at the region x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ ≤ 1.
    - At k = −1 the operation is "at least one of independent chances", 1 − (1 − a)(1 − b), and it never
      leaves [0, 1] (`either_unit`), so the aggregate of any point of the cube is at most 1: the region is
      the whole cube (`fold_cube`).
    - At k = 0 the operation is plain adding (`fold_simplex`), so the region is x₁ + … + xₙ ≤ 1: the simplex.
  The checks in that folder measure the regions in between numerically; only the two ends are proved here.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace CubeSimplex

open Lean.Grind
open CircleOp

/-! The composite x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ is the aggregate of the chain on dial k (`CircleOp.Chain.aggregate`, the base file). -/

/-- At k = 0 the aggregate is the plain sum, so its region in the corner is the simplex. -/
theorem fold_simplex (xs : List Moves.Fraction) : (chain 0 xs).aggregate = sumL xs := aggregate_zero_eq_sumL xs

/-- At k = −1, two numbers in [0, 1] compose to a number in [0, 1]. -/
theorem either_unit (a b : Moves.Fraction) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ circK (-1) a b ∧ circK (-1) a b ≤ 1 := by
  have na : (0 : Moves.Fraction) ≤ 1 - a := by constructive_linarith
  have nb : (0 : Moves.Fraction) ≤ 1 - b := by constructive_linarith
  constructor
  · rw [show circK (-1) a b = (1 + -1 * a) * b + a from Moves.compose_apply (-1) a b]
    exact OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) hb0) ha0
  · have h := OrderedFieldFacts.mul_nonneg na nb
    rw [← one_sub_circK_neg_one] at h; constructive_linarith

/-- At k = −1 every point of the cube [0, 1]ⁿ composes to at most 1 (and at least 0): the region is the
    whole cube. Staying in [0, 1] is a property that composing keeps, so it goes from the coordinates to the aggregate. -/
theorem fold_cube (xs : List Moves.Fraction) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ (chain (-1) xs).aggregate ∧ (chain (-1) xs).aggregate ≤ 1 :=
  Moves.aggregate_property_of_any_operation (fun x : Moves.Fraction => 0 ≤ x ∧ x ≤ 1) (by constructor <;> constructive_linarith)
    (fun a b ha hb => either_unit a b ha.1 ha.2 hb.1 hb.2) xs h

/-- The k = −1 aggregate is "at least one of": 1 − the aggregate is the product of the 1 − xᵢ. -/
theorem fold_either (xs : List Moves.Fraction) : 1 - (chain (-1) xs).aggregate = prodL (xs.map (fun x => 1 - x)) := by
  rw [← aggregate_mul_eq_prodL]
  exact Moves.map_aggregate (fun a => 1 - a) (by constructive_ring) one_sub_circK_neg_one xs

end CubeSimplex
