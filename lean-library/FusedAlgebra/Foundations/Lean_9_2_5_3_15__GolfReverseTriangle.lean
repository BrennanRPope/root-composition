/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_15__GolfReverseTriangle: proof golf, the reverse triangle inequality in
  moves (tree 9.2.5.3.15)

  Brennan, Dec 12, 2026 (relayed): "Do the reverse triangle". The fourth bound of the Lee–Yang round: the hand proof
  below p = 4 needs a floor under a total, the big part minus the small part, |M₁| − |M₀| ≤ |M|
  (docs/LEE-YANG-BOUNDS.md).

  **The floor** (squared sizes, no square root, over pairs of fractions): if the big part a has size at least A, the
  small part b has size at most B, and 0 < B ≤ A, then a + b has size at least A − B.

  **The proof in moves, global (no cases).** One tilted sum does all the work: B·a + A·b has a size that is not
  negative, and that one fact says the reading of a along b is at least −A·B times as much as the sizes allow. When
  a and b point opposite ways with sizes exactly A and B, the tilted sum is zero, which is why the floor is sharp.
  The new candidate is **yield lower bound by reverse triangle**.

  Known math: the reverse triangle inequality ‖a‖ − ‖b‖ ≤ ‖a + b‖ (any analysis text; Mathlib `norm_sub_norm_le`,
  `abs_norm_sub_norm_le`). Ours: the squared form with a floor and a ceiling as inputs, the tilted-sum proof, and the
  move. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.ProofGolf.ReverseTriangle

open Moves.Shortcuts Moves.Missing Moves.Roots

/-- If a positive c times x is not negative, x is not negative. -/
theorem nonneg_of_pos_mul_nonneg {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with hx | hx
  · exact hx
  · have := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hc) (by constructive_linarith : (0 : Rat) ≤ -x)
    have hcx : c * x = 0 := by grind
    rcases Rat.mul_eq_zero.mp hcx with h0 | h0 <;> constructive_linarith

/-- **yield lower bound by reverse triangle** (candidate): sizes take away at least: if the big part a has squared size at
    least A·A, the small part b has squared size at most B·B, and 0 < B ≤ A, then a + b has squared size at least
    (A − B)·(A − B). Interface: takes a b : Rat × Rat and A B : Rat with 0 < B, B ≤ A, A·A ≤ |a|², |b|² ≤ B·B;
    returns (A − B)·(A − B) ≤ |a + b|². Familiar name: the reverse triangle inequality, ‖a‖ − ‖b‖ ≤ ‖a + b‖. The proof
    is one tilted sum: |B·a + A·b|² ≥ 0.
    Plain words: Adding a small piece to a big one can only shorten it by the small piece's length.
    Formal: for 0 < B ≤ A, A² ≤ |a|², |b|² ≤ B²: (A − B)² ≤ |a + b|².
Mathlib: `norm_sub_norm_le`, `abs_norm_sub_norm_le` (with roots; this is the squared form over fractions).
    Standard terms: reverse triangle inequality (analysis; Mathlib `abs_sub_abs_le_abs_sub`, `norm_sub_norm_le`); error bound (numerical computing).
    Was: yield floor by reverse triangle (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_lower_bound_by_reverse_triangle {a b : Rat × Rat} {A B : Rat} (hB : 0 < B) (hBA : B ≤ A)
    (ha : A * A ≤ size2 a) (hb : size2 b ≤ B * B) : (A - B) * (A - B) ≤ size2 (cadd a b) := by
  -- the tilted sum B·a + A·b has a size that is not negative
  have tilt := size2_nonneg (B * a.1 + A * b.1, B * a.2 + A * b.2)
  have hAB : 0 ≤ A - B := by constructive_linarith
  have hA : 0 < A := by constructive_linarith
  have h2 := yield_product_keeps_sign_above_zero .weak hAB (yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hB) (show 0 ≤ size2 a - A * A by constructive_linarith))
  have h3 := yield_product_keeps_sign_above_zero .weak hAB (yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hA) (show 0 ≤ B * B - size2 b by constructive_linarith))
  have key : 0 ≤ (A * B) * (size2 (cadd a b) - (A - B) * (A - B)) := by
    unfold size2 cadd at *; simp only at *; grind
  have := nonneg_of_pos_mul_nonneg (yield_product_keeps_sign_above_zero .strict hA hB) key
  constructive_linarith

end Moves.ProofGolf.ReverseTriangle
