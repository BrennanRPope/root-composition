/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Missing: the three moves the showcase found missing (tree 9.2.5.2)
  ========================================================================================================

  Brennan, Dec 10, 2026: "Both" (build the three missing moves first, then hull, push and bisect).

  The showcase (page 9.2.5.2) wrote seven known proofs in the moves and found three places where the moves didn't
  help, each for want of one move. These are those moves:

  * **sq_le_of_add_sq_eq** (query; was drop): a part is at most the whole. If x² + y² = S then x² ≤ S. Dropping the second part of a size
    turns an equality of sizes (split) into a bound.
  * **yield_bound_by_discriminant** (query; was discriminate): read a quadratic's discriminant. If x is a root of X² − sX + p then s² − 4p = (2x − s)²,
    the square of the root's distance from the middle, so 4p ≤ s². The second form: a quadratic that never goes below
    zero has s² ≤ 4ap. This is the number-jobs rule of page 0.4.4.1 read as a bound: the discriminant says which
    system the roots live in, and real roots force it to be a square.
  * **descent** (rule): a property that, wherever it holds, also holds at something smaller, holds nowhere on the
    naturals. Fermat's infinite descent.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Missing

open CircleOp Lean.Grind Moves.Shortcuts

/-! ### drop: a part is at most the whole -/

/-- A square is never below zero (rationals). -/
theorem sq_nonneg (s : Rat) : 0 ≤ s * s := by
  rcases (Rat.le_total : (0 : Rat) ≤ s ∨ s ≤ 0) with h | h
  · exact yield_product_keeps_sign_above_zero .weak h h
  · have := yield_product_keeps_sign_above_zero .weak (by grind : (0 : Rat) ≤ -s) (by grind : (0 : Rat) ≤ -s); grind

/-- **sq_le_of_add_sq_eq** (was drop): if x² + y² = S then x² ≤ S (drop the second part).
    Not an RCL move: the move yield part bound was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `le_add_of_nonneg_right`. -/
theorem sq_le_of_add_sq_eq {x y S : Rat} (h : x * x + y * y = S) : x * x ≤ S := by
  have := sq_nonneg y; grind

/-- Old name of `sq_le_of_add_sq_eq`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem drop {x y S : Rat} (h : x * x + y * y = S) : x * x ≤ S := by
  intros; apply sq_le_of_add_sq_eq <;> assumption

/-- **fst_sq_le_size2** (was drop on a size): the first part squared is at most the size². -/
theorem fst_sq_le_size2 (z : Rat × Rat) : z.1 * z.1 ≤ size2 z := sq_le_of_add_sq_eq (y := z.2) rfl

/-- Old name of `fst_sq_le_size2`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem drop_size (z : Rat × Rat) : z.1 * z.1 ≤ size2 z := by
  intros; apply fst_sq_le_size2 <;> assumption

/-! ### discriminate: read a quadratic's discriminant -/

/-- The discriminant of X² − sX + p is the square of the gap from a root to the middle: s² − 4p = (2x − s)². -/
theorem discriminate_eq {R : Type _} [CommRing R] {s p x : R} (h : x * x - s * x + p = 0) :
    s * s - 4 * p = (2 * x - s) * (2 * x - s) := by grind

/-- **yield_bound_by_discriminant** (was discriminate; root form): a quadratic X² − sX + p with a root has 4p ≤ s².
    Plain words: If a quadratic has a real root, four times its constant term is at most the square of its middle coefficient.
    Formal: x·x − s·x + p = 0 → 4·p ≤ s·s.
Mathlib: `discrim_le_zero`. -/
theorem yield_bound_by_discriminant {s p x : Rat} (h : x * x - s * x + p = 0) : 4 * p ≤ s * s := by
  have := discriminate_eq h; have := sq_nonneg (2 * x - s); grind

/-- Old name of `yield_bound_by_discriminant`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem discriminate {s p x : Rat} (h : x * x - s * x + p = 0) : 4 * p ≤ s * s := by
  intros; apply yield_bound_by_discriminant <;> assumption

/-- **yield_bound_by_discriminant_above** (no-crossing form): a quadratic a t² + s t + p, with a > 0, that is never below zero has
    s² ≤ 4ap. Read at its lowest point t = −s/(2a). -/
theorem yield_bound_by_discriminant_above {a s p : Rat} (ha : 0 < a) (h : ∀ t : Rat, 0 ≤ a * t * t + s * t + p) :
    s * s ≤ 4 * a * p := by
  have h0 := h (-s / (2 * a))
  have ha' : a ≠ 0 := by grind
  have e : a * (-s / (2 * a)) * (-s / (2 * a)) + s * (-s / (2 * a)) + p = p - s * s / (4 * a) := by
    rw [Rat.div_def, Rat.div_def]
    have : (2 * a)⁻¹ * (2 * a) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
    have : (4 * a)⁻¹ * (4 * a) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
    have : (4 * a)⁻¹ = (2 * a)⁻¹ * (2 * a)⁻¹ * a := by
      rw [show (4 : Rat) * a = (2 * a) * (2 * a) * a⁻¹ by
            have : a * a⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ ha'; grind]
      grind
    grind
  rw [e] at h0
  have h4 : s * s / (4 * a) ≤ p := by grind
  have : s * s = (s * s / (4 * a)) * (4 * a) := by
    rw [Rat.div_def]; have : (4 * a)⁻¹ * (4 * a) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind); grind
  rw [this]; have := yield_product_monotone_in_one_input .weak .first h4 (by grind : (0 : Rat) ≤ 4 * a); grind

/-- Old name of `yield_bound_by_discriminant_above`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem discriminate_above {a s p : Rat} (ha : 0 < a) (h : ∀ t : Rat, 0 ≤ a * t * t + s * t + p) :
    s * s ≤ 4 * a * p := by
  intros; apply yield_bound_by_discriminant_above <;> assumption

/-- **yield_bound_by_discriminant_stretch** (on the operation): the stretches 1 + ka and 1 + kb are the two roots of
    X² − (sum of stretches)X + (stretch of a ∘ₖ b), so the stretch of a composite is at most a quarter of the
    square of the stretches' sum. -/
theorem yield_bound_by_discriminant_stretch (k a b : Rat) :
    4 * (1 + k * circK k a b) ≤ ((1 + k * a) + (1 + k * b)) * ((1 + k * a) + (1 + k * b)) := by
  apply yield_bound_by_discriminant (x := 1 + k * a)
  rw [circK_lift]; grind

/-- Old name of `yield_bound_by_discriminant_stretch`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem discriminate_stretch (k a b : Rat) :
    4 * (1 + k * circK k a b) ≤ ((1 + k * a) + (1 + k * b)) * ((1 + k * a) + (1 + k * b)) := by
  intros; apply yield_bound_by_discriminant_stretch <;> assumption

/-! ### descent: a property that always has a smaller witness has none -/

/-- **descent**: if wherever P holds it also holds at something smaller, P holds nowhere.
    Plain words: If every case where something holds gives a smaller case where it holds, it holds nowhere, because you cannot keep going down forever.
    Formal: (∀ n, P n → ∃ m < n, P m) → ∀ n, ¬ P n.
Mathlib: `WellFounded.induction`, `Nat.strong_induction_on`. -/
theorem descent {P : Nat → Prop} (h : ∀ n, P n → ∃ m, m < n ∧ P m) : ∀ n, ¬ P n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    obtain ⟨m, hm, hP⟩ := h n hn
    exact ih m hm hP

/-- **descent**, the form used most: a smallest counterexample would give a smaller one, so none exists. Here with a
    positivity side condition, as in √2. -/
theorem descent_pos {P : Nat → Prop} (h : ∀ n, 0 < n → P n → ∃ m, 0 < m ∧ m < n ∧ P m) : ∀ n, 0 < n → ¬ P n := by
  have := descent (P := fun n => 0 < n ∧ P n) (fun n ⟨hn, hP⟩ => by
    obtain ⟨m, h1, h2, h3⟩ := h n hn hP; exact ⟨m, h2, h1, h3⟩)
  intro n hn hP; exact this n ⟨hn, hP⟩

end Moves.Missing
