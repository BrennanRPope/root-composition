/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Missing: the three moves the showcase found missing (tree 9.2.5.2)
  ========================================================================================================

  Brennan, Dec 10, 2026: "Both" (build the three missing moves first, then hull, push and bisect).

  The showcase (page 9.2.5.2) wrote seven known proofs in the moves and found three places where the moves didn't
  help, each for want of one move. These are those moves:

  * **sq_le_of_add_sq_eq** (query; was drop): a part is at most the whole. If x² + y² = S then x² ≤ S. Dropping the second part of a size
    turns an equality of sizes (split) into a bound.
  * **yield_discriminant_sign_of_quadratic** (query; merges yield bound by discriminant, _above, _stretch): read a quadratic's discriminant, with settings has a root and never negative. If x is a root of X² − sX + p then s² − 4p = (2x − s)²,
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

/-- **QuadraticReading**, a setting: what we know of the quadratic a·t² + s·t + p, that it has a root or that it is
    never negative (with a > 0). -/
inductive QuadraticReading
  | hasRoot
  | neverNegative

/-- What each setting assumes of a·t² + s·t + p. -/
@[reducible] def QuadraticReading.premise : QuadraticReading → Rat → Rat → Rat → Prop
  | .hasRoot, a, s, p => ∃ x : Rat, a * x * x + s * x + p = 0
  | .neverNegative, a, s, p => 0 < a ∧ ∀ t : Rat, 0 ≤ a * t * t + s * t + p

/-- What each setting hands back: the discriminant s² − 4ap is at least zero (a root), or at most zero (never negative). -/
@[reducible] def QuadraticReading.discriminantSign : QuadraticReading → Rat → Rat → Rat → Prop
  | .hasRoot, a, s, p => 4 * a * p ≤ s * s
  | .neverNegative, a, s, p => s * s ≤ 4 * a * p

/-- **yield discriminant sign of quadratic** (merges yield bound by discriminant, _above and _stretch, Brennan's move
    review, Dec 14, 2026: "Merge all three").
    Plain words: A quadratic that touches zero has a discriminant at least zero; one that never dips below zero has a
    discriminant at most zero.
    Formal: for a setting r, r.premise a s p → r.discriminantSign a s p. Settings: has a root,
    a·x² + s·x + p = 0 gives 4ap ≤ s², since s² − 4ap = (2ax + s)² (was yield bound by discriminant, root form);
    never negative, a > 0 and a·t² + s·t + p ≥ 0 for all t gives s² ≤ 4ap, read at the lowest point t = −s/(2a)
    (was yield bound by discriminant above). The composition setting is
    `yield_discriminant_sign_of_quadratic_on_stretches_of_composition`. Familiar names: the discriminant b² − 4ac; the AM–GM inequality for two
    numbers; Cauchy–Schwarz by the quadratic trick.
    Mathlib: `discrim_le_zero`, `discrim_eq_sq_of_quadratic_eq_zero`.
    Was: yield bound by discriminant, yield bound by discriminant above, yield bound by discriminant stretch
    (discriminate, discriminate_above, discriminate_stretch). -/
theorem yield_discriminant_sign_of_quadratic (r : QuadraticReading) {a s p : Rat} (h : r.premise a s p) :
    r.discriminantSign a s p := by
  cases r with
  | hasRoot =>
    obtain ⟨x, hx⟩ := h
    show 4 * a * p ≤ s * s
    have e : s * s - 4 * a * p = (2 * a * x + s) * (2 * a * x + s) := by grind
    have := sq_nonneg (2 * a * x + s); grind
  | neverNegative =>
    obtain ⟨ha, h⟩ := h
    show s * s ≤ 4 * a * p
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

/-- The has-a-root setting in the monic form X² − sX + p (the form AM–GM reads it in): a root gives 4p ≤ s². -/
theorem yield_discriminant_sign_of_quadratic_of_monic_root {s p x : Rat} (h : x * x - s * x + p = 0) : 4 * p ≤ s * s := by
  have := yield_discriminant_sign_of_quadratic .hasRoot (a := 1) (s := -s) (p := p) ⟨x, by grind⟩
  simp only [QuadraticReading.discriminantSign] at this; grind

/-- **The composition setting** of `yield_discriminant_sign_of_quadratic`: the stretches 1 + ka and 1 + kb are the two roots of
    X² − (sum of stretches)X + (stretch of a ∘ₖ b), so the stretch of a composite is at most a quarter of the
    square of the stretches' sum (AM–GM for the two stretches). Was yield bound by discriminant stretch. -/
theorem yield_discriminant_sign_of_quadratic_on_stretches_of_composition (k a b : Rat) :
    4 * (1 + k * circK k a b) ≤ ((1 + k * a) + (1 + k * b)) * ((1 + k * a) + (1 + k * b)) := by
  apply yield_discriminant_sign_of_quadratic_of_monic_root (x := 1 + k * a)
  rw [circK_lift]; grind

/-! ### descent: a property that always has a smaller witness has none -/

/-- **yield property holds nowhere by descent along well-founded order** (merges descent, descent_pos and descent
    along well-founded order, Brennan's move review, Dec 14, 2026: "Merge all three").
    Plain words: If every case where something holds gives a smaller case where it holds, and the order has no
    endless way down, it holds nowhere.
    Formal: WellFounded lt → (∀ x, P x → ∃ y, lt y x ∧ P y) → ∀ x, ¬ P x.
    Settings: whole numbers, lt = (<) on ℕ (`yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers`, was descent); positive whole numbers
    (`yield_property_holds_nowhere_by_descent_along_well_founded_order_of_positive_whole_numbers`, was descent_pos, the form of √2's proof). Other uses: "no strictly falling
    sequence" (P x = "x is a value of the sequence"); irreflexivity of a well-founded order (P x = lt x x). Familiar
    names: infinite descent (Fermat); the well-ordering principle.
    Mathlib/core: `WellFounded.induction`, `Nat.strong_induction_on`.
    Was: descent along well-founded order (and descent, descent_pos as settings). -/
theorem yield_property_holds_nowhere_by_descent_along_well_founded_order {α : Type} {lt : α → α → Prop} (wf : WellFounded lt)
    {P : α → Prop} (h : ∀ x, P x → ∃ y, lt y x ∧ P y) : ∀ x, ¬ P x := by
  intro x
  refine wf.induction (C := fun x => ¬ P x) x ?_
  intro x ih hx
  obtain ⟨y, hy, hP⟩ := h x hx
  exact ih y hy hP

/-- Whole-numbers setting of *yield property holds nowhere by descent along well-founded order* (was **descent**):
    if wherever P holds it also holds at something smaller, P holds nowhere on ℕ.
    Plain words: A property that always has a smaller example has no example at all, since you cannot keep going down
    forever in the whole numbers.
    Formal: (∀ n, P n → ∃ m < n, P m) → ∀ n, ¬ P n; the move with lt = (<) on ℕ. -/
theorem yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers {P : Nat → Prop} (h : ∀ n, P n → ∃ m, m < n ∧ P m) : ∀ n, ¬ P n :=
  yield_property_holds_nowhere_by_descent_along_well_founded_order Nat.lt_wfRel.wf h

/-- Positive-whole-numbers setting of *yield property holds nowhere by descent along well-founded order* (was
    **descent_pos**): a smallest positive counterexample would give a smaller one, so none exists, as in √2.
    Plain words: The same as the whole-numbers setting, for a property only asked of positive numbers.
    Formal: (∀ n > 0, P n → ∃ m, 0 < m ∧ m < n ∧ P m) → ∀ n > 0, ¬ P n. -/
theorem yield_property_holds_nowhere_by_descent_along_well_founded_order_of_positive_whole_numbers {P : Nat → Prop} (h : ∀ n, 0 < n → P n → ∃ m, 0 < m ∧ m < n ∧ P m) :
    ∀ n, 0 < n → ¬ P n := by
  have := yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers (P := fun n => 0 < n ∧ P n) (fun n ⟨hn, hP⟩ => by
    obtain ⟨m, h1, h2, h3⟩ := h n hn hP; exact ⟨m, h2, h1, h3⟩)
  intro n hn hP; exact this n ⟨hn, hP⟩

end Moves.Missing
