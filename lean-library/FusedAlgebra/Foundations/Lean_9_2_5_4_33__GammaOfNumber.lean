import FusedAlgebra.Foundations.Lean_9_2_5_4_32__ExpOfLog

/-!
# Γ(s) for every number s > 0 (page 9.2.5.4.33)

Brennan, Dec 14, 2026: "Start Γ for any s", and "The more geometric proofs, the better."

Γ(s) is the area under t^(s−1)·e^(−t) from 0 out to infinity. Here it is one shape for every number s at least
some fraction σ > 0, with no split at s = 1:

* **One shape.** The height is t^s (rising, from page 9.2.5.4.30) times e^(−t)/t (falling), a `RisingFalling`
  shape on any [a, b] with 0 < a, so its area comes from boxes (page 9.2.5.4.27).
* **Joining.** Areas over touching intervals add (`yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights`).
* **Near 0, halving shells.** On [2^(−(k+1)), 2^(−k)] the area is at most 32/σ² · (1/k − 1/(k+1)), since t^s at
  the right end is e^(−s·k·log 2) and e above a term of its series gives 8/(σ²k²).
* **Far out, unit pieces.** On [u, u + 1] the area is at most 2^(K+1)(K+2)! · (1/u − 1/(u+1)) for a whole number
  K ≥ s, since e^(−t) sits below (K+2)!/t^(K+2).
* **Telescope.** Both chains telescope, so the area from 2^(−(j+1)) to j + 1 settles with tail
  (32/σ² + 2^(K+1)(K+2)!)/(j + 1), and `gammaOfNumber` is the number it settles on.
* **Checks.** It does not depend on the σ chosen (`gammaOfNumber_independent`), and Γ(1) = 1 agrees with the
  t-form of page 9.2.5.4.29 (`gamma_of_number_at_one_equal_one`).

Known math (Euler's integral; Mathlib `Real.Gamma_eq_integral`), reframed on brackets of fractions in core Lean.

Choice (Dec 18, 2026, docs/CHOICE-FREE.md): the joining of areas, the one-box bounds, the order facts for numbers
and the fraction steps of the shells are stated over any ordered field and proved without `Classical.choice`; the
rest still sits on pages that use core Lean's `Rat` (e, log and t^s of numbers) and is written with choice-free
steps so it can follow when they move.
-/

-- To move to OrderedFieldFacts
/-! ## One over x, and over x + 1 (to move to OrderedFieldFacts) -/

namespace OrderedFieldFacts

set_option linter.unusedSectionVars false

section InvSucc
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- 1/x − 1/(x + 1) = 1/(x(x + 1)) for x > 0. -/
theorem inv_sub_inv_succ {x : α} (hx : 0 < x) : x⁻¹ - (x + 1)⁻¹ = x⁻¹ * (x + 1)⁻¹ := by
  have h1 : 0 < x + 1 := by constructive_linarith
  have e1 : x * x⁻¹ = 1 := mul_inv_cancel x (ne_of_gt hx)
  have e2 : (x + 1) * (x + 1)⁻¹ = 1 := mul_inv_cancel (x + 1) (ne_of_gt h1)
  have g1 : x⁻¹ * ((x + 1) * (x + 1)⁻¹) = x⁻¹ := by rw [e2, mul_one]
  have g2 : (x + 1)⁻¹ * (x * x⁻¹) = (x + 1)⁻¹ := by rw [e1, mul_one]
  constructive_linarith

/-- 1/x ≤ 1 for x ≥ 1. -/
theorem inv_le_one_of_one_le {x : α} (hx : 1 ≤ x) : x⁻¹ ≤ 1 := by
  have h0 : 0 < x := by have := zero_lt_one (α := α); constructive_linarith
  have e1 : x * x⁻¹ = 1 := mul_inv_cancel x (ne_of_gt h0)
  have q : 0 ≤ x⁻¹ * (x - 1) := mul_nonneg (inv_nonneg_of_nonneg (le_of_lt h0)) (by constructive_linarith)
  constructive_linarith

/-- 1/x² ≤ 2/(x(x + 1)) for x ≥ 1. -/
theorem inv_mul_inv_le_two_inv_mul_inv_succ {x : α} (hx : 1 ≤ x) : x⁻¹ * x⁻¹ ≤ 2 * (x⁻¹ * (x + 1)⁻¹) := by
  have h0 : 0 < x := by have := zero_lt_one (α := α); constructive_linarith
  have h1 : 0 < x + 1 := by constructive_linarith
  have e1 : x * x⁻¹ = 1 := mul_inv_cancel x (ne_of_gt h0)
  have e2 : (x + 1) * (x + 1)⁻¹ = 1 := mul_inv_cancel (x + 1) (ne_of_gt h1)
  have P0 : 0 ≤ x⁻¹ * (x + 1)⁻¹ :=
    mul_nonneg (inv_nonneg_of_nonneg (le_of_lt h0)) (inv_nonneg_of_nonneg (le_of_lt h1))
  have P1 : 0 ≤ x⁻¹ * (x + 1)⁻¹ * (1 - x⁻¹) := mul_nonneg P0 (by have := inv_le_one_of_one_le hx; constructive_linarith)
  have H1 : x⁻¹ * x⁻¹ * ((x + 1) * (x + 1)⁻¹) = x⁻¹ * x⁻¹ := by rw [e2, mul_one]
  have H2 : x⁻¹ * (x + 1)⁻¹ * (x * x⁻¹) = x⁻¹ * (x + 1)⁻¹ := by rw [e1, mul_one]
  constructive_linarith

end InvSucc

end OrderedFieldFacts

namespace Moves.Limits.GammaOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.CosOfNumber Moves.Limits.GammaFractions Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.LogAll Moves.Limits.FractionPowers Moves.Limits.ExpOfLog Moves.Limits.BoxAreas
open CircleOp.Cube Moves.Limits.Gamma Moves.Limits.ToInfinity Moves.Limits.GammaTForm Moves.Limits.NumberCurves Moves

set_option linter.unusedSectionVars false

/-! ## Order facts for numbers -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem le_of_zero_le_sub {A B : Bracket α} (h : ofRat (0 : α) ≤ sub B A) : A ≤ B := by
  intro n; have := h n; simp only [sub, add, neg, ofRat] at this; constructive_linarith

theorem zero_le_sub_of_le {A B : Bracket α} (h : A ≤ B) : ofRat (0 : α) ≤ sub B A := by
  intro n; have := h n; simp only [sub, add, neg, ofRat]; constructive_linarith

end Generic

/-- Multiplying by a number at or above 0 keeps the order. -/
theorem mul_le_mul_left_of_nonneg {S A B : Bracket Rat} (hS : ofRat (0 : Rat) ≤ S) (h : A ≤ B) : mul S A ≤ mul S B := by
  have hD := zero_le_sub_of_le h
  have e : mul S B ≈ add (mul S A) (mul S (sub B A)) :=
    equal_trans (mul_congr (equal_refl S) (equal_symm (add_sub_equal A B))) (mul_add _ _ _)
  exact le_of_equal_le (equal_refl _) (equal_symm e) (le_add_of_zero_le (zero_le_mul hS hD))

/-- **e to a number is at or above 0.** -/
theorem expOfNumber_nonneg (X : Bracket Rat) : ofRat (0 : Rat) ≤ expOfNumber X := by
  intro n
  show (0 : Rat) ≤ (expOfNumber X).hi n
  let s := X.hi n
  by_cases hs : 0 ≤ s
  · let N := n + expStart (cutBound X) + 2
    have hh := (expOfNumber_holds X (holds_hi' X n) (N := N) (Nat.le_add_right _ _)).2
    have := one_add_le_expSum (s := s) hs (N := N) (Nat.le_add_left _ _)
    constructive_linarith
  · obtain ⟨K, hK⟩ := expSum_neg_times_power_eventually (-s)
      (by have := OrderedFieldFacts.lt_of_not_le hs; constructive_linarith) 0
    let N := n + expStart (cutBound X) + K
    have hh := (expOfNumber_holds X (holds_hi' X n) (N := N) (Nat.le_add_right _ _)).2
    have := (hK N (Nat.le_add_left _ _)).1
    rw [OrderedFieldFacts.neg_neg s] at this
    constructive_linarith

/-- **e is rising**: X ≤ Y gives e^X ≤ e^Y. -/
theorem expOfNumber_mono {X Y : Bracket Rat} (h : X ≤ Y) : expOfNumber X ≤ expOfNumber Y := by
  have hD := zero_le_sub_of_le h
  have h1 : ofRat (1 : Rat) ≤ expOfNumber (sub Y X) := by
    have := ofRat_one_add_le_expOfNumber (c := 0) OrderedFieldFacts.le_refl hD
    rwa [OrderedFieldFacts.add_zero (1 : Rat)] at this
  have e : expOfNumber Y ≈ mul (expOfNumber X) (expOfNumber (sub Y X)) :=
    equal_trans (expOfNumber_congr (equal_symm (add_sub_equal X Y))) (expOfNumber_add_equal_mul _ _)
  have := mul_le_mul_left_of_nonneg (expOfNumber_nonneg X) h1
  exact le_of_equal_le (mul_one _) (equal_symm e) this

-- `expTerm_nonneg`: same statement as `Moves.Limits.expTerm_nonneg`, kept there (one proof per fact, Dec 17, 2026).

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem expTerm_pos {v : α} (hv : 0 < v) : ∀ p, 0 < expTerm v p
  | 0 => by simp only [expTerm]; exact OrderedFieldFacts.zero_lt_one
  | p + 1 => by
    have : 0 < expTerm v p := expTerm_pos hv p
    have hk : (0 : α) < ((p : α) + 1)⁻¹ := by
      have : (0 : α) ≤ (p : α) := OrderedFieldFacts.natCast_nonneg
      exact yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith)
    simp only [expTerm]
    exact yield_product_keeps_sign_above_zero .strict this (yield_product_keeps_sign_above_zero .strict hv hk)

end Generic

-- `expTerm_mono_base`: same statement as `Moves.Limits.SeriesProduct.expTerm_le_of_le`, kept there (one proof per fact, Dec 17, 2026).

/-- **e below one over a term of its series**: if X ≤ −v with v > 0, then e^X ≤ p!/v^p for every p. -/
theorem expOfNumber_le_inv_expTerm {X : Bracket Rat} {v : Rat} (hv : 0 < v) (h : X ≤ ofRat (-v)) (p : Nat) :
    expOfNumber X ≤ ofRat ((expTerm v p)⁻¹) := by
  have hw := expTerm_pos hv p
  have hneg : ofRat v ≤ neg X := by
    intro n; have := h n; simp only [neg, ofRat] at this ⊢; constructive_linarith
  have hE : ofRat (expTerm v p) ≤ expOfNumber (neg X) := by
    intro n
    show expTerm v p ≤ (expOfNumber (neg X)).hi n
    let s := (neg X).hi n
    have hvs : v ≤ s := hneg n
    let N := n + expStart (cutBound (neg X)) + p + 1
    have hh := (expOfNumber_holds (neg X) (holds_hi' (neg X) n) (N := N)
      (Nat.le_trans (Nat.le_add_right _ p) (Nat.le_succ _))).2
    have h1 := expTerm_le_expSum (x := s) (by constructive_linarith) (k := p) (L := N)
      (Nat.lt_succ_of_le (Nat.le_add_left p _))
    have h2 := Moves.Limits.SeriesProduct.expTerm_le_of_le (OrderedFieldFacts.le_of_lt hv) hvs p
    constructive_linarith
  have hone : mul (expOfNumber X) (expOfNumber (neg X)) ≈ ofRat (1 : Rat) :=
    equal_trans (equal_symm (expOfNumber_add_equal_mul X (neg X)))
      (equal_trans (expOfNumber_congr (sub_self X)) expOfNumber_zero_equal_one)
  intro n
  show (expOfNumber X).lo n ≤ (expTerm v p)⁻¹
  let a := (expOfNumber X).lo n
  have hwi : (0 : Rat) ≤ (expTerm v p)⁻¹ := yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hw)
  by_cases ha : a ≤ 0
  · exact OrderedFieldFacts.le_trans ha hwi
  · have haX : ofRat a ≤ expOfNumber X := fun m => (expOfNumber X).lo_le_hi_any n m
    have hm := Moves.Limits.NegativePowers.ofRat_mul_le (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le ha))
      (OrderedFieldFacts.le_of_lt hw) haX hE
    have := le_of_equal_le (equal_refl _) hone hm 0
    simp only [ofRat] at this
    have e : expTerm v p * (expTerm v p)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hw)
    have hd : a * expTerm v p * (expTerm v p)⁻¹ ≤ 1 * (expTerm v p)⁻¹ :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right this hwi
    have : a * expTerm v p * (expTerm v p)⁻¹ = a := by
      rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]
    show a ≤ (expTerm v p)⁻¹
    constructive_linarith

/-! ## log is rising, and log 2^k grows -/

theorem log_mono {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) : log x hx ≤ log y (lt_le_trans hx hxy) := by
  apply le_of_zero_le_sub
  have hb := (yield_log_rise_between_inner_and_outer_box_areas hx hxy).1
  have hy : 0 < y := lt_le_trans hx hxy
  have h0 : (0 : Rat) ≤ (y - x) * y⁻¹ :=
    yield_product_keeps_sign_above_zero .weak (by constructive_linarith)
      (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hy))
  exact le_trans (fun _ => h0) hb

theorem two_pow_pos : ∀ k : Nat, (0 : Rat) < 2 ^ k
  | 0 => by decide +kernel
  | k + 1 => by
    rw [OrderedFieldFacts.pow_succ]; exact yield_product_keeps_sign_above_zero .strict (two_pow_pos k) (by decide +kernel)

/-- **log 2^k ≥ k/2**: each doubling adds log 2 ≥ 1/2. -/
theorem half_k_le_log_two_pow : ∀ k : Nat, ofRat ((k : Rat) * (1 / 2)) ≤ log (2 ^ k) (two_pow_pos k)
  | 0 => by
    have := BracketConstructiveReals.BracketConstructiveReal.exact (log_one_equal_zero (α := Rat))
    have e := log_congr_eq (show (2 : Rat) ^ 0 = 1 by decide +kernel) (two_pow_pos 0) (by decide +kernel)
    intro n; have := (equal_trans e this).2 n; simp only [ofRat] at this ⊢
    rw [Lean.Grind.Semiring.natCast_zero]; constructive_linarith
  | k + 1 => by
    have ih := half_k_le_log_two_pow k
    have h2 : ofRat (1 / 2 : Rat) ≤ log (2 : Rat) (by decide +kernel) := by
      have := one_sub_inv_le_log (2 : Rat) (by decide +kernel)
      rwa [show (1 : Rat) - 2⁻¹ = 1 / 2 by decide +kernel] at this
    have e : log (2 ^ (k + 1)) (two_pow_pos (k + 1)) ≈ add (log (2 ^ k) (two_pow_pos k)) (log (2 : Rat) (by decide +kernel)) :=
      equal_trans (log_congr_eq (OrderedFieldFacts.pow_succ (2 : Rat) k) _ (yield_product_keeps_sign_above_zero .strict (two_pow_pos k)
        (by decide +kernel))) (yield_log_of_product_equal_sum_of_logs _ _)
    have hs := add_le_add ih h2
    have := le_of_equal_le (equal_refl _) (equal_symm e) hs
    intro n; have := this n; simp only [add, ofRat] at this ⊢
    rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]; constructive_linarith

/-! ## Joining areas over touching intervals -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem pieceSum_append : ∀ (L1 L2 : List (α × α × α × α)) (s : α),
    pieceSum s (L1 ++ L2) = pieceSum s L1 + pieceSum (pieceEnd s L1) L2
  | [], L2, s => by simp only [List.nil_append, pieceSum, pieceEnd]; rw [OrderedFieldFacts.zero_add]
  | (p, x, y, h) :: rest, L2, s => by
    simp only [List.cons_append, pieceSum, pieceEnd]
    rw [pieceSum_append rest L2 p]; constructive_ring

theorem pieceEnd_append : ∀ (L1 L2 : List (α × α × α × α)) (s : α),
    pieceEnd s (L1 ++ L2) = pieceEnd (pieceEnd s L1) L2
  | [], L2, s => rfl
  | (p, x, y, h) :: rest, L2, s => by
    simp only [List.cons_append, pieceEnd]; exact pieceEnd_append rest L2 p

theorem pieces_append' {A C : α} {P : α → α → α → Prop} : ∀ (L1 L2 : List (α × α × α × α)) (s : α),
    Pieces A C P s L1 → Pieces A C P (pieceEnd s L1) L2 → Pieces A C P s (L1 ++ L2)
  | [], L2, s, _, h2 => h2
  | (p, x, y, h) :: rest, L2, s, h1, h2 => by
    simp only [Pieces, pieceEnd] at h1 h2
    simp only [List.cons_append, Pieces]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      pieces_append' rest L2 p h1.2.2.2.2.2.2 h2⟩

theorem pieces_append {A C : α} {P : α → α → α → Prop} (L1 L2 : List (α × α × α × α)) {s s' : α}
    (h1 : Pieces A C P s L1) (hE : pieceEnd s L1 = s') (h2 : Pieces A C P s' L2) : Pieces A C P s (L1 ++ L2) :=
  pieces_append' L1 L2 s h1 (hE ▸ h2)

theorem pieces_widen {a b A C : α} {P P' : α → α → α → Prop} (hA : A ≤ a) (hC : b ≤ C)
    (hP : ∀ x y h, a ≤ x → y ≤ b → P x y h → P' x y h) :
    ∀ (L : List (α × α × α × α)) (s : α), Pieces a b P s L → Pieces A C P' s L
  | [], _, _ => trivial
  | (p, x, y, h) :: rest, s, hL => by
    simp only [Pieces] at hL ⊢
    exact ⟨OrderedFieldFacts.le_trans hA hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1,
      OrderedFieldFacts.le_trans hL.2.2.2.2.1 hC, hP x y h hL.1 hL.2.2.2.2.1 hL.2.2.2.2.2.1,
      pieces_widen hA hC hP rest p hL.2.2.2.2.2.2⟩

/-- **The box-heights setting of yield equal area and sum of areas split at point** (the move is on page 9.2.5.4.19;
    Brennan's move review, Dec 14, 2026: "Merge them"). Was: yield area over joined intervals equal sum of areas.

    Layman's: the area from a to c is the area from a to b plus the area from b to c. Lay the boxes of the two
    pieces side by side and they are boxes for the whole.

    Formal: for box heights B on [a, c], B₁ on [a, b] and B₂ on [b, c] with the same heights where they overlap,
    B.area ≈ B₁.area + B₂.area. Familiar name: additivity of the integral over adjacent intervals. Mathlib:
    `intervalIntegral.integral_add_adjacent_intervals`. -/
theorem yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights {a b c : α} (B : BoxHeights a c) (B1 : BoxHeights a b)
    (B2 : BoxHeights b c) (h1 : ∀ t (ht : a ≤ t ∧ t ≤ c) (ht1 : a ≤ t ∧ t ≤ b), B1.height t ht1 ≈ B.height t ht)
    (h2 : ∀ t (ht : a ≤ t ∧ t ≤ c) (ht2 : b ≤ t ∧ t ≤ c), B2.height t ht2 ≈ B.height t ht) :
    B.area ≈ add B1.area B2.area := by
  have hab := B1.le
  have hbc := B2.le
  -- floors of the two sides together are floors of the whole
  have fl : ∀ n1 m1 n2 m2, ofRat (gridSum a b (B1.floor m1) n1 + gridSum b c (B2.floor m2) n2) ≤ B.area := by
    intro n1 m1 n2 m2
    rw [gridSum_eq_pieceSum, gridSum_eq_pieceSum]
    have L1 := gridPieces_ok' hab n1 _ _ (fun x y q1 q2 q3 => B1.floor_ok m1 x y q1 q2 q3)
    have L2 := gridPieces_ok' hbc n2 _ _ (fun x y q1 q2 q3 => B2.floor_ok m2 x y q1 q2 q3)
    have E1 := gridPieces_end' a b (B1.floor m1) n1
    have E2 := gridPieces_end' b c (B2.floor m2) n2
    have W1 := pieces_widen (A := a) (C := c) (P' := IsFloorOn B.height) OrderedFieldFacts.le_refl hbc
      (fun x y h q1 q2 hf t ht tx ty => Bracket.le_trans (hf t ⟨ht.1, OrderedFieldFacts.le_trans ty q2⟩ tx ty)
        (h1 t ht _).1) _ _ L1
    have W2 := pieces_widen (A := a) (C := c) (P' := IsFloorOn B.height) hab OrderedFieldFacts.le_refl
      (fun x y h q1 q2 hf t ht tx ty => Bracket.le_trans (hf t ⟨OrderedFieldFacts.le_trans q1 tx, ht.2⟩ tx ty)
        (h2 t ht _).1) _ _ L2
    have := B.floor_sum_le_area (pieces_append _ _ W1 E1 W2) (by rw [pieceEnd_append, E1, E2])
    rwa [pieceSum_append, E1] at this
  have cl : ∀ n1 m1 n2 m2, B.area ≤ ofRat (gridSum a b (B1.ceiling m1) n1 + gridSum b c (B2.ceiling m2) n2) := by
    intro n1 m1 n2 m2
    rw [gridSum_eq_pieceSum, gridSum_eq_pieceSum]
    have L1 := gridPieces_ok' hab n1 _ _ (fun x y q1 q2 q3 => B1.ceiling_ok m1 x y q1 q2 q3)
    have L2 := gridPieces_ok' hbc n2 _ _ (fun x y q1 q2 q3 => B2.ceiling_ok m2 x y q1 q2 q3)
    have E1 := gridPieces_end' a b (B1.ceiling m1) n1
    have E2 := gridPieces_end' b c (B2.ceiling m2) n2
    have W1 := pieces_widen (A := a) (C := c) (P' := IsCeilingOn B.height) OrderedFieldFacts.le_refl hbc
      (fun x y h q1 q2 hf t ht tx ty => Bracket.le_trans (h1 t ht _).2
        (hf t ⟨ht.1, OrderedFieldFacts.le_trans ty q2⟩ tx ty)) _ _ L1
    have W2 := pieces_widen (A := a) (C := c) (P' := IsCeilingOn B.height) hab OrderedFieldFacts.le_refl
      (fun x y h q1 q2 hf t ht tx ty => Bracket.le_trans (h2 t ht _).2
        (hf t ⟨OrderedFieldFacts.le_trans q1 tx, ht.2⟩ tx ty)) _ _ L2
    have := B.area_le_ceiling_sum (pieces_append _ _ W1 E1 W2) (by rw [pieceEnd_append, E1, E2])
    rwa [pieceSum_append, E1] at this
  constructor
  · intro n
    show B.area.lo n ≤ (B1.area).hi n + (B2.area).hi n
    -- every ceiling of side 2 is at least B.lo n minus every ceiling of side 1
    have k2 : ∀ i2, B.area.lo n - (B1.area).hi n ≤ B2.cutHi i2 := by
      intro i2
      have k1 : ∀ i1, B.area.lo n - B2.cutHi i2 ≤ B1.cutHi i1 := by
        intro i1; have := cl (diagonalPair i1).1 (diagonalPair i1).2 (diagonalPair i2).1 (diagonalPair i2).2 n
        simp only [ofRat, BoxHeights.cutHi] at this ⊢; constructive_linarith
      have := le_runMin B1.cutHi n (fun i1 _ => k1 i1)
      simp only [BoxHeights.area, ofConsistentCuts] at this ⊢; constructive_linarith
    have := le_runMin B2.cutHi n (fun i2 _ => k2 i2)
    simp only [BoxHeights.area, ofConsistentCuts] at this ⊢; constructive_linarith
  · intro n
    show (B1.area).lo n + (B2.area).lo n ≤ B.area.hi n
    have k2 : ∀ i2, B2.cutLo i2 ≤ B.area.hi n - (B1.area).lo n := by
      intro i2
      have k1 : ∀ i1, B1.cutLo i1 ≤ B.area.hi n - B2.cutLo i2 := by
        intro i1; have := fl (diagonalPair i1).1 (diagonalPair i1).2 (diagonalPair i2).1 (diagonalPair i2).2 n
        simp only [ofRat, BoxHeights.cutLo] at this ⊢; constructive_linarith
      have := runMax_le B1.cutLo n (fun i1 _ => k1 i1)
      simp only [BoxHeights.area, ofConsistentCuts] at this ⊢; constructive_linarith
    have := runMax_le B2.cutLo n (fun i2 _ => k2 i2)
    simp only [BoxHeights.area, ofConsistentCuts] at this ⊢; constructive_linarith

end Generic

/-! ## Γ's height: rising t^s times falling e^(−t)/t -/

section Height

theorem pos_of_ge {a t : Rat} (ha : 0 < a) (h : a ≤ t) : 0 < t := lt_le_trans ha h

/-- t^s is rising in t for s ≥ 0. -/
theorem pow_rises (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) : powOfNumber x hx S ≤ powOfNumber y hy S :=
  expOfNumber_mono (mul_le_mul_left_of_nonneg hS (log_mono hx hxy))

/-- e^(−t)/t, the falling part. -/
def fallingPart (t : Rat) : Bracket Rat := mul (ofRat t⁻¹) (exp (-t))

theorem fallingPart_nonneg {t : Rat} (ht : 0 < t) : ofRat (0 : Rat) ≤ fallingPart t :=
  zero_le_mul (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt ht))
    (exp_neg_between_zero_and_two_over t (OrderedFieldFacts.le_of_lt ht)).1

theorem fallingPart_falls {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) : fallingPart y ≤ fallingPart x :=
  bracket_mul_le_mul_of_nonneg
    (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (lt_le_trans hx hxy)))
    (exp_neg_between_zero_and_two_over y (OrderedFieldFacts.le_of_lt (lt_le_trans hx hxy))).1
    (fun _ => inv_le_inv_of_le hx hxy) (exp_neg_antitone (OrderedFieldFacts.le_of_lt hx) hxy)

/-- **Γ's height t^(s−1)·e^(−t) on [a, b], 0 < a**, as rising t^s times falling e^(−t)/t: one shape for every
    s ≥ 0, no cases. -/
def gammaShape (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : RisingFalling a b where
  le := hab
  rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  falling t _ := fallingPart t
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := fallingPart_nonneg (pos_of_ge ha ht.1)
  rises _ _ _ _ hxy := pow_rises S hS _ _ hxy
  falls _ _ hx _ hxy := fallingPart_falls (pos_of_ge ha hx.1) hxy

/-- The area under Γ's height on [a, b], 0 < a. -/
def gammaPiece (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : Bracket Rat := (gammaShape S hS ha hab).toBoxHeights.area

/-- Pieces over touching intervals add up. -/
theorem gammaPiece_join (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    gammaPiece S hS ha (OrderedFieldFacts.le_trans hab hbc) ≈
      add (gammaPiece S hS ha hab) (gammaPiece S hS (lt_le_trans ha hab) hbc) :=
  yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _ (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _)


/-! ## One box over a piece -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem area_le_one_box {a b : α} (B : BoxHeights a b) {h : α} (hc : ∀ t ht, B.height t ht ≤ ofRat h) :
    B.area ≤ ofRat (h * (b - a)) := by
  have := B.area_le_ceiling_sum (U := [(b, a, b, h)])
    ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, B.le, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl,
      fun t ht _ _ => hc t ht, trivial⟩ rfl
  simp only [pieceSum] at this; rwa [OrderedFieldFacts.add_zero] at this

theorem zero_le_area_of_nonneg {a b : α} (B : BoxHeights a b) (h0 : ∀ t ht, ofRat (0 : α) ≤ B.height t ht) :
    ofRat (0 : α) ≤ B.area := by
  have := B.floor_sum_le_area (L := [(b, a, b, 0)])
    ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, B.le, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl,
      fun t ht _ _ => h0 t ht, trivial⟩ rfl
  simp only [pieceSum] at this; rwa [OrderedFieldFacts.add_zero, OrderedFieldFacts.zero_mul] at this

end Generic

theorem rising_falling_area_nonneg {a b : Rat} (R : RisingFalling a b) : ofRat (0 : Rat) ≤ R.toBoxHeights.area :=
  zero_le_area_of_nonneg _ fun t ht => zero_le_mul (R.rising_nonneg t ht) (R.falling_nonneg t ht)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The area of a rising-times-falling height is at most its corner box, r · f · (b − a), read off the field
    `RisingFalling.height_at_most_corner` (was the move yield rising falling area at most corner box, dropped in
    Brennan's move review, Dec 14, 2026: the corner height is now a field). Familiar name: bounding an integral by
    its sup times the length. Mathlib: `intervalIntegral.integral_mono_on` with `intervalIntegral.integral_const`. -/
theorem rising_falling_area_at_most_corner_box {a b : α} (R : RisingFalling a b) {r f : α}
    (hr : R.rising b ⟨R.le, OrderedFieldFacts.le_refl⟩ ≤ ofRat r) (hf : R.falling a ⟨OrderedFieldFacts.le_refl, R.le⟩ ≤ ofRat f) :
    R.toBoxHeights.area ≤ ofRat (r * f * (b - a)) :=
  area_le_one_box _ fun t ht => le_trans (R.height_at_most_corner t ht)
    (le_of_equal_le (equal_refl _) (mul_ofRat_equal r f)
      (bracket_mul_le_mul_of_nonneg (R.rising_nonneg _ _) (R.falling_nonneg _ _) hr hf))

/-! ## Signs and small facts -/

theorem neg_le_ofRat_neg {X : Bracket α} {c : α} (h : ofRat c ≤ X) : neg X ≤ ofRat (-c) := fun n => by
  have := h n; simp only [neg, ofRat] at this ⊢; constructive_linarith

theorem scale_le_of_nonpos {S : Bracket α} {c σ : α} (hc : c ≤ 0) (hσ : ofRat σ ≤ S) :
    scale c S ≤ ofRat (c * σ) := fun n => by
  have h := hσ n
  simp only [ofRat] at h
  unfold scale
  split
  · have e : c = 0 := by constructive_linarith
    subst e; simp only [scaleOfNonneg, ofRat]; constructive_linarith
  · simp only [neg, scaleOfNonneg, ofRat]
    have : 0 ≤ -c * (S.hi n - σ) :=
      OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
    constructive_linarith

end Generic

/-- S times a number at most c ≤ 0 is at most c·σ when S is at least σ. -/
theorem mul_le_of_le_nonpos {S L : Bracket Rat} {c σ : Rat} (hS : ofRat (0 : Rat) ≤ S) (hσ : ofRat σ ≤ S) (hc : c ≤ 0)
    (hL : L ≤ ofRat c) : mul S L ≤ ofRat (c * σ) :=
  le_trans (mul_le_mul_left_of_nonneg hS hL)
    (le_of_equal_le (equal_symm (equal_trans (mul_comm _ _) (mul_ofRat_equal_scale c S))) (equal_refl _)
      (scale_le_of_nonpos hc hσ))

theorem log_inv_two_pow_le (k : Nat) :
    log ((2:Rat) ^ k)⁻¹ (yield_inverse_keeps_sign_above_zero .strict (two_pow_pos k)) ≤ ofRat (-((k:Rat) * (1/2))) :=
  le_of_equal_le (equal_symm (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg _ (two_pow_pos k)))) (equal_refl _)
    (neg_le_ofRat_neg (half_k_le_log_two_pow k))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem expTerm_two (v : α) : expTerm v 2 = v * v * (1/2) := by
  have e2 : ((1 : Nat) : α) + 1 = 2 := by rw [Semiring.natCast_one]; constructive_ring
  simp only [expTerm]
  rw [Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one, e2]
  constructive_linarith

end Generic

/-- e^(−x)/x is at most 2/x. -/
theorem fallingPart_le {x : Rat} (hx : 0 < x) : fallingPart x ≤ ofRat (x⁻¹ * 2) := by
  have b := exp_neg_between_zero_and_two_over x (OrderedFieldFacts.le_of_lt hx)
  have i1 : (1 + x)⁻¹ ≤ (1:Rat)⁻¹ := inv_le_inv_of_le (by decide +kernel) (by constructive_linarith)
  have i2 : (1:Rat)⁻¹ = 1 := by decide +kernel
  exact le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hx)) b.1
      (le_refl _) (le_trans b.2 (fun _ => show 2 * (1 + x)⁻¹ ≤ (2:Rat) by constructive_linarith)))

/-! ## Near 0: doubling shells -/

/-- At the right end y = 2^(−k) of a shell, y^s ≤ 8/(σ²k²). -/
theorem pow_inv_two_pow_le (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S)
    (k : Nat) (hk : 1 ≤ k) (hy : 0 < ((2:Rat) ^ k)⁻¹) :
    powOfNumber ((2:Rat) ^ k)⁻¹ hy S ≤ ofRat ((expTerm ((k:Rat) * (1/2) * σ) 2)⁻¹) := by
  have hk' : (1:Rat) ≤ k := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := Rat) hk; rwa [Lean.Grind.Semiring.natCast_one] at this
  have hv : 0 < (k:Rat) * (1/2) * σ := yield_product_keeps_sign_above_zero .strict (by constructive_linarith) hσ0
  have := mul_le_of_le_nonpos hS hσ (show -((k:Rat) * (1/2)) ≤ 0 by constructive_linarith) (log_inv_two_pow_le k)
  rw [show -((k:Rat) * (1/2)) * σ = -((k:Rat) * (1/2) * σ) by constructive_ring] at this
  exact expOfNumber_le_inv_expTerm hv this 2

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- (1/2)⁻¹ = 2 and 2⁻¹ = 1/2, for rewriting numeral inverses. -/
theorem inv_half_two : ((1 : α) / 2)⁻¹ = 2 ∧ (2 : α)⁻¹ = 1 / 2 := by
  have h2 : (0 : α) < 2 := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  have hh : (0 : α) < 1 / 2 := by constructive_linarith
  exact ⟨OrderedFieldFacts.eq_of_mul_eq_one (OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hh))
      (show (2 : α) * (1 / 2) = 1 by constructive_linarith),
    OrderedFieldFacts.eq_of_mul_eq_one (OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt h2))
      (show (1 : α) / 2 * 2 = 1 by constructive_linarith)⟩

theorem inner_numeric {σ k w : α} (hσ : 0 < σ) (hk : 1 ≤ k) (hw : 0 < w) :
    (k * (1/2) * σ * (k * (1/2) * σ) * (1/2))⁻¹ * ((w * 2)⁻¹⁻¹ * 2) * (w⁻¹ - (w * 2)⁻¹) ≤
      32 * (σ * σ)⁻¹ * (k⁻¹ - (k + 1)⁻¹) := by
  have eL : (k * (1/2) * σ * (k * (1/2) * σ) * (1/2))⁻¹ * ((w * 2)⁻¹⁻¹ * 2) * (w⁻¹ - (w * 2)⁻¹) =
      16 * (σ⁻¹ * σ⁻¹ * (k⁻¹ * k⁻¹)) := by
    have F1 : σ⁻¹ * σ⁻¹ * (k⁻¹ * k⁻¹) * (w * w⁻¹) = σ⁻¹ * σ⁻¹ * (k⁻¹ * k⁻¹) := by
      rw [OrderedFieldFacts.mul_inv_cancel w (OrderedFieldFacts.ne_of_gt hw), OrderedFieldFacts.mul_one]
    simp only [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv, inv_half_two.1, inv_half_two.2]
    constructive_linarith
  have hk0 : 0 < k := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  have hsi : 0 ≤ σ⁻¹ * σ⁻¹ := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.inv_nonneg_of_nonneg
    (OrderedFieldFacts.le_of_lt hσ)) (OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hσ))
  have m : σ⁻¹ * σ⁻¹ * (k⁻¹ * k⁻¹) ≤ σ⁻¹ * σ⁻¹ * (2 * (k⁻¹ * (k + 1)⁻¹)) :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.inv_mul_inv_le_two_inv_mul_inv_succ hk) hsi
  rw [eL, OrderedFieldFacts.inv_sub_inv_succ hk0, OrderedFieldFacts.inv_mul_rev]
  constructive_linarith

end Generic

end Height

section Shells

/-- Where the inner end sits after j steps: 2^(−(j+1)). -/
def innerEnd (j : Nat) : Rat := ((2:Rat) ^ (j + 1))⁻¹

theorem innerEnd_pos (j : Nat) : 0 < innerEnd j := yield_inverse_keeps_sign_above_zero .strict (two_pow_pos _)

theorem innerEnd_succ_le (j : Nat) : innerEnd (j + 1) ≤ innerEnd j := by
  have := two_pow_pos (j + 1)
  have e : (2:Rat) ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := OrderedFieldFacts.pow_succ _ _
  simp only [innerEnd]; rw [e]
  exact inv_le_inv_of_le this (by constructive_linarith)

/-- One shell [2^(−(k+1)), 2^(−k)] holds area at most 32/σ² · (1/k − 1/(k+1)). -/
theorem inner_shell_le (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) (k : Nat)
    (hk : 1 ≤ k) (hx : 0 < ((2:Rat) ^ (k + 1))⁻¹) (hxy : ((2:Rat) ^ (k + 1))⁻¹ ≤ ((2:Rat) ^ k)⁻¹) :
    gammaPiece S hS hx hxy ≤ ofRat (32 * (σ * σ)⁻¹ * ((k:Rat)⁻¹ - ((k:Rat) + 1)⁻¹)) := by
  refine le_trans (rising_falling_area_at_most_corner_box (gammaShape S hS hx hxy)
    (pow_inv_two_pow_le S hS hσ0 hσ k hk _) (fallingPart_le hx)) (fun _ => ?_)
  show _ ≤ _
  have hw := two_pow_pos k
  have hk' : (1:Rat) ≤ k := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := Rat) hk; rwa [Lean.Grind.Semiring.natCast_one] at this
  simp only [ofRat]
  rw [expTerm_two, OrderedFieldFacts.pow_succ]
  exact inner_numeric hσ0 hk' hw

end Shells

/-! ## Far out: pieces [u, u + 1] -/

section Far

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem two_mul_pow (u : α) : ∀ K : Nat, (2 * u) ^ K = 2 ^ K * u ^ K
  | 0 => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; constructive_ring
  | K + 1 => by
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, two_mul_pow u K]
    constructive_ring

end Generic

/-- **t^K at a whole number K** is the fraction t^K. -/
theorem powOfNumber_whole {t : Rat} (ht : 0 < t) : ∀ K : Nat, powOfNumber t ht (ofRat (K : Rat)) ≈ ofRat (t ^ K)
  | 0 => by
    rw [OrderedFieldFacts.pow_zero, Lean.Grind.Semiring.natCast_zero]; exact powOfNumber_zero_equal_one t ht
  | K + 1 => by
    have e : ofRat ((K + 1 : Nat) : Rat) ≈ add (ofRat (K : Rat)) (ofRat (1 : Rat)) := by
      have := add_ofRat (K : Rat) 1
      rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]; exact ⟨this.2, this.1⟩
    refine equal_trans (powOfNumber_congr t ht e) (equal_trans (powOfNumber_add_equal_mul t ht _ _) ?_)
    refine equal_trans (mul_congr (powOfNumber_whole ht K) (powOfNumber_one_equal ht)) ?_
    rw [OrderedFieldFacts.pow_succ]; exact mul_ofRat_equal _ _

theorem log_nonneg_of_one_le {t : Rat} (ht : 0 < t) (h1 : 1 ≤ t) : ofRat (0 : Rat) ≤ log t ht := by
  have i : t⁻¹ ≤ (1:Rat)⁻¹ := inv_le_inv_of_le (by decide +kernel) h1
  have i2 : (1:Rat)⁻¹ = 1 := by decide +kernel
  exact le_trans (fun _ => show (0:Rat) ≤ 1 - t⁻¹ by constructive_linarith) (one_sub_inv_le_log t ht)

/-- Past 1, t^s ≤ t^K when s ≤ K. -/
theorem pow_le_whole_of_one_le (S : Bracket Rat) {K : Nat} (hK : S ≤ ofRat (K : Rat)) {t : Rat} (ht : 0 < t) (h1 : 1 ≤ t) :
    powOfNumber t ht S ≤ ofRat (t ^ K) := by
  have hL := log_nonneg_of_one_le ht h1
  have m : mul S (log t ht) ≤ mul (ofRat (K : Rat)) (log t ht) :=
    le_of_equal_le (mul_comm _ _) (mul_comm _ _) (mul_le_mul_left_of_nonneg hL hK)
  exact le_of_equal_le (equal_refl _) (powOfNumber_whole ht K) (expOfNumber_mono m)

/-- e^(−u)/u ≤ 1/(u · u^p/p!) for u > 0. -/
theorem fallingPart_le_inv_expTerm {u : Rat} (hu : 0 < u) (p : Nat) :
    fallingPart u ≤ ofRat (u⁻¹ * (expTerm u p)⁻¹) := by
  have e : exp (-u) ≤ ofRat ((expTerm u p)⁻¹) :=
    le_of_equal_le (expOfNumber_ofRat_equal (-u)) (equal_refl _) (expOfNumber_le_inv_expTerm hu (le_refl _) p)
  exact le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hu))
      (exp_neg_between_zero_and_two_over u (OrderedFieldFacts.le_of_lt hu)).1 (le_refl _) e)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem far_numeric {u T P Q F : α} (hu : 1 ≤ u) (hT : 0 < T) (hP : 0 < P) (hF : 0 < F) (hQ : Q ≤ T * P) :
    Q * (u⁻¹ * (P * u * u * F⁻¹)⁻¹) * (u + 1 - u) ≤ T * 2 * F * (u⁻¹ - (u + 1)⁻¹) := by
  have eL : Q * (u⁻¹ * (P * u * u * F⁻¹)⁻¹) * (u + 1 - u) = Q * P⁻¹ * (F * (u⁻¹ * u⁻¹ * u⁻¹)) := by
    simp only [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv]; constructive_ring
  have hu0 : 0 < u := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  have ui := OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hu0)
  have hW : 0 ≤ F * (u⁻¹ * u⁻¹ * u⁻¹) := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hF)
    (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg ui ui) ui)
  have m1 : Q * P⁻¹ ≤ T := by
    have h := OrderedFieldFacts.mul_le_mul_of_nonneg_right hQ
      (OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hP))
    rwa [OrderedFieldFacts.mul_assoc, OrderedFieldFacts.mul_inv_cancel P (OrderedFieldFacts.ne_of_gt hP),
      OrderedFieldFacts.mul_one] at h
  have c1 : u⁻¹ * u⁻¹ * u⁻¹ ≤ u⁻¹ * u⁻¹ * 1 :=
    OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.inv_le_one_of_one_le hu)
      (OrderedFieldFacts.mul_nonneg ui ui)
  have c3 : u⁻¹ * u⁻¹ * u⁻¹ ≤ 2 * (u⁻¹ * (u + 1)⁻¹) := by
    have := OrderedFieldFacts.inv_mul_inv_le_two_inv_mul_inv_succ hu; constructive_linarith
  have hTF : 0 ≤ T * F := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hT) (OrderedFieldFacts.le_of_lt hF)
  rw [eL, OrderedFieldFacts.inv_sub_inv_succ hu0]
  calc Q * P⁻¹ * (F * (u⁻¹ * u⁻¹ * u⁻¹)) ≤ T * (F * (u⁻¹ * u⁻¹ * u⁻¹)) :=
        OrderedFieldFacts.mul_le_mul_of_nonneg_right m1 hW
    _ = T * F * (u⁻¹ * u⁻¹ * u⁻¹) := by constructive_ring
    _ ≤ T * F * (2 * (u⁻¹ * (u + 1)⁻¹)) := OrderedFieldFacts.mul_le_mul_of_nonneg_left c3 hTF
    _ = T * 2 * F * (u⁻¹ * (u + 1)⁻¹) := by constructive_ring

end Generic

/-- **One far piece** [u, u + 1], u ≥ 1, holds area at most 2^(K+1)(K+2)! · (1/u − 1/(u+1)) when s ≤ K. -/
theorem far_piece_le (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {K : Nat} (hK : S ≤ ofRat (K : Rat)) {u : Rat} (hu : 1 ≤ u)
    (hu0 : 0 < u) (hle : u ≤ u + 1) :
    gammaPiece S hS hu0 hle ≤ ofRat ((2:Rat) ^ (K + 1) * (fact (K + 2) : Rat) * (u⁻¹ - (u + 1)⁻¹)) := by
  have hF : (0:Rat) < (fact (K + 2) : Rat) := OrderedFieldFacts.natCast_pos.mpr (fact_pos (K + 2))
  have hr := pow_le_whole_of_one_le S hK (lt_le_trans hu0 hle) (show 1 ≤ u + 1 by constructive_linarith)
  refine le_trans (rising_falling_area_at_most_corner_box (gammaShape S hS hu0 hle) (r := (u + 1) ^ K) hr
    (fallingPart_le_inv_expTerm hu0 (K + 2))) (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat]
  have hE : expTerm u (K + 2) = u ^ K * u * u * (fact (K + 2) : Rat)⁻¹ := by
    have := expTerm_mul_fact u (K + 2)
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ] at this
    have e : (fact (K + 2) : Rat) * (fact (K + 2) : Rat)⁻¹ = 1 :=
      OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hF)
    calc expTerm u (K + 2) = expTerm u (K + 2) * ((fact (K + 2) : Rat) * (fact (K + 2) : Rat)⁻¹) := by
          rw [e, OrderedFieldFacts.mul_one]
      _ = expTerm u (K + 2) * (fact (K + 2) : Rat) * (fact (K + 2) : Rat)⁻¹ := by constructive_ring
      _ = _ := by rw [this]
  rw [hE, OrderedFieldFacts.pow_succ]
  have hP := pow_pos_of_pos hu0 K
  have hQ := pow_le_pow_of_le (show (0:Rat) ≤ u + 1 by constructive_linarith)
    (show u + 1 ≤ 2 * u by constructive_linarith) K
  rw [two_mul_pow] at hQ
  exact far_numeric hu (pow_pos_of_pos (by decide +kernel) K) hP hF hQ

end Far

/-! ## Γ(s) out to both ends -/

section Assemble

/-- One over (j + 1). -/
def overNext (j : Nat) : Rat := ((j : Rat) + 1)⁻¹

theorem overNext_pos (j : Nat) : 0 < overNext j :=
  yield_inverse_keeps_sign_above_zero .strict
    (by have : (0 : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_nonneg; constructive_linarith)

theorem overNext_anti {j m : Nat} (h : j ≤ m) : overNext m ≤ overNext j := by
  have hjm : (j : Rat) ≤ (m : Rat) := OrderedFieldFacts.natCast_le_natCast_of_le h
  exact inv_le_inv_of_le (by have : (0 : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_nonneg; constructive_linarith)
    (by constructive_linarith)

theorem overNext_small (C : Rat) (hC : 0 ≤ C) (ε : Rat) (hε : 0 < ε) : ∃ J, ∀ j, J ≤ j → C * overNext j ≤ ε := by
  refine ⟨(C * ε⁻¹).ceil.toNat, fun j hj => ?_⟩
  have hA := le_ceil_toNat (C * ε⁻¹)
  have hJ : ((C * ε⁻¹).ceil.toNat : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_le_natCast_of_le hj
  have hw : 0 < C * ε⁻¹ + 1 := by
    have : 0 ≤ C * ε⁻¹ := yield_product_keeps_sign_above_zero .weak hC
      (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hε))
    constructive_linarith
  have i := inv_le_inv_of_le hw (show C * ε⁻¹ + 1 ≤ (j : Rat) + 1 by constructive_linarith)
  have m : 0 ≤ C * ((C * ε⁻¹ + 1)⁻¹ - overNext j) := yield_product_keeps_sign_above_zero .weak hC
    (show 0 ≤ (C * ε⁻¹ + 1)⁻¹ - overNext j by simp only [overNext]; constructive_linarith)
  have e : C * (C * ε⁻¹ + 1)⁻¹ = ε - ε * (C * ε⁻¹ + 1)⁻¹ := by
    have G1 : ε * ((C * ε⁻¹ + 1) * (C * ε⁻¹ + 1)⁻¹) = ε := by
      rw [OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hw), OrderedFieldFacts.mul_one]
    have G2 : C * (C * ε⁻¹ + 1)⁻¹ * (ε * ε⁻¹) = C * (C * ε⁻¹ + 1)⁻¹ := by
      rw [OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hε), OrderedFieldFacts.mul_one]
    constructive_linarith
  have p : 0 ≤ ε * (C * ε⁻¹ + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hε)
    (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hw))
  constructive_linarith

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem one_le_two_pow : ∀ k : Nat, (1:α) ≤ 2 ^ k
  | 0 => by rw [OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_refl
  | k + 1 => by
    rw [OrderedFieldFacts.pow_succ]; have : (1:α) ≤ 2 ^ k := one_le_two_pow k; constructive_linarith

end Generic

theorem innerEnd_le_one (j : Nat) : innerEnd j ≤ 1 := by
  have i := inv_le_inv_of_le (by decide +kernel) (one_le_two_pow (α := Rat) (j + 1))
  have e : (1:Rat)⁻¹ = 1 := by decide +kernel
  simp only [innerEnd]; constructive_linarith

/-- Where the outer end sits after j steps: j + 1. -/
def outerEnd (j : Nat) : Rat := (j : Rat) + 1

theorem one_le_outerEnd (j : Nat) : 1 ≤ outerEnd j := by
  have : (0 : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_nonneg; simp only [outerEnd]; constructive_linarith

theorem innerEnd_le_outerEnd (j : Nat) : innerEnd j ≤ outerEnd j :=
  OrderedFieldFacts.le_trans (innerEnd_le_one j) (one_le_outerEnd j)

theorem innerEnd_anti (j : Nat) : ∀ d, innerEnd (j + d) ≤ innerEnd j
  | 0 => OrderedFieldFacts.le_refl
  | d + 1 => OrderedFieldFacts.le_trans (innerEnd_succ_le (j + d)) (innerEnd_anti j d)

theorem outerEnd_mono (j d : Nat) : outerEnd j ≤ outerEnd (j + d) := by
  simp only [outerEnd]; rw [OrderedFieldFacts.natCast_add]
  have : (0 : Rat) ≤ (d : Rat) := OrderedFieldFacts.natCast_nonneg; constructive_linarith

/-- **Shell bounds**: pieces of area over [x, y] (0 < x ≤ y) that join, and two chains of ends, inner ends falling
    toward 0 and outer ends rising, with each shell between neighbouring ends holding at most a constant times
    1/(k + 1) − 1/(k + 2). Plain words: if every ring of an area, near 0 and far out, is small enough that the rings
    telescope, the area out to both ends settles. Formal: from these fields, `ShellBounds.outward` is an
    `OutwardAreas` whose step-j area is the piece from inner j to outer j, with tail (nearC + farC)/(j + 1).
    Standard terms: comparison test for improper integrals, dyadic (shell) decomposition (analysis). Used for Γ
    (this page) and B(a, b) (page 9.2.5.4.48). -/
structure ShellBounds where
  piece : (x y : Rat) → 0 < x → x ≤ y → Bracket Rat
  piece_nonneg : ∀ x y hx hxy, ofRat (0 : Rat) ≤ piece x y hx hxy
  piece_join : ∀ {x y z : Rat} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z),
    piece x z hx (OrderedFieldFacts.le_trans hxy hyz) ≈ add (piece x y hx hxy) (piece y z (lt_le_trans hx hxy) hyz)
  piece_zero : ∀ x hx, piece x x hx OrderedFieldFacts.le_refl ≤ ofRat (0 : Rat)
  inner : Nat → Rat
  outer : Nat → Rat
  inner_pos : ∀ j, 0 < inner j
  inner_succ_le : ∀ j, inner (j + 1) ≤ inner j
  inner_le_outer : ∀ j, inner j ≤ outer j
  outer_le_succ : ∀ j, outer j ≤ outer (j + 1)
  nearC : Rat
  farC : Rat
  nearC_nonneg : 0 ≤ nearC
  farC_nonneg : 0 ≤ farC
  near_shell : ∀ k, piece (inner (k + 1)) (inner k) (inner_pos (k + 1)) (inner_succ_le k) ≤
    ofRat (nearC * (overNext k - overNext (k + 1)))
  far_shell : ∀ k, piece (outer k) (outer (k + 1)) (lt_le_trans (inner_pos k) (inner_le_outer k)) (outer_le_succ k) ≤
    ofRat (farC * (overNext k - overNext (k + 1)))

namespace ShellBounds

variable (B : ShellBounds)

theorem inner_anti (j : Nat) : ∀ d, B.inner (j + d) ≤ B.inner j
  | 0 => OrderedFieldFacts.le_refl
  | d + 1 => OrderedFieldFacts.le_trans (B.inner_succ_le (j + d)) (inner_anti j d)

theorem outer_mono (j : Nat) : ∀ d, B.outer j ≤ B.outer (j + d)
  | 0 => OrderedFieldFacts.le_refl
  | d + 1 => OrderedFieldFacts.le_trans (outer_mono j d) (B.outer_le_succ (j + d))

theorem outer_pos (j : Nat) : 0 < B.outer j := lt_le_trans (B.inner_pos j) (B.inner_le_outer j)

/-- The band between the inner ends of steps j and j + d holds at most nearC · (1/(j+1) − 1/(j+d+1)). -/
theorem near_band (j : Nat) : ∀ d, B.piece (B.inner (j + d)) (B.inner j) (B.inner_pos (j + d)) (B.inner_anti j d) ≤
    ofRat (B.nearC * (overNext j - overNext (j + d)))
  | 0 => le_trans (B.piece_zero _ _) (fun _ => by simp only [ofRat, Nat.add_zero]; constructive_linarith)
  | d + 1 => by
    have J := B.piece_join (B.inner_pos (j + (d + 1))) (B.inner_succ_le (j + d)) (B.inner_anti j d)
    have sh := B.near_shell (j + d)
    have ih := near_band j d
    refine le_of_equal_le (equal_symm J) (equal_refl _) (le_trans (add_le_add sh ih) ?_)
    intro n
    simp only [add, ofRat, ← Nat.add_assoc]
    constructive_linarith

/-- The band between the outer ends of steps j and j + d holds at most farC · (1/(j+1) − 1/(j+d+1)). -/
theorem far_band (j : Nat) : ∀ d, B.piece (B.outer j) (B.outer (j + d)) (B.outer_pos j) (B.outer_mono j d) ≤
    ofRat (B.farC * (overNext j - overNext (j + d)))
  | 0 => le_trans (B.piece_zero _ _) (fun _ => by simp only [ofRat, Nat.add_zero]; constructive_linarith)
  | d + 1 => by
    have J := B.piece_join (B.outer_pos j) (B.outer_mono j d) (B.outer_le_succ (j + d))
    have f := B.far_shell (j + d)
    have ih := far_band j d
    refine le_of_equal_le (equal_symm J) (equal_refl _) (le_trans (add_le_add ih f) ?_)
    intro n
    simp only [add, ofRat, ← Nat.add_assoc]
    constructive_linarith

/-- The area out to step j: from inner j to outer j. -/
def step (j : Nat) : Bracket Rat := B.piece (B.inner j) (B.outer j) (B.inner_pos j) (B.inner_le_outer j)

theorem step_split (j d : Nat) :
    B.step (j + d) ≈ add (B.piece (B.inner (j + d)) (B.inner j) (B.inner_pos (j + d)) (B.inner_anti j d))
      (add (B.step j) (B.piece (B.outer j) (B.outer (j + d)) (B.outer_pos j) (B.outer_mono j d))) :=
  equal_trans (B.piece_join (B.inner_pos (j + d)) (B.inner_anti j d)
      (OrderedFieldFacts.le_trans (B.inner_le_outer j) (B.outer_mono j d)))
    (add_congr (equal_refl _) (B.piece_join (B.inner_pos j) (B.inner_le_outer j) (B.outer_mono j d)))

theorem step_settle (j m : Nat) (h : j ≤ m) :
    B.step j ≤ add (B.step m) (ofRat ((B.nearC + B.farC) * overNext j)) ∧
      B.step m ≤ add (B.step j) (ofRat ((B.nearC + B.farC) * overNext j)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have sp := B.step_split j d
  have I0 := B.piece_nonneg _ _ (B.inner_pos (j + d)) (B.inner_anti j d)
  have O0 := B.piece_nonneg _ _ (B.outer_pos j) (B.outer_mono j d)
  have I1 := B.near_band j d
  have O1 := B.far_band j d
  have c1 := B.nearC_nonneg
  have c2 := B.farC_nonneg
  have p1 : 0 ≤ B.nearC * overNext (j + d) :=
    OrderedFieldFacts.mul_nonneg c1 (OrderedFieldFacts.le_of_lt (overNext_pos (j + d)))
  have p2 : 0 ≤ B.farC * overNext (j + d) :=
    OrderedFieldFacts.mul_nonneg c2 (OrderedFieldFacts.le_of_lt (overNext_pos (j + d)))
  have q1 : 0 ≤ B.nearC * overNext j := OrderedFieldFacts.mul_nonneg c1 (OrderedFieldFacts.le_of_lt (overNext_pos j))
  have q2 : 0 ≤ B.farC * overNext j := OrderedFieldFacts.mul_nonneg c2 (OrderedFieldFacts.le_of_lt (overNext_pos j))
  constructor
  · refine le_trans ?_ (add_le_add sp.2 (le_refl _))
    intro n
    have a := I0 n; have b := O0 n; have c := (B.step j).lo_le_hi n
    simp only [add, ofRat] at a b c ⊢
    constructive_linarith
  · refine le_trans sp.1 ?_
    intro n
    have a := I1 n; have b := O1 n; have c := (B.step j).lo_le_hi n
    simp only [add, ofRat] at a b c ⊢
    constructive_linarith

/-- **The area out to both ends** from shell bounds: steps j with tail (nearC + farC)/(j + 1). -/
def outward : OutwardAreas where
  area := B.step
  tail j := (B.nearC + B.farC) * overNext j
  tail_nonneg j := yield_product_keeps_sign_above_zero .weak (show 0 ≤ B.nearC + B.farC by
    have := B.nearC_nonneg; have := B.farC_nonneg; constructive_linarith) (OrderedFieldFacts.le_of_lt (overNext_pos j))
  tail_small ε hε := by
    obtain ⟨J, hJ⟩ := overNext_small (B.nearC + B.farC)
      (by have := B.nearC_nonneg; have := B.farC_nonneg; constructive_linarith) ε hε
    exact ⟨J, hJ J (Nat.le_refl _)⟩
  settle := B.step_settle

end ShellBounds

variable (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) {K : Nat} (hK : S ≤ ofRat (K : Rat))

/-- The constant of the shells near 0: 32/σ². -/
def nearConst (σ : Rat) : Rat := 32 * (σ * σ)⁻¹

/-- The constant of the pieces far out: 2^(K+1)·(K+2)!. -/
def farConst (K : Nat) : Rat := (2:Rat) ^ (K + 1) * (fact (K + 2) : Rat)

theorem nearConst_nonneg {σ : Rat} (hσ0 : 0 < σ) : 0 ≤ nearConst σ := by
  have : 0 ≤ (σ * σ)⁻¹ := OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.mul_nonneg
    (OrderedFieldFacts.le_of_lt hσ0) (OrderedFieldFacts.le_of_lt hσ0))
  simp only [nearConst]; constructive_linarith

theorem farConst_nonneg (K : Nat) : 0 ≤ farConst K := by
  have hF : (0:Rat) < (fact (K + 2) : Rat) := OrderedFieldFacts.natCast_pos.mpr (fact_pos (K + 2))
  exact yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (pow_pos_of_pos (by decide +kernel) _))
    (OrderedFieldFacts.le_of_lt hF)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- A piece of no width holds no area. -/
theorem zero_width_area_le_zero {a : α} (R : RisingFalling a a) : R.toBoxHeights.area ≤ ofRat (0 : α) :=
  le_trans (rising_falling_area_at_most_corner_box R (r := (R.rising a ⟨R.le, OrderedFieldFacts.le_refl⟩).hi 0)
      (f := (R.falling a ⟨OrderedFieldFacts.le_refl, R.le⟩).hi 0) (fun n => lo_le_hi_any _ n 0)
      (fun n => lo_le_hi_any _ n 0))
    (fun _ => by simp only [ofRat]; constructive_linarith)

end Generic


include hσ0 hσ hK in
/-- **Γ's shells**: halving shells near 0 hold at most 32/σ² · (1/k − 1/(k+1)), unit pieces far out at most
    2^(K+1)(K+2)! · (1/u − 1/(u+1)). -/
def gammaShells : ShellBounds where
  piece _ _ hx hxy := gammaPiece S hS hx hxy
  piece_nonneg _ _ hx hxy := rising_falling_area_nonneg (gammaShape S hS hx hxy)
  piece_join hx hxy hyz := gammaPiece_join S hS hx hxy hyz
  piece_zero _ hx := zero_width_area_le_zero (gammaShape S hS hx OrderedFieldFacts.le_refl)
  inner := innerEnd
  outer := outerEnd
  inner_pos := innerEnd_pos
  inner_succ_le := innerEnd_succ_le
  inner_le_outer := innerEnd_le_outerEnd
  outer_le_succ j := by
    simp only [outerEnd]; rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]; constructive_linarith
  nearC := nearConst σ
  farC := farConst K
  nearC_nonneg := nearConst_nonneg hσ0
  farC_nonneg := farConst_nonneg K
  near_shell k := by
    have sh := inner_shell_le S hS hσ0 hσ (k + 1) (by constructive_linarith) (innerEnd_pos (k + 1)) (innerEnd_succ_le k)
    have e1 : ((k + 1 : Nat) : Rat)⁻¹ = overNext k := by
      simp only [overNext]; rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    have e2 : (((k + 1 : Nat) : Rat) + 1)⁻¹ = overNext (k + 1) := by simp only [overNext]
    rw [e1, e2] at sh
    exact sh
  far_shell k := by
    have fp : ∀ {u b : Rat} (hb : u + 1 = b) (hu : 1 ≤ u) (hu0 : 0 < u) (hle : u ≤ b),
        gammaPiece S hS hu0 hle ≤ ofRat (farConst K * (u⁻¹ - b⁻¹)) := by
      intro u b hb hu hu0 hle; subst hb; exact far_piece_le S hS hK hu hu0 hle
    exact fp (u := outerEnd k) (b := outerEnd (k + 1))
      (by simp only [outerEnd]; rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one])
      (one_le_outerEnd _) _ _

/-- The area out to step j: from 2^(−(j+1)) to j + 1. -/
def gammaStep (j : Nat) : Bracket Rat := gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)

/-- **Γ's areas out to both ends**: steps j with tail (32/σ² + 2^(K+1)(K+2)!)/(j + 1), from Γ's shells. -/
def gammaOutward : OutwardAreas := (gammaShells S hS hσ0 hσ hK).outward

end Assemble

/-! ## Γ(s) as a number -/

section Number

/-- A whole number at or above the fraction q (used with q the first upper end of s, so it sits above s). -/
def wholeAbove (q : Rat) : Nat := q.ceil.toNat

theorem le_wholeAbove (S : Bracket Rat) : S ≤ ofRat (wholeAbove (S.hi 0) : Rat) := fun n =>
  OrderedFieldFacts.le_trans (lo_le_hi_any S n 0) (le_ceil_toNat (S.hi 0))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem zero_le_of_above {S : Bracket α} {σ : α} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) : ofRat (0 : α) ≤ S :=
  le_trans (fun _ => by show (0:α) ≤ σ; exact OrderedFieldFacts.le_of_lt hσ0) hσ

end Generic

/-- **Γ(s) for every number s > 0**: the area under t^(s−1)·e^(−t) from 0 out to infinity, for any s at least
    some fraction σ > 0. -/
def gammaOfNumber (S : Bracket Rat) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) : Bracket Rat :=
  (gammaOutward S (zero_le_of_above hσ0 hσ) hσ0 hσ (le_wholeAbove S)).toInfinity

/-- Outward areas settle on Y when the step-j area is within q j of Y and q shrinks to 0. -/
theorem toInfinity_equal_of_close (A : OutwardAreas) (Y : Bracket Rat) (q : Nat → Rat)
    (hq : ∀ ε : Rat, 0 < ε → ∃ J, ∀ j, J ≤ j → q j ≤ ε)
    (h : ∀ j, A.area j ≤ add Y (ofRat (q j)) ∧ Y ≤ add (A.area j) (ofRat (q j))) : A.toInfinity ≈ Y := by
  constructor
  · intro n
    apply le_of_le_add_every
    intro δ hδ
    obtain ⟨j1, h1⟩ := A.tail_small (δ * (1/4)) (by constructive_linarith)
    obtain ⟨J, hJ⟩ := hq (δ * (1/4)) (by constructive_linarith)
    have w := (Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity A j1).2
    have s := (A.settle j1 (max j1 J) (Nat.le_max_left _ _)).1
    have hm := (h (max j1 J)).1
    have c := le_trans w (add_le_add (le_trans s (add_le_add hm (le_refl _))) (le_refl _)) n
    have qm := hJ (max j1 J) (Nat.le_max_right _ _)
    have t0 := A.tail_nonneg j1
    simp only [add, ofRat] at c
    constructive_linarith
  · intro n
    apply le_of_le_add_every
    intro δ hδ
    obtain ⟨j1, h1⟩ := A.tail_small (δ * (1/4)) (by constructive_linarith)
    obtain ⟨J, hJ⟩ := hq (δ * (1/4)) (by constructive_linarith)
    have w := (Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity A j1).1
    have s := (A.settle j1 (max j1 J) (Nat.le_max_left _ _)).2
    have hm := (h (max j1 J)).2
    have c := le_trans hm (add_le_add (le_trans s (add_le_add w (le_refl _))) (le_refl _)) n
    have qm := hJ (max j1 J) (Nat.le_max_right _ _)
    have t0 := A.tail_nonneg j1
    simp only [add, ofRat] at c
    constructive_linarith

/-- **Γ(s) does not depend on the fraction σ chosen below s**: the areas are the same, only the tail bounds change. -/
theorem gammaOfNumber_independent (S : Bracket Rat) {σ σ' : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) (hσ0' : 0 < σ')
    (hσ' : ofRat σ' ≤ S) : gammaOfNumber S hσ0 hσ ≈ gammaOfNumber S hσ0' hσ' := by
  let B := gammaOutward S (zero_le_of_above hσ0' hσ') hσ0' hσ' (le_wholeAbove S)
  have hC : 0 ≤ nearConst σ' + farConst (wholeAbove (S.hi 0)) := by
    have := nearConst_nonneg hσ0'; have := farConst_nonneg (wholeAbove (S.hi 0)); constructive_linarith
  exact toInfinity_equal_of_close _ B.toInfinity (fun j => (nearConst σ' + farConst (wholeAbove (S.hi 0))) * overNext j)
    (overNext_small _ hC) (fun j => Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity B j)

end Number

/-! ## Check: Γ(1) = 1 -/

section One

open Moves.Limits.GammaTForm Moves.Limits.NegativePowers in
/-- With s = 1 the height t^1 · e^(−t)/t is e^(−t). -/
theorem pow_one_height {t : Rat} (ht : 0 < t) : mul (powOfNumber t ht (ofRat (1 : Rat))) (fallingPart t) ≈ exp (-t) := by
  have e : t * t⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel t (OrderedFieldFacts.ne_of_gt ht)
  refine equal_trans (mul_congr (powOfNumber_one_equal ht) (equal_refl _)) ?_
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  refine equal_trans (mul_congr (mul_ofRat_equal t t⁻¹) (equal_refl _)) ?_
  rw [e]
  exact equal_trans (mul_comm _ _) (mul_one _)

theorem succ_le_two_pow : ∀ j : Nat, (j : Rat) + 1 ≤ 2 ^ (j + 1)
  | 0 => by decide +kernel
  | j + 1 => by
    have ih := succ_le_two_pow j
    have : (1 : Rat) ≤ 2 ^ (j + 1) := one_le_two_pow (j + 1)
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    constructive_linarith

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Areas over the same heights on equal ends are equal. -/
theorem area_equal_of_same_heights_on_equal_ends {a b a' b' : α} (ha : a = a') (hb : b = b') (B : BoxHeights a b)
    (B' : BoxHeights a' b') (hH : ∀ t ht ht', B.height t ht ≈ B'.height t ht') : B.area ≈ B'.area := by
  subst ha; subst hb; exact BoxHeights.area_equal_of_same_heights B B' (fun t ht => hH t ht ht)

end Generic

open Moves.Limits.GammaTForm Moves.Limits.NegativePowers Moves.Limits.FractionPowers in
/-- The earlier t-form's height at s = 1 is e^(−t) too. -/
theorem t_form_one_height {α β : Rat} (hα : 0 < α) (hαβ : α ≤ β) (t : Rat) (ht) :
    (tSide 0 0 hα hαβ).toBoxHeights.height t ht ≈ exp (-t) := by
  have hT : 0 < t := tPos hα 0 ht
  have m := fracPowNeg_mul_fracPow t hT 0 0
  have n1 : fracPowNeg t hT 0 0 ≈ ofRat (1 : Rat) := equal_trans (equal_symm (mul_one _)) m
  show mul (fracPow t (OrderedFieldFacts.le_of_lt hT) 0 0) (mul (fracPowNeg t hT 0 0) (exp (-t))) ≈ exp (-t)
  refine equal_trans (mul_congr (equal_refl (ofRat (1 : Rat))) (mul_congr n1 (equal_refl _))) ?_
  have o : mul (ofRat (1 : Rat)) (exp (-t)) ≈ exp (-t) := equal_trans (mul_comm _ _) (mul_one _)
  exact equal_trans (mul_congr (equal_refl _) o) o

end One

section OneCheck

open Moves.Limits.GammaTForm

/-- The step-j area at s = 1 is a thin strip near 0 plus the earlier t-form's step-j area. -/
theorem gamma_one_step_split (j : Nat) :
    gammaStep (ofRat (1 : Rat)) (zero_le_of_above (σ := 1) (by decide +kernel) (le_refl _)) j ≈
      add (gammaPiece (ofRat (1 : Rat)) (zero_le_of_above (σ := 1) (by decide +kernel) (le_refl _)) (innerEnd_pos j)
        (show innerEnd j ≤ Moves.Limits.GammaTFormToInfinity.innerEnd j by
          have := succ_le_two_pow j; have : (0 : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_nonneg
          simp only [innerEnd, Moves.Limits.GammaTFormToInfinity.innerEnd]
          exact inv_le_inv_of_le (by constructive_linarith) (by constructive_linarith)))
        ((Moves.Limits.GammaTFormToInfinity.tFormOutward 0 0).area j) := by
  have hS := zero_le_of_above (σ := 1) (by decide +kernel) (le_refl (ofRat (1 : Rat)))
  have α0 := Moves.Limits.GammaTFormToInfinity.innerEnd_pos (α := Rat) j
  have hbc : Moves.Limits.GammaTFormToInfinity.innerEnd (α := Rat) j ≤ outerEnd j :=
    OrderedFieldFacts.le_trans (Moves.Limits.GammaTFormToInfinity.innerEnd_le_one j) (one_le_outerEnd j)
  refine equal_trans (gammaPiece_join (ofRat (1 : Rat)) hS (innerEnd_pos j) _ hbc) (add_congr (equal_refl _) ?_)
  show (gammaShape (ofRat (1 : Rat)) hS α0 hbc).toBoxHeights.area ≈
    (tSide 0 0 α0 (Moves.Limits.GammaTFormToInfinity.innerEnd_le j)).toBoxHeights.area
  refine area_equal_of_same_heights_on_equal_ends
    (by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero]; constructive_ring)
    (by simp only [outerEnd]; rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero]; constructive_ring)
    _ _ (fun t ht ht' => ?_)
  exact equal_trans (pow_one_height (lt_le_trans α0 ht.1)) (equal_symm (t_form_one_height _ _ t ht'))

/-- **Check: Γ(1) = 1.** The new Γ at s = 1 settles on the earlier t-form's value 0! = 1 (page 9.2.5.4.29). -/
theorem gamma_of_number_at_one_equal_one :
    gammaOfNumber (ofRat (1 : Rat)) (σ := 1) (by decide +kernel) (le_refl _) ≈ ofRat (1 : Rat) := by
  have hS := zero_le_of_above (σ := 1) (by decide +kernel) (le_refl (ofRat (1 : Rat)))
  let B := Moves.Limits.GammaTFormToInfinity.tFormOutward 0 0
  let c := Moves.Limits.GammaTFormToInfinity.tFormBound 0 0
  have hc : 0 ≤ c := Moves.Limits.GammaTFormToInfinity.tFormBound_nonneg 0 0
  have hY : B.toInfinity ≈ ofRat (1 : Rat) := by
    have := Moves.Limits.GammaTFormToInfinity.t_form_at_whole_numbers_equal_factorial 0
    exact this
  refine equal_trans (toInfinity_equal_of_close _ B.toInfinity (fun j => (2 + 2 * c) * overNext j)
    (overNext_small _ (by constructive_linarith)) (fun j => ?_)) hY
  have sp := gamma_one_step_split j
  have w := Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity B j
  have eα : Moves.Limits.GammaTFormToInfinity.innerEnd j = overNext j := by
    simp only [Moves.Limits.GammaTFormToInfinity.innerEnd, overNext]; rw [OrderedFieldFacts.add_comm]
  have eB : B.tail j = 2 * c * overNext j := by
    show 2 * Moves.Limits.Gamma.overOnePlus c j = _
    simp only [Moves.Limits.Gamma.overOnePlus]
    rw [← eα]; simp only [Moves.Limits.GammaTFormToInfinity.innerEnd]; constructive_ring
  let P := gammaPiece (ofRat (1 : Rat)) hS (innerEnd_pos j)
        (show innerEnd j ≤ Moves.Limits.GammaTFormToInfinity.innerEnd j by
          have := succ_le_two_pow j; have : (0 : Rat) ≤ (j : Rat) := OrderedFieldFacts.natCast_nonneg
          simp only [innerEnd, Moves.Limits.GammaTFormToInfinity.innerEnd]
          exact inv_le_inv_of_le (by constructive_linarith) (by constructive_linarith))
  have P0 : ofRat (0 : Rat) ≤ P := rising_falling_area_nonneg _
  have P1 : P ≤ ofRat (2 * (Moves.Limits.GammaTFormToInfinity.innerEnd j - innerEnd j)) :=
    area_le_one_box _ fun t ht => by
      have t0 : 0 < t := lt_le_trans (innerEnd_pos j) ht.1
      have b := exp_neg_between_zero_and_two_over t (OrderedFieldFacts.le_of_lt t0)
      have i : (1 + t)⁻¹ ≤ (1:Rat)⁻¹ := inv_le_inv_of_le (by decide +kernel) (by constructive_linarith)
      have i2 : (1:Rat)⁻¹ = 1 := by decide +kernel
      exact le_of_equal_le (equal_symm (pow_one_height t0)) (equal_refl _)
        (le_trans b.2 (fun _ => show 2 * (1 + t)⁻¹ ≤ (2:Rat) by constructive_linarith))
  have ie := OrderedFieldFacts.le_of_lt (innerEnd_pos j)
  rw [eB] at w
  rw [eα] at P1
  constructor
  · refine le_trans sp.1 ?_
    intro n
    have a := P1 n; have b := w.1 n
    simp only [add, ofRat, B, P, c] at a b ⊢
    constructive_linarith
  · refine le_trans w.2 (le_trans (add_le_add (le_of_equal_le (equal_refl _) (equal_symm sp) ?_) (le_refl _)) ?_)
    · intro n
      have a := P0 n; have b := (B.area j).lo_le_hi n
      simp only [add, ofRat, B, P] at a b ⊢
      constructive_linarith
    · intro n
      have p := yield_product_keeps_sign_above_zero .weak hc (OrderedFieldFacts.le_of_lt (overNext_pos j))
      have g := (gammaStep (ofRat (1 : Rat)) hS j).lo_le_hi n
      have o := overNext_pos j
      show (gammaStep (ofRat (1 : Rat)) hS j).lo n + 2 * c * overNext j ≤ (gammaStep (ofRat (1 : Rat)) hS j).hi n + (2 + 2 * c) * overNext j
      constructive_linarith

end OneCheck

end Moves.Limits.GammaOfNumber
