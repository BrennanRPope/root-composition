/-
# The Stirling step: Robbins' bound on (n + ½)·log(1 + 1/n) (9.2.5.4.41)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_41__stirling-step/

  The bound moves are built from the most fundamental pieces they depend on. The Lee–Yang peak bound rests on
  Stirling's formula with an explicit remainder (Robbins, 1955); its one step is the bound proved here.

  The picture: log y is the sum of 2·z^(2k+1)/(2k + 1) with z = (y − 1)/(y + 1) (page 9.2.5.4.6). Keep the first two
  terms for a floor. For a ceiling, set every 1/(2k + 1) past the first to 1/3: what is left is a geometric series,
  which adds up in closed form. At y = (n + 1)/n, z = 1/(2n + 1), and the ceiling's extra piece is exactly
  1/(12n) − 1/(12(n + 1)), which is what makes Stirling's remainder telescope.

  Core Lean only; no real-number type.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_6__Log
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma

namespace Moves.Limits.StirlingStep

-- To move to OrderedFieldFacts

section ToMove
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
attribute [local instance] Semiring.natCast

/-- A whole-number numeral cast is the same numeral: ((2 : ℕ) : α) = 2. Stated so `simp only` fires on numerals only
    (`no_index`), never on a cast of a variable; with `natCast_add` and `natCast_mul` it pushes casts inward the way
    `push_cast` does on `Rat` (core's `push_cast` lemmas need `NatCast` instances the generic bundle doesn't carry). -/
theorem natCast_ofNat (n : Nat) : (((no_index (OfNat.ofNat n)) : Nat) : α) = OfNat.ofNat n :=
  (Semiring.ofNat_eq_natCast n).symm

/-- A whole number at least 1 is at least 1 in any ordered field. -/
theorem one_le_natCast {n : Nat} (h : 1 ≤ n) : (1 : α) ≤ (n : α) := by
  have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) h
  rwa [Semiring.natCast_one] at this

-- `inv_le_inv_of_pos_le`: same statement as `OrderedFieldFacts.inv_le_inv_of_le` (page 9.2.5.4.17), kept there
-- (one proof per fact, Dec 18, 2026).

end ToMove

open Moves.Limits Moves.Limits.Bracket Moves.Limits.LogAll Moves.Limits.SeriesProduct CircleOp.E Moves

/-! ## The move: a partial sum under a geometric series -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **yield partial sum at most geometric series by termwise bound** (candidate move, query level).

    Interface: takes terms t, a scale c and a ratio r with 0 ≤ r < 1, and t k ≤ c·rᵏ for every k; returns, for
    every m, (t 0 + ⋯ + t (m − 1)) + c·rᵐ/(1 − r) ≤ c/(1 − r).

    Layman's: if each term is at most the matching term of a geometric series, the sum of the first m terms, plus
    what the geometric series still has to add after them, is at most the whole geometric series.

    Formal: for t : ℕ → ℚ and c, r : ℚ with 0 ≤ r < 1 and t k ≤ c·rᵏ for all k,
    ∑_{k<m} t k + c·rᵐ·(1 − r)⁻¹ ≤ c·(1 − r)⁻¹ for all m.

    Familiar terms: the comparison test with a geometric series; a geometric majorant.
    Standard terms: comparison test (analysis); geometric series bound (Mathlib `geom_sum_Ico_le_of_lt_one` with
    `Finset.sum_le_sum`); a geometric error bound on a truncated series (numerical analysis, engineering). -/
theorem yield_partial_sum_at_most_geometric_series_by_termwise_bound (t : Nat → α) (c r : α) (hr1 : r < 1)
    (ht : ∀ k, t k ≤ c * r ^ k) : ∀ m, rsum t m + c * r ^ m * (1 - r)⁻¹ ≤ c * (1 - r)⁻¹
  | 0 => by
    show 0 + c * r ^ 0 * (1 - r)⁻¹ ≤ c * (1 - r)⁻¹
    rw [OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_of_eq (by constructive_ring)
  | m + 1 => by
    have ih := yield_partial_sum_at_most_geometric_series_by_termwise_bound t c r hr1 ht m
    have hw : (1 - r) * (1 - r)⁻¹ = 1 :=
      OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have e : c * r ^ m + c * r ^ (m + 1) * (1 - r)⁻¹ = c * r ^ m * (1 - r)⁻¹ := by
      rw [OrderedFieldFacts.pow_succ]
      exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-(c * r ^ m)) hw (by constructive_ring)
    have := ht m
    simp only [rsum]
    constructive_linarith

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## log y between two terms and a geometric cap -/

theorem atSum_eq_rsum (z : α) : ∀ m, atSum z m = rsum (atTerm z) m
  | 0 => rfl
  | m + 1 => by simp only [atSum, rsum, atSum_eq_rsum z m]

theorem atTerm_nonneg {z : α} (hz : 0 ≤ z) (k : Nat) : 0 ≤ atTerm z k := by
  unfold atTerm
  exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg z))) (odd_inv_le_one k).1

theorem atSum_two (z : α) : atSum z 2 = 2 * z + 2 * z * (z * z) * 3⁻¹ := by
  show 0 + atTerm z 0 + atTerm z 1 = _
  unfold atTerm
  rw [Lean.Grind.Semiring.natCast_zero, Lean.Grind.Semiring.natCast_one, OrderedFieldFacts.pow_zero,
    OrderedFieldFacts.pow_one, show (2 * (0 : α) + 1) = 1 by constructive_ring,
    show (2 * (1 : α) + 1) = 3 by constructive_ring]
  constructive_linarith

theorem atSum_mono {z : α} (hz : 0 ≤ z) : ∀ m, atSum z 2 ≤ atSum z (m + 2)
  | 0 => OrderedFieldFacts.le_refl
  | m + 1 => by
    have := atSum_mono hz m
    have := atTerm_nonneg hz (m + 2)
    show atSum z 2 ≤ atSum z (m + 2) + atTerm z (m + 2)
    constructive_linarith

/-- Every term past the first is at most (2z/3)·(z²)ᵏ. -/
theorem atTerm_succ_le {z : α} (hz : 0 ≤ z) (k : Nat) :
    atTerm z (k + 1) ≤ 2 * z * (z * z) * 3⁻¹ * (z * z) ^ k := by
  unfold atTerm
  have hp : 0 ≤ 2 * z * (z * z) ^ (k + 1) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg z))
  have hk : (2 * ((k + 1 : Nat) : α) + 1)⁻¹ ≤ 3⁻¹ := by
    have h3 : (3 : α) ≤ 2 * ((k + 1 : Nat) : α) + 1 := by
      have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
      rw [Lean.Grind.Semiring.natCast_succ]; constructive_linarith
    have hp3 : (0 : α) < 2 * ((k + 1 : Nat) : α) + 1 := by constructive_linarith
    have hu := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp3)
    have hm : (2 * ((k + 1 : Nat) : α) + 1) * (2 * ((k + 1 : Nat) : α) + 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hp3)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h3 hu
    constructive_linarith
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk hp
  rw [OrderedFieldFacts.pow_succ] at this ⊢
  constructive_linarith

/-- The sum of the first m terms is at most 2z + (2z³/3)/(1 − z²). -/
theorem atSum_le_cap {z : α} (hz : 0 ≤ z) (hz1 : z * z < 1) (m : Nat) :
    atSum z m ≤ 2 * z + 2 * z * (z * z) * 3⁻¹ * (1 - z * z)⁻¹ := by
  have hw : 0 ≤ (1 - z * z)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr (by constructive_linarith))
  have hc : 0 ≤ 2 * z * (z * z) * 3⁻¹ := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (Moves.Missing.sq_nonneg z)) (by constructive_linarith)
  cases m with
  | zero => show (0 : α) ≤ _; exact OrderedFieldFacts.add_nonneg (by constructive_linarith) (OrderedFieldFacts.mul_nonneg hc hw)
  | succ m =>
    have g := yield_partial_sum_at_most_geometric_series_by_termwise_bound (fun k => atTerm z (k + 1))
      (2 * z * (z * z) * 3⁻¹) (z * z) hz1 (atTerm_succ_le hz) m
    have hrest : 0 ≤ 2 * z * (z * z) * 3⁻¹ * (z * z) ^ m * (1 - z * z)⁻¹ :=
      OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hc (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg z))) hw
    have shift : ∀ m, atSum z (m + 1) = atTerm z 0 + rsum (fun k => atTerm z (k + 1)) m := fun m => by
      rw [atSum_eq_rsum, rsum_shift]
    have h0 : atTerm z 0 = 2 * z := by
      unfold atTerm
      rw [OrderedFieldFacts.pow_zero, Lean.Grind.Semiring.natCast_zero, show (2 * (0 : α) + 1) = 1 by constructive_ring]
      constructive_linarith
    rw [shift m, h0]; constructive_linarith

/-- The geometric tail is at least its first two terms: 2z(z²)ᵐ·(1 + z²). -/
theorem tail_ge_two_terms {z : α} (hz : 0 ≤ z) (hz1 : z * z < 1) (m : Nat) :
    2 * z * (z * z) ^ m * (1 + z * z) ≤ tail z m := by
  unfold tail
  have hs : size z = z := by unfold size; split <;> constructive_linarith
  rw [hs]
  have hp : 0 ≤ 2 * z * (z * z) ^ m := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg z))
  have hw : (1 - z * z) * (1 - z * z)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have hle : 1 + z * z ≤ (1 - z * z)⁻¹ := by
    have hpos : 0 < (1 - z * z)⁻¹ := OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)
    have h4 : 0 ≤ (z * z) * (z * z) := Moves.Missing.sq_nonneg _
    have : (1 + z * z) * (1 - z * z) ≤ 1 := by constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right this (OrderedFieldFacts.le_of_lt hpos)
    have e : (1 + z * z) * (1 - z * z) * (1 - z * z)⁻¹ = 1 + z * z :=
      Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (1 + z * z) hw (by constructive_ring)
    constructive_linarith
  exact OrderedFieldFacts.mul_le_mul_of_nonneg_left hle hp

/-- **log y between its first two terms and a geometric cap**: for y ≥ 1 with z = (y − 1)/(y + 1),
    2z + 2z³/3 ≤ log y ≤ 2z + (2z³/3)/(1 − z²). One argument for every y ≥ 1. -/
theorem log_between_two_terms_and_geometric_cap (y : α) (hy : 1 ≤ y) :
    ofRat (2 * zOf y + 2 * zOf y * (zOf y * zOf y) * 3⁻¹) ≤ log y (by constructive_linarith) ∧
    log y (by constructive_linarith) ≤ ofRat (2 * zOf y + 2 * zOf y * (zOf y * zOf y) * 3⁻¹ * (1 - zOf y * zOf y)⁻¹) := by
  have hz : 0 ≤ zOf y := by
    unfold zOf; exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)))
  have hz1 : zOf y * zOf y < 1 := by have := one_sub_sq_zOf (y := y) (by constructive_linarith); constructive_linarith
  constructor
  · refine yield_bound_of_limit_by_every_bracket_end .above _ _ (fun m => ?_)
    show _ ≤ (log y _).hi m
    rw [log_hi]
    have t := tail_ge_two_terms hz hz1 m
    have a := atSum_mono hz m
    have e2 := atSum_two (zOf y)
    have step : atSum (zOf y) (m + 2) = atSum (zOf y) m + atTerm (zOf y) m + atTerm (zOf y) (m + 1) := rfl
    have t1 : atTerm (zOf y) m ≤ 2 * zOf y * (zOf y * zOf y) ^ m := by
      unfold atTerm
      have hp : 0 ≤ 2 * zOf y * (zOf y * zOf y) ^ m := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg _))
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (odd_inv_le_one m).2 hp
      constructive_linarith
    have t2 : atTerm (zOf y) (m + 1) ≤ 2 * zOf y * (zOf y * zOf y) ^ m * (zOf y * zOf y) := by
      unfold atTerm
      have hp : 0 ≤ 2 * zOf y * (zOf y * zOf y) ^ (m + 1) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.pow_nonneg (Moves.Missing.sq_nonneg _))
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (odd_inv_le_one (m + 1)).2 hp
      rw [OrderedFieldFacts.pow_succ] at this ⊢; constructive_linarith
    constructive_linarith
  · refine yield_bound_of_limit_by_every_bracket_end .below _ _ (fun m => ?_)
    show (log y _).lo m ≤ _
    rw [log_lo]
    have := tail_nonneg (z := zOf y) (by constructive_linarith) m
    have := atSum_le_cap hz hz1 m
    constructive_linarith

/-! ## The Stirling step -/

theorem zOf_step (n : Nat) (hn : 1 ≤ n) : zOf (((n : α) + 1) * (n : α)⁻¹) = (2 * (n : α) + 1)⁻¹ := by
  have hn' : (1 : α) ≤ n := one_le_natCast hn
  unfold zOf
  have h1 : (n : α) * (n : α)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have e1 : ((n : α) + 1) * (n : α)⁻¹ - 1 = (n : α)⁻¹ := by constructive_linarith
  have e2 : ((n : α) + 1) * (n : α)⁻¹ + 1 = (2 * (n : α) + 1) * (n : α)⁻¹ := by constructive_linarith
  rw [e1, e2, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv]
  exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (2 * (n : α) + 1)⁻¹ h1 (by constructive_ring)

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem step_pos (n : Nat) (hn : 1 ≤ n) : 0 < ((n : α) + 1) * (n : α)⁻¹ := by
  have h : (1 : α) ≤ n := one_le_natCast hn
  exact OrderedFieldFacts.mul_pos (by constructive_linarith) (yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith))

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **The Stirling step (Robbins, 1955)**: for every whole number n ≥ 1, with z = 1/(2n + 1),
    2z·(1 + z²/3) ≤ log(1 + 1/n) ≤ 2z·(1 + z²/(3(1 − z²))), and z²/(3(1 − z²)) = 1/(12n) − 1/(12(n + 1)).

    So (n + ½)·log(1 + 1/n) − 1 sits between 1/(3(2n + 1)²) and 1/(12n) − 1/(12(n + 1)): the step that makes
    log n! − (n + ½)·log n + n fall, and fall by less than 1/(12n) in all. -/
theorem stirling_step (n : Nat) (hn : 1 ≤ n) :
    ofRat (2 * (2 * (n : α) + 1)⁻¹ * (1 + (2 * (n : α) + 1)⁻¹ * (2 * (n : α) + 1)⁻¹ * 3⁻¹))
        ≤ log (((n : α) + 1) * (n : α)⁻¹) (step_pos n hn) ∧
    log (((n : α) + 1) * (n : α)⁻¹) (step_pos n hn)
        ≤ ofRat (2 * (2 * (n : α) + 1)⁻¹ * (1 + ((12 * (n : α))⁻¹ - (12 * ((n : α) + 1))⁻¹))) := by
  have hn' : (1 : α) ≤ n := one_le_natCast hn
  have hy : (1 : α) ≤ ((n : α) + 1) * (n : α)⁻¹ := by
    have h1 : (n : α) * (n : α)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have : 0 ≤ (n : α)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr (by constructive_linarith))
    constructive_linarith
  have B := log_between_two_terms_and_geometric_cap _ hy
  rw [zOf_step n hn] at B
  have hwd : (2 * (n : α) + 1) * (2 * (n : α) + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have hw0 : 0 < (2 * (n : α) + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith)
  generalize (2 * (n : α) + 1)⁻¹ = w at B hwd hw0 ⊢
  constructor
  · have e : 2 * w * (1 + w * w * 3⁻¹) = 2 * w + 2 * w * (w * w) * 3⁻¹ := by constructive_ring
    rw [e]; exact B.1
  · have B2 := B.2
    -- 1 − w² = 4n(n + 1)·w², so (w²/3)/(1 − w²) = 1/(12n(n + 1)) = 1/(12n) − 1/(12(n + 1))
    have hone : 1 - w * w = 4 * (n : α) * ((n : α) + 1) * (w * w) := by
      have : ((2 * (n : α) + 1) * w) * ((2 * (n : α) + 1) * w) = 1 := by rw [hwd, OrderedFieldFacts.mul_one]
      constructive_linarith
    have hpos : 0 < 1 - w * w := by
      rw [hone]; exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)) (OrderedFieldFacts.mul_pos hw0 hw0)
    have hq : (1 - w * w) * (1 - w * w)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have h12n : (12 * (n : α)) * (12 * (n : α))⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have h12m : (12 * ((n : α) + 1)) * (12 * ((n : α) + 1))⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    generalize (1 - w * w)⁻¹ = q at hq B2 ⊢
    generalize (12 * (n : α))⁻¹ = a at h12n ⊢
    generalize (12 * ((n : α) + 1))⁻¹ = b at h12m ⊢
    have hK : (w * w * 3⁻¹ * q) * (12 * (n : α) * ((n : α) + 1)) = 1 := by
      have e : (w * w * 3⁻¹ * q) * (12 * (n : α) * ((n : α) + 1)) = q * (4 * (n : α) * ((n : α) + 1) * (w * w)) :=
        Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (4 * q * (n : α) * ((n : α) + 1) * (w * w))
          (OrderedFieldFacts.mul_inv_cancel (3 : α) (OrderedFieldFacts.ofNat_ne_zero 2)) (by constructive_ring)
      rw [e, ← hone, OrderedFieldFacts.mul_comm]; exact hq
    have hL : (a - b) * (12 * (n : α) * ((n : α) + 1)) = 1 := by
      have e : (a - b) * (12 * (n : α) * ((n : α) + 1))
          = ((n : α) + 1) * ((12 * (n : α)) * a) - (n : α) * ((12 * ((n : α) + 1)) * b) := by constructive_ring
      rw [e, h12n, h12m]; constructive_ring
    have hX : w * w * 3⁻¹ * q = a - b := by
      have e1 : w * w * 3⁻¹ * q = (w * w * 3⁻¹ * q) * ((a - b) * (12 * (n : α) * ((n : α) + 1))) := by
        rw [hL]; constructive_ring
      have e2 : (w * w * 3⁻¹ * q) * ((a - b) * (12 * (n : α) * ((n : α) + 1)))
          = (a - b) * ((w * w * 3⁻¹ * q) * (12 * (n : α) * ((n : α) + 1))) := by constructive_ring
      rw [e1, e2, hK]; constructive_ring
    have e : 2 * w + 2 * w * (w * w) * 3⁻¹ * q = 2 * w * (1 + (a - b)) := by
      have : 2 * w * (w * w) * 3⁻¹ * q = 2 * w * (w * w * 3⁻¹ * q) := by constructive_ring
      rw [this, hX]; constructive_ring
    rw [e] at B2; exact B2

end GenericNumber2
end Moves.Limits.StirlingStep
