/-
# The Stirling step: Robbins' bound on (n + ½)·log(1 + 1/n) (9.2.5.4.41)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_41__stirling-step/

  Brennan (Dec 15, 2026, call): "work on the bound moves as much as we can, if there's anything they depend on, then
  let's work on [that]. I want to work our way fundamental to more complex stuff." The Lee–Yang peak bound rests on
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

open Moves.Limits Moves.Limits.Bracket Moves.Limits.LogAll Moves.Limits.SeriesProduct CircleOp.E Moves

/-! ## The move: a partial sum under a geometric series -/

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
theorem yield_partial_sum_at_most_geometric_series_by_termwise_bound (t : Nat → Rat) (c r : Rat) (hr1 : r < 1)
    (ht : ∀ k, t k ≤ c * r ^ k) : ∀ m, rsum t m + c * r ^ m * (1 - r)⁻¹ ≤ c * (1 - r)⁻¹
  | 0 => by simp only [rsum, Rat.pow_zero]; grind
  | m + 1 => by
    have ih := yield_partial_sum_at_most_geometric_series_by_termwise_bound t c r hr1 ht m
    have hw : (1 - r) * (1 - r)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have e : c * r ^ m + c * r ^ (m + 1) * (1 - r)⁻¹ = c * r ^ m * (1 - r)⁻¹ := by
      rw [Rat.pow_succ]
      have : c * r ^ m * (1 - r)⁻¹ = c * r ^ m * ((1 - r) * (1 - r)⁻¹) + c * r ^ m * r * (1 - r)⁻¹ := by grind
      rw [hw] at this; grind
    have := ht m
    simp only [rsum]
    grind

/-! ## log y between two terms and a geometric cap -/

theorem atSum_eq_rsum (z : Rat) : ∀ m, atSum z m = rsum (atTerm z) m
  | 0 => rfl
  | m + 1 => by simp only [atSum, rsum, atSum_eq_rsum z m]

theorem atTerm_nonneg {z : Rat} (hz : 0 ≤ z) (k : Nat) : 0 ≤ atTerm z k := by
  unfold atTerm
  exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) k)) (odd_inv_le_one k).1

theorem atSum_two (z : Rat) : atSum z 2 = 2 * z + 2 * z * (z * z) * 3⁻¹ := by
  simp only [atSum, atTerm, Rat.pow_zero, Rat.pow_one]
  have h0 : (2 * ((0 : Nat) : Rat) + 1) = 1 := by grind
  have h1 : (2 * ((1 : Nat) : Rat) + 1) = 3 := by grind
  rw [h0, h1]; grind

theorem atSum_mono {z : Rat} (hz : 0 ≤ z) : ∀ m, atSum z 2 ≤ atSum z (m + 2)
  | 0 => Rat.le_refl
  | m + 1 => by
    have := atSum_mono hz m
    have := atTerm_nonneg hz (m + 2)
    show atSum z 2 ≤ atSum z (m + 2) + atTerm z (m + 2)
    grind

/-- Every term past the first is at most (2z/3)·(z²)ᵏ. -/
theorem atTerm_succ_le {z : Rat} (hz : 0 ≤ z) (k : Nat) :
    atTerm z (k + 1) ≤ 2 * z * (z * z) * 3⁻¹ * (z * z) ^ k := by
  unfold atTerm
  have hp : 0 ≤ 2 * z * (z * z) ^ (k + 1) := Rat.mul_nonneg (by grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) _)
  have hk : (2 * ((k + 1 : Nat) : Rat) + 1)⁻¹ ≤ 3⁻¹ := by
    have h3 : (3 : Rat) ≤ 2 * ((k + 1 : Nat) : Rat) + 1 := by
      have := Rat.natCast_nonneg (a := k); push_cast; grind
    have hp3 : (0 : Rat) < 2 * ((k + 1 : Nat) : Rat) + 1 := by grind
    have hu := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp3)
    have hm : (2 * ((k + 1 : Nat) : Rat) + 1) * (2 * ((k + 1 : Nat) : Rat) + 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (by grind)
    have := yield_product_monotone_in_one_input .weak .first h3 hu
    grind
  have := Rat.mul_le_mul_of_nonneg_left hk hp
  rw [Rat.pow_succ] at this ⊢
  grind

/-- The sum of the first m terms is at most 2z + (2z³/3)/(1 − z²). -/
theorem atSum_le_cap {z : Rat} (hz : 0 ≤ z) (hz1 : z * z < 1) (m : Nat) :
    atSum z m ≤ 2 * z + 2 * z * (z * z) * 3⁻¹ * (1 - z * z)⁻¹ := by
  have hw : 0 ≤ (1 - z * z)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
  have hc : 0 ≤ 2 * z * (z * z) * 3⁻¹ := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Moves.Missing.sq_nonneg z)) (by grind)
  cases m with
  | zero => show (0 : Rat) ≤ _; exact Rat.add_nonneg (by grind) (Rat.mul_nonneg hc hw)
  | succ m =>
    have g := yield_partial_sum_at_most_geometric_series_by_termwise_bound (fun k => atTerm z (k + 1))
      (2 * z * (z * z) * 3⁻¹) (z * z) hz1 (atTerm_succ_le hz) m
    have hrest : 0 ≤ 2 * z * (z * z) * 3⁻¹ * (z * z) ^ m * (1 - z * z)⁻¹ :=
      Rat.mul_nonneg (Rat.mul_nonneg hc (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) m)) hw
    have shift : ∀ m, atSum z (m + 1) = atTerm z 0 + rsum (fun k => atTerm z (k + 1)) m := by
      intro m; induction m with
      | zero => simp [atSum, rsum]; grind
      | succ m ih => rw [show atSum z (m + 1 + 1) = atSum z (m + 1) + atTerm z (m + 1) from rfl, ih]; simp [rsum]; grind
    have h0 : atTerm z 0 = 2 * z := by
      unfold atTerm; rw [Rat.pow_zero, show (2 * ((0 : Nat) : Rat) + 1) = 1 by grind]; grind
    rw [shift m, h0]; grind

/-- The geometric tail is at least its first two terms: 2z(z²)ᵐ·(1 + z²). -/
theorem tail_ge_two_terms {z : Rat} (hz : 0 ≤ z) (hz1 : z * z < 1) (m : Nat) :
    2 * z * (z * z) ^ m * (1 + z * z) ≤ tail z m := by
  unfold tail
  have hs : size z = z := by unfold size; split <;> grind
  rw [hs]
  have hp : 0 ≤ 2 * z * (z * z) ^ m := Rat.mul_nonneg (by grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) m)
  have hw : (1 - z * z) * (1 - z * z)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hle : 1 + z * z ≤ (1 - z * z)⁻¹ := by
    have hpos : 0 < (1 - z * z)⁻¹ := Rat.inv_pos.mpr (by grind)
    have h4 : 0 ≤ (z * z) * (z * z) := Moves.Missing.sq_nonneg _
    have : (1 + z * z) * (1 - z * z) ≤ 1 := by grind
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpos)
    grind
  exact Rat.mul_le_mul_of_nonneg_left hle hp

/-- **log y between its first two terms and a geometric cap**: for y ≥ 1 with z = (y − 1)/(y + 1),
    2z + 2z³/3 ≤ log y ≤ 2z + (2z³/3)/(1 − z²). One argument for every y ≥ 1. -/
theorem log_between_two_terms_and_geometric_cap (y : Rat) (hy : 1 ≤ y) :
    ofRat (2 * zOf y + 2 * zOf y * (zOf y * zOf y) * 3⁻¹) ≤ log y (by grind) ∧
    log y (by grind) ≤ ofRat (2 * zOf y + 2 * zOf y * (zOf y * zOf y) * 3⁻¹ * (1 - zOf y * zOf y)⁻¹) := by
  have hz : 0 ≤ zOf y := by
    unfold zOf; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have hz1 : zOf y * zOf y < 1 := by have := one_sub_sq_zOf (y := y) (by grind); grind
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
      have hp : 0 ≤ 2 * zOf y * (zOf y * zOf y) ^ m := Rat.mul_nonneg (by grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg _) m)
      have := Rat.mul_le_mul_of_nonneg_left (odd_inv_le_one m).2 hp
      grind
    have t2 : atTerm (zOf y) (m + 1) ≤ 2 * zOf y * (zOf y * zOf y) ^ m * (zOf y * zOf y) := by
      unfold atTerm
      have hp : 0 ≤ 2 * zOf y * (zOf y * zOf y) ^ (m + 1) := Rat.mul_nonneg (by grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg _) _)
      have := Rat.mul_le_mul_of_nonneg_left (odd_inv_le_one (m + 1)).2 hp
      rw [Rat.pow_succ] at this; grind
    grind
  · refine yield_bound_of_limit_by_every_bracket_end .below _ _ (fun m => ?_)
    show (log y _).lo m ≤ _
    rw [log_lo]
    have := tail_nonneg (z := zOf y) (by grind) m
    have := atSum_le_cap hz hz1 m
    grind

/-! ## The Stirling step -/

theorem zOf_step (n : Nat) (hn : 1 ≤ n) : zOf (((n : Rat) + 1) * (n : Rat)⁻¹) = (2 * (n : Rat) + 1)⁻¹ := by
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  unfold zOf
  have h1 : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have e1 : ((n : Rat) + 1) * (n : Rat)⁻¹ - 1 = (n : Rat)⁻¹ := by grind
  have e2 : ((n : Rat) + 1) * (n : Rat)⁻¹ + 1 = (2 * (n : Rat) + 1) * (n : Rat)⁻¹ := by grind
  rw [e1, e2, Rat.inv_mul_rev, Rat.inv_inv]
  have h2 : (2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  grind

theorem step_pos (n : Nat) (hn : 1 ≤ n) : 0 < ((n : Rat) + 1) * (n : Rat)⁻¹ := by
  have h : (1 : Rat) ≤ n := by exact_mod_cast hn
  exact Rat.mul_pos (by grind) (yield_inverse_keeps_sign_above_zero .strict (by grind))

/-- **The Stirling step (Robbins, 1955)**: for every whole number n ≥ 1, with z = 1/(2n + 1),
    2z·(1 + z²/3) ≤ log(1 + 1/n) ≤ 2z·(1 + z²/(3(1 − z²))), and z²/(3(1 − z²)) = 1/(12n) − 1/(12(n + 1)).

    So (n + ½)·log(1 + 1/n) − 1 sits between 1/(3(2n + 1)²) and 1/(12n) − 1/(12(n + 1)): the step that makes
    log n! − (n + ½)·log n + n fall, and fall by less than 1/(12n) in all. -/
theorem stirling_step (n : Nat) (hn : 1 ≤ n) :
    ofRat (2 * (2 * (n : Rat) + 1)⁻¹ * (1 + (2 * (n : Rat) + 1)⁻¹ * (2 * (n : Rat) + 1)⁻¹ * 3⁻¹))
        ≤ log (((n : Rat) + 1) * (n : Rat)⁻¹) (step_pos n hn) ∧
    log (((n : Rat) + 1) * (n : Rat)⁻¹) (step_pos n hn)
        ≤ ofRat (2 * (2 * (n : Rat) + 1)⁻¹ * (1 + ((12 * (n : Rat))⁻¹ - (12 * ((n : Rat) + 1))⁻¹))) := by
  have hn' : (1 : Rat) ≤ n := by exact_mod_cast hn
  have hy : (1 : Rat) ≤ ((n : Rat) + 1) * (n : Rat)⁻¹ := by
    have h1 : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have : 0 ≤ (n : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
    grind
  have B := log_between_two_terms_and_geometric_cap _ hy
  rw [zOf_step n hn] at B
  have hwd : (2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hw0 : 0 < (2 * (n : Rat) + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by grind)
  generalize (2 * (n : Rat) + 1)⁻¹ = w at B hwd hw0 ⊢
  constructor
  · have e : 2 * w * (1 + w * w * 3⁻¹) = 2 * w + 2 * w * (w * w) * 3⁻¹ := by grind
    rw [e]; exact B.1
  · have B2 := B.2
    -- 1 − w² = 4n(n + 1)·w², so (w²/3)/(1 − w²) = 1/(12n(n + 1)) = 1/(12n) − 1/(12(n + 1))
    have hone : 1 - w * w = 4 * (n : Rat) * ((n : Rat) + 1) * (w * w) := by
      have : ((2 * (n : Rat) + 1) * w) * ((2 * (n : Rat) + 1) * w) = 1 := by rw [hwd, Rat.mul_one]
      grind
    have hpos : 0 < 1 - w * w := by
      rw [hone]; exact Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (Rat.mul_pos hw0 hw0)
    have hq : (1 - w * w) * (1 - w * w)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have h12n : (12 * (n : Rat)) * (12 * (n : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have h12m : (12 * ((n : Rat) + 1)) * (12 * ((n : Rat) + 1))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    generalize (1 - w * w)⁻¹ = q at hq B2 ⊢
    generalize (12 * (n : Rat))⁻¹ = a at h12n ⊢
    generalize (12 * ((n : Rat) + 1))⁻¹ = b at h12m ⊢
    have hK : (w * w * 3⁻¹ * q) * (12 * (n : Rat) * ((n : Rat) + 1)) = 1 := by
      have e : (w * w * 3⁻¹ * q) * (12 * (n : Rat) * ((n : Rat) + 1)) = q * (4 * (n : Rat) * ((n : Rat) + 1) * (w * w)) := by
        grind
      rw [e, ← hone, Rat.mul_comm]; exact hq
    have hL : (a - b) * (12 * (n : Rat) * ((n : Rat) + 1)) = 1 := by
      have e : (a - b) * (12 * (n : Rat) * ((n : Rat) + 1))
          = ((n : Rat) + 1) * ((12 * (n : Rat)) * a) - (n : Rat) * ((12 * ((n : Rat) + 1)) * b) := by grind
      rw [e, h12n, h12m]; grind
    have hX : w * w * 3⁻¹ * q = a - b := by
      have e1 : w * w * 3⁻¹ * q = (w * w * 3⁻¹ * q) * ((a - b) * (12 * (n : Rat) * ((n : Rat) + 1))) := by
        rw [hL]; grind
      have e2 : (w * w * 3⁻¹ * q) * ((a - b) * (12 * (n : Rat) * ((n : Rat) + 1)))
          = (a - b) * ((w * w * 3⁻¹ * q) * (12 * (n : Rat) * ((n : Rat) + 1))) := by grind
      rw [e1, e2, hK]; grind
    have e : 2 * w + 2 * w * (w * w) * 3⁻¹ * q = 2 * w * (1 + (a - b)) := by
      have : 2 * w * (w * w) * 3⁻¹ * q = 2 * w * (w * w * 3⁻¹ * q) := by grind
      rw [this, hX]; grind
    rw [e] at B2; exact B2

end Moves.Limits.StirlingStep
