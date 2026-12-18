/-
# Gregory's sum is the angle of 1 + ix (9.2.5.4.11)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_11__gregory-angle/

  Brennan (Dec 13, 2026, after "Let's prove that pi is the turning point of cos"): "Build it in that order".
  Step 3 of 4 toward cos (π/2) = 0. π is built from Gregory's sums (page 9.2.5.4.7), and cos and sin now take
  numbers (page 9.2.5.4.10). This step ties the two: twice Gregory's sum at x is the angle of (1 + ix)².

  * Twice Gregory's sum as a number, `gregoryDoubleAngle x` (0 ≤ x ≤ 1): even sums below, odd sums above.
  * One short step from a to b (h = b − a): Gregory's sum moves by h/(1 + a²), up to h² + h·a²ⁿ
    (`greg_step_close`), and so does the angle of (1 + ix)², up to 2h² (`turn_close`). cos and sin of a small
    angle w are 1 and w, up to 3w² (`series_past_two`). Angle addition (page 9.2.5.4.9) joins them: measured
    against (1 + ix)²/(1 + x²), the angle 2·(Gregory's sum) moves by at most 4·2ᴺ/N! + 16·(64h² + 2h·a²ⁿ) per step
    (`trig_step`).
  * L equal steps from 0 to x add up to 4L·2ᴺ/N! + 1024·x·(x/L) + 32·x·x²ⁿ (`telescope`, `walk`), which every
    long enough choice of L, n and N makes as small as asked (`walk_end`). So, for 0 ≤ x ≤ 1/5:
    cos (2·G(x)) = (1 − x²)/(1 + x²) and sin (2·G(x)) = 2x/(1 + x²)
    (`cos_gregoryDoubleAngle`, `sin_gregoryDoubleAngle`), with G(x) Gregory's sum, arctan x.

  Known math: arctan x = x − x³/3 + x⁵/5 − … (Gregory 1671, Madhava earlier) and tan (2θ) = 2 tan θ/(1 − tan² θ).
  The usual proof differentiates; this one walks in small steps and never takes a derivative. Mathlib:
  `Real.arctan`, `Real.hasSum_arctan`, `Real.cos_arctan`. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_10__CosOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_16__NumberCurves

namespace Moves.Limits.GregoryAngle

open PiCircle

/-! ## Gregory's sum moves like h/(1 + a²) over a short step -/

theorem pow_le_pow_of_le {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_le_pow_of_le ha hab n
    have h0 : 0 ≤ a ^ n := yield_product_keeps_sign_above_zero_power .weak ha
    rw [view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]
    have s1 := yield_product_monotone_in_one_input .weak .second hab h0
    have s2 := yield_product_monotone_in_one_input .weak .first ih (show 0 ≤ b by grind)
    grind

/-- The step of a power: (n + 1)·aⁿ·h ≤ bⁿ⁺¹ − aⁿ⁺¹ ≤ (n + 1)·bⁿ·h, h = b − a. -/
theorem pow_step_between {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat,
    ((n : Rat) + 1) * a ^ n * (b - a) ≤ b ^ (n + 1) - a ^ (n + 1) ∧
      b ^ (n + 1) - a ^ (n + 1) ≤ ((n : Rat) + 1) * b ^ n * (b - a)
  | 0 => by simp [view_as_power_with_one_factor_split_off] <;> constructor <;> grind
  | n + 1 => by
    obtain ⟨lo, hi⟩ := pow_step_between ha hab n
    have hb : 0 ≤ b := by grind
    have hh : 0 ≤ b - a := by grind
    have han : 0 ≤ a ^ n := yield_product_keeps_sign_above_zero_power .weak ha
    have hle := pow_le_pow_of_le ha hab (n + 1)
    have e2 : a ^ (n + 1) = a ^ n * a := view_as_power_with_one_factor_split_off a n
    have e3 : b ^ (n + 1) = b ^ n * b := view_as_power_with_one_factor_split_off b n
    have e1 : b ^ (n + 1 + 1) - a ^ (n + 1 + 1) = b * (b ^ n * b - a ^ n * a) + a ^ n * a * (b - a) := by
      rw [view_as_power_with_one_factor_split_off b (n + 1), view_as_power_with_one_factor_split_off a (n + 1), e2, e3]; grind
    rw [e2, e3] at lo hi hle
    have hX : 0 ≤ ((n : Rat) + 1) * a ^ n * (b - a) := by
      have := Rat.natCast_nonneg (a := n)
      exact yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (by grind) han) hh
    have m1 := yield_product_monotone_in_one_input .weak .second lo hb
    have m2 := yield_product_monotone_in_one_input .weak .second hi hb
    have m3 := yield_product_monotone_in_one_input .weak .first hab hX
    have m4 := yield_product_monotone_in_one_input .weak .first hle hh
    push_cast
    rw [e1, e2, e3]
    constructor <;> grind

/-- Gregory's term moves by at least aᵏ·h and at most bᵏ·h (k = 2j). -/
theorem gt_step_between {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) :
    a ^ (2 * j) * (b - a) ≤ gt b j - gt a j ∧ gt b j - gt a j ≤ b ^ (2 * j) * (b - a) := by
  obtain ⟨lo, hi⟩ := pow_step_between ha hab (2 * j)
  have hd : (0 : Rat) < ((2 * j + 1 : Nat) : Rat) := by exact_mod_cast (by constructive_linarith : 0 < 2 * j + 1)
  have hc : ((2 * j : Nat) : Rat) + 1 = ((2 * j + 1 : Nat) : Rat) := by push_cast; rfl
  rw [hc] at lo hi
  unfold gt
  have e : b ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat) - a ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat) =
      (b ^ (2 * j + 1) - a ^ (2 * j + 1)) / ((2 * j + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [e]
  obtain ⟨d, hdd⟩ : ∃ d, d = ((2 * j + 1 : Nat) : Rat) := ⟨_, rfl⟩
  rw [← hdd] at lo hi hd ⊢
  have hdi : d * d⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hinv : 0 ≤ d⁻¹ := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hd)
  have l2 := yield_product_monotone_in_one_input .weak .first lo hinv
  have h2 := yield_product_monotone_in_one_input .weak .first hi hinv
  rw [Rat.div_def]
  have ea : d * a ^ (2 * j) * (b - a) * d⁻¹ = a ^ (2 * j) * (b - a) := by
    rw [show d * a ^ (2 * j) * (b - a) * d⁻¹ = (d * d⁻¹) * (a ^ (2 * j) * (b - a)) by grind, hdi]; grind
  have eb : d * b ^ (2 * j) * (b - a) * d⁻¹ = b ^ (2 * j) * (b - a) := by
    rw [show d * b ^ (2 * j) * (b - a) * d⁻¹ = (d * d⁻¹) * (b ^ (2 * j) * (b - a)) by grind, hdi]; grind
  constructor <;> grind


theorem neg_one_pow_cases : ∀ n : Nat, ((-1 : Rat)) ^ n = 1 ∨ ((-1 : Rat)) ^ n = -1
  | 0 => by simp
  | n + 1 => by rw [view_as_power_with_one_factor_split_off]; rcases neg_one_pow_cases n with h | h <;> rw [h] <;> grind

-- `sq_nonneg_q`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- Σ_{k<n} (−1)ᵏ·a^(2k), the start of 1/(1 + a²). -/
def geoAlt (a : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geoAlt a n + (-1) ^ n * a ^ (2 * n)

/-- Σ_{k<n} y^(2k), the start of 1/(1 − y²). -/
def evenSum (y : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => evenSum y n + y ^ (2 * n)

theorem pow_two_succ (a : Rat) (n : Nat) : a ^ (2 * (n + 1)) = a ^ (2 * n) * (a * a) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by constructive_linarith, view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off]; grind

theorem geoAlt_mul (a : Rat) : ∀ n, (1 + a * a) * geoAlt a n = 1 - (-1) ^ n * a ^ (2 * n)
  | 0 => by simp [geoAlt] <;> grind
  | n + 1 => by
    have ih := geoAlt_mul a n
    simp only [geoAlt]
    rw [view_as_power_with_one_factor_split_off, pow_two_succ]
    grind

theorem evenSum_mul (y : Rat) : ∀ n, (1 - y * y) * evenSum y n = 1 - y ^ (2 * n)
  | 0 => by simp [evenSum] <;> grind
  | n + 1 => by
    have ih := evenSum_mul y n
    simp only [evenSum]
    rw [pow_two_succ]
    grind

theorem evenSum_le {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n, evenSum a n ≤ evenSum b n
  | 0 => Rat.le_refl
  | n + 1 => by
    have ih := evenSum_le ha hab n
    have := pow_le_pow_of_le ha hab (2 * n)
    simp only [evenSum]; grind

/-- The even powers drift apart slowly: (1 − a²)(1 − b²)·(Σ b^(2k) − Σ a^(2k)) ≤ b² − a². -/
theorem evenSum_gap {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (n : Nat) :
    (1 - a * a) * ((1 - b * b) * (evenSum b n - evenSum a n)) ≤ b * b - a * a := by
  have hP := evenSum_mul b n
  have hQ := evenSum_mul a n
  have hpow := pow_le_pow_of_le ha hab (2 * n)
  have hB : 0 ≤ b ^ (2 * n) := yield_product_keeps_sign_above_zero_power .weak (by grind)
  have hbb : b * b ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .second hb (show 0 ≤ b by grind); grind
  have haa : a * a ≤ b * b := by
    have s1 := yield_product_monotone_in_one_input .weak .second hab ha
    have s2 := yield_product_monotone_in_one_input .weak .first hab (show 0 ≤ b by grind); grind
  have m1 := yield_product_monotone_in_one_input .weak .second hpow (show 0 ≤ 1 - b * b by grind)
  have m2 := yield_product_monotone_in_one_input .weak .first (show 1 - b * b ≤ 1 - a * a by grind) hB
  have e : (1 - a * a) * ((1 - b * b) * (evenSum b n - evenSum a n)) =
      (1 - a * a) * ((1 - b * b) * evenSum b n) - (1 - b * b) * ((1 - a * a) * evenSum a n) := by grind
  rw [e, hP, hQ]
  grind

theorem inv_one_add_sq (a : Rat) : 0 < (1 + a * a)⁻¹ ∧ (1 + a * a)⁻¹ ≤ 1 ∧ (1 + a * a) * (1 + a * a)⁻¹ = 1 := by
  have hp : 0 < 1 + a * a := by have := Moves.Missing.sq_nonneg a; grind
  have hi : (1 + a * a) * (1 + a * a)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hpos : 0 < (1 + a * a)⁻¹ := yield_inverse_keeps_sign_above_zero .strict hp
  refine ⟨hpos, ?_, hi⟩
  have := yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg a) (yield_weak_bound_from_strict_bound hpos)
  grind

/-- **A short step of Gregory's sum**: for 0 ≤ a ≤ b ≤ 1/5 and h = b − a, the first n terms move by
    h/(1 + a²) give or take h² + h·a^(2n). -/
theorem greg_step_close {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 5) (n : Nat) :
    -((b - a) * (b - a) + (b - a) * a ^ (2 * n)) ≤ greg b n - greg a n - (b - a) * (1 + a * a)⁻¹ ∧
      greg b n - greg a n - (b - a) * (1 + a * a)⁻¹ ≤ (b - a) * (b - a) + (b - a) * a ^ (2 * n) := by
  have hh : 0 ≤ b - a := by grind
  -- the sum of the small leftovers
  have hE : ∀ n, -((b - a) * (evenSum b n - evenSum a n)) ≤ greg b n - greg a n - (b - a) * geoAlt a n ∧
      greg b n - greg a n - (b - a) * geoAlt a n ≤ (b - a) * (evenSum b n - evenSum a n) := by
    intro n
    induction n with
    | zero => simp [greg, geoAlt, evenSum] <;> grind
    | succ n ih =>
      obtain ⟨lo, hi⟩ := gt_step_between ha hab n
      simp only [greg, geoAlt, evenSum]
      have m1 : a ^ (2 * n) * (b - a) = (b - a) * a ^ (2 * n) := by grind
      have m2 : b ^ (2 * n) * (b - a) = (b - a) * b ^ (2 * n) := by grind
      rcases neg_one_pow_cases n with hs | hs <;> rw [hs] <;> constructor <;> grind
  obtain ⟨Elo, Ehi⟩ := hE n
  have hG := geoAlt_mul a n
  obtain ⟨hA0, hA1, hAi⟩ := inv_one_add_sq a
  have hpa : 0 ≤ a ^ (2 * n) := yield_product_keeps_sign_above_zero_power .weak ha
  -- geoAlt − A = −A·s·a^(2n)
  have hgA : geoAlt a n - (1 + a * a)⁻¹ = -((1 + a * a)⁻¹ * ((-1) ^ n * a ^ (2 * n))) := by
    have : (1 + a * a)⁻¹ * ((1 + a * a) * geoAlt a n) = geoAlt a n := by
      rw [show (1 + a * a)⁻¹ * ((1 + a * a) * geoAlt a n) = ((1 + a * a) * (1 + a * a)⁻¹) * geoAlt a n by grind,
        hAi]; grind
    rw [hG] at this; grind
  have tail : -((b - a) * a ^ (2 * n)) ≤ (b - a) * (geoAlt a n - (1 + a * a)⁻¹) ∧
      (b - a) * (geoAlt a n - (1 + a * a)⁻¹) ≤ (b - a) * a ^ (2 * n) := by
    rw [hgA]
    have t1 := yield_product_monotone_in_one_input .weak .first hA1 hpa
    have t0 := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hA0) hpa
    rcases neg_one_pow_cases n with hs | hs <;> rw [hs]
    · have u1 := yield_product_monotone_in_one_input .weak .second t1 hh
      have u0 := yield_product_keeps_sign_above_zero .weak hh t0
      constructor <;> grind
    · have u1 := yield_product_monotone_in_one_input .weak .second t1 hh
      have u0 := yield_product_keeps_sign_above_zero .weak hh t0
      constructor <;> grind
  -- the gap of even sums is at most h/2
  have hgap := evenSum_gap ha hab (by grind) n
  have hD0 : 0 ≤ evenSum b n - evenSum a n := by have := evenSum_le ha hab n; grind
  have hbb : b * b ≤ 1 / 25 := by
    have := yield_product_monotone_in_one_input .weak .second hb (show 0 ≤ b by grind)
    have := yield_product_monotone_in_one_input .weak .first hb (show (0 : Rat) ≤ 1 / 5 by grind); grind
  have haa : a * a ≤ b * b := by
    have s1 := yield_product_monotone_in_one_input .weak .second hab ha
    have s2 := yield_product_monotone_in_one_input .weak .first hab (show 0 ≤ b by grind); grind
  have hD : evenSum b n - evenSum a n ≤ (b - a) / 2 := by
    have k1 : (24 / 25 : Rat) * (evenSum b n - evenSum a n) ≤ (1 - b * b) * (evenSum b n - evenSum a n) :=
      yield_product_monotone_in_one_input .weak .first (by grind) hD0
    have k2 : (24 / 25 : Rat) * ((1 - b * b) * (evenSum b n - evenSum a n)) ≤
        (1 - a * a) * ((1 - b * b) * (evenSum b n - evenSum a n)) :=
      yield_product_monotone_in_one_input .weak .first (by grind) (yield_product_keeps_sign_above_zero .weak (by grind) hD0)
    have k3 := yield_product_monotone_in_one_input .weak .second k1 (show (0 : Rat) ≤ 24 / 25 by grind)
    have e : b * b - a * a = (b - a) * (b + a) := by grind
    have k4 := yield_product_monotone_in_one_input .weak .second (show b + a ≤ 2 / 5 by grind) hh
    grind
  have hD2 := yield_product_monotone_in_one_input .weak .second hD hh
  have hhh := Moves.Missing.sq_nonneg (b - a)
  have e : greg b n - greg a n - (b - a) * (1 + a * a)⁻¹ =
      (greg b n - greg a n - (b - a) * geoAlt a n) + (b - a) * (geoAlt a n - (1 + a * a)⁻¹) := by grind
  rw [e]
  constructor <;> grind


/-! ## Small angles: cos w is 1 and sin w is w, give or take 3w² -/

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.SeriesProduct Moves.Limits.AngleAddition CircleOp.E

theorem inv_succ_le_inv {j : Nat} : ((j : Rat) + 2 + 1)⁻¹ ≤ ((j : Rat) + 1)⁻¹ := by
  have h1 : (0 : Rat) < (j : Rat) + 1 := by have := Rat.natCast_nonneg (a := j); grind
  have h3 : (0 : Rat) < (j : Rat) + 2 + 1 := by grind
  have hu : ((j : Rat) + 1) * ((j : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hv : ((j : Rat) + 2 + 1) * ((j : Rat) + 2 + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have pu := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict h1)
  have pv := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict h3)
  have e1 := congrArg (· * ((j : Rat) + 2 + 1)⁻¹) hu
  have e2 := congrArg (· * ((j : Rat) + 1)⁻¹) hv
  have := yield_product_keeps_sign_above_zero .weak pu pv
  grind

/-- Past the second term: sᵏ⁺²/(k+2)! ≤ s² · 1/k! for 0 ≤ s ≤ 1. -/
theorem expTerm_two_shift {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ j, expTerm s (j + 2) ≤ s * s * expTerm (1 : Rat) j
  | 0 => by
    have a : (((0 : Nat) : Rat) + 1)⁻¹ = 1 := by decide +kernel
    have b : (((1 : Nat) : Rat) + 1)⁻¹ = 1 / 2 := by decide +kernel
    show 1 * (s * (((0 : Nat) : Rat) + 1)⁻¹) * (s * (((1 : Nat) : Rat) + 1)⁻¹) ≤ s * s * 1
    rw [a, b]; have := Moves.Missing.sq_nonneg s; grind
  | j + 1 => by
    have ih := expTerm_two_shift h0 h1 j
    have hj : (0 : Rat) < (j : Rat) + 1 := by have := Rat.natCast_nonneg (a := j); grind
    have pj := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hj)
    have hk : (0 : Rat) < ((j + 2 : Nat) : Rat) + 1 := by have := Rat.natCast_nonneg (a := j + 2); grind
    have pk := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hk)
    have hc : ((j + 2 : Nat) : Rat) + 1 = (j : Rat) + 2 + 1 := by push_cast; rfl
    have hinv := inv_succ_le_inv (j := j)
    rw [← hc] at hinv
    have r1 : s * (((j + 2 : Nat) : Rat) + 1)⁻¹ ≤ 1 * ((j : Rat) + 1)⁻¹ := by
      have := yield_product_monotone_in_one_input .weak .first h1 pk; grind
    have r0 : 0 ≤ s * (((j + 2 : Nat) : Rat) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak h0 pk
    have hE := expTerm_nonneg (show (0 : Rat) ≤ 1 by grind) j
    have hS := expTerm_nonneg h0 (j + 2)
    have m1 := yield_product_monotone_in_one_input .weak .first ih r0
    have m2 := yield_product_monotone_in_one_input .weak .second r1 (yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg s) hE)
    show expTerm s (j + 2) * (s * (((j + 2 : Nat) : Rat) + 1)⁻¹) ≤ s * s * (expTerm (1 : Rat) j * (1 * ((j : Rat) + 1)⁻¹))
    grind

theorem expBound_one_le : expBound 1 ≤ 3 := by decide +kernel

/-- **The rest past two terms is at most 3w²** for |w| ≤ 1. -/
theorem series_past_two {c : Nat → Rat} (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) {w : Rat}
    (hw : -1 ≤ w ∧ w ≤ 1) : ∀ j, -(3 * (w * w)) ≤ seriesAt c w (j + 2) - seriesAt c w 2 ∧
      seriesAt c w (j + 2) - seriesAt c w 2 ≤ 3 * (w * w) := by
  have hs0 := size_nonneg w
  have hs1 : size w ≤ 1 := by unfold size; split <;> grind
  have hss : size w * size w = w * w := by unfold size; split <;> grind
  have key : ∀ j, -(w * w * expSum (1 : Rat) j) ≤ seriesAt c w (j + 2) - seriesAt c w 2 ∧
      seriesAt c w (j + 2) - seriesAt c w 2 ≤ w * w * expSum (1 : Rat) j := by
    intro j
    induction j with
    | zero => simp [expSum] <;> grind
    | succ j ih =>
      rw [show j + 1 + 2 = (j + 2) + 1 by constructive_linarith, seriesAt_succ]
      have hwin := expTerm_within (show -size w ≤ w ∧ w ≤ size w by unfold size; split <;> grind) (j + 2)
      have hsh := expTerm_two_shift hs0 hs1 j
      rw [hss] at hsh
      have ht := sign_within (hc (j + 2)) hwin
      simp only [expSum]
      constructor <;> grind
  intro j
  obtain ⟨lo, hi⟩ := key j
  have hB := expSum_le_expBound (show (0 : Rat) ≤ 1 by grind) j
  have := yield_product_monotone_in_one_input .weak .second (Rat.le_trans hB expBound_one_le) (Moves.Missing.sq_nonneg w)
  constructor <;> grind

-- `expTerm_one_eq`: same statement as `Moves.Limits.NumberCurves.expTerm_one_eq_self`, kept there (one proof per fact, Dec 17, 2026).

theorem cos_two_terms (w : Rat) : seriesAt cw w 2 = 1 := by
  show rsum (fun k => cw k * expTerm w k) 2 = 1
  simp only [rsum, cw, Moves.Limits.NumberCurves.expTerm_one_eq_self]; simp [expTerm] <;> grind

theorem sin_two_terms (w : Rat) : seriesAt sw w 2 = w := by
  show rsum (fun k => sw k * expTerm w k) 2 = w
  simp only [rsum, sw, Moves.Limits.NumberCurves.expTerm_one_eq_self]; simp [expTerm] <;> grind


/-! ## The turning of 1 + iy, without square roots: w(y) = (1 + iy)²/(1 + y²) -/

/-- The real part of (1 + iy)²/(1 + y²). -/
def wr (y : Rat) : Rat := (1 - y * y) * (1 + y * y)⁻¹
/-- The imaginary part of (1 + iy)²/(1 + y²). -/
def wi (y : Rat) : Rat := 2 * y * (1 + y * y)⁻¹

/-- The turn from a to b: w(b) times w(a) turned back. -/
def tr (a b : Rat) : Rat := wr b * wr a + wi b * wi a
def ti (a b : Rat) : Rat := wi b * wr a - wr b * wi a

/-- The angle 2·g measured against w(y): (cos + i sin)(2g) times w(y) turned back, real and imaginary parts. -/
def Fr (y c s : Rat) : Rat := c * wr y + s * wi y
def Fi (y c s : Rat) : Rat := s * wr y - c * wi y

theorem w_unit (y : Rat) : wr y * wr y + wi y * wi y = 1 := by
  obtain ⟨_, _, hi⟩ := inv_one_add_sq y
  unfold wr wi
  have e : (1 - y * y) * (1 + y * y)⁻¹ * ((1 - y * y) * (1 + y * y)⁻¹) + 2 * y * (1 + y * y)⁻¹ * (2 * y * (1 + y * y)⁻¹) =
      ((1 + y * y) * (1 + y * y)⁻¹) * ((1 + y * y) * (1 + y * y)⁻¹) := by grind
  rw [e, hi]; grind

theorem w_bounds (y : Rat) : (-1 ≤ wr y ∧ wr y ≤ 1) ∧ (-1 ≤ wi y ∧ wi y ≤ 1) := by
  have hu := w_unit y
  have a := Moves.Missing.sq_nonneg (wr y)
  have b := Moves.Missing.sq_nonneg (wi y)
  have sq_le : ∀ z : Rat, z * z ≤ 1 → -1 ≤ z ∧ z ≤ 1 := by
    intro z hz
    constructor
    · apply Classical.byContradiction; intro h
      have := yield_product_monotone_in_one_input .strict .second (show z < -1 by grind) (show (0 : Rat) < -z by grind); grind
    · apply Classical.byContradiction; intro h
      have := yield_product_monotone_in_one_input .strict .second (show 1 < z by grind) (show (0 : Rat) < z by grind); grind
  exact ⟨sq_le _ (by grind), sq_le _ (by grind)⟩

theorem w_turn (a b : Rat) : wr b = wr a * tr a b - wi a * ti a b ∧ wi b = wi a * tr a b + wr a * ti a b := by
  have ha := w_unit a
  unfold tr ti
  constructor
  · have : wr a * (wr b * wr a + wi b * wi a) - wi a * (wi b * wr a - wr b * wi a) =
        wr b * (wr a * wr a + wi a * wi a) := by grind
    rw [this, ha]; grind
  · have : wi a * (wr b * wr a + wi b * wi a) + wr a * (wi b * wr a - wr b * wi a) =
        wi b * (wr a * wr a + wi a * wi a) := by grind
    rw [this, ha]; grind

theorem turn_unit (a b : Rat) : tr a b * tr a b + ti a b * ti a b = 1 := by
  have ha := w_unit a
  have hb := w_unit b
  unfold tr ti
  have : (wr b * wr a + wi b * wi a) * (wr b * wr a + wi b * wi a) + (wi b * wr a - wr b * wi a) * (wi b * wr a - wr b * wi a) =
      (wr a * wr a + wi a * wi a) * (wr b * wr b + wi b * wi b) := by grind
  rw [this, ha, hb]; grind

/-- **The step identity**: if the new angle is the old one turned by (cd, sd) up to (X, Y), the measured angle moves
    by exactly (X, Y) seen through w(b). -/
theorem F_step (a b p q cb sb : Rat) :
    Fr b cb sb - Fr a p q = (cb - (p * tr a b - q * ti a b)) * wr b + (sb - (q * tr a b + p * ti a b)) * wi b ∧
      Fi b cb sb - Fi a p q = (sb - (q * tr a b + p * ti a b)) * wr b - (cb - (p * tr a b - q * ti a b)) * wi b := by
  obtain ⟨e1, e2⟩ := w_turn a b
  have hu := turn_unit a b
  unfold Fr Fi
  rw [e1, e2]
  constructor
  · have : (p * tr a b - q * ti a b) * (wr a * tr a b - wi a * ti a b) + (q * tr a b + p * ti a b) * (wi a * tr a b + wr a * ti a b) =
        (p * wr a + q * wi a) * (tr a b * tr a b + ti a b * ti a b) := by grind
    rw [hu] at this; grind
  · have : (q * tr a b + p * ti a b) * (wr a * tr a b - wi a * ti a b) - (p * tr a b - q * ti a b) * (wi a * tr a b + wr a * ti a b) =
        (q * wr a - p * wi a) * (tr a b * tr a b + ti a b * ti a b) := by grind
    rw [hu] at this; grind

/-- **The turn is small**: 1 − 2h² ≤ tr ≤ 1, and ti is 2h/(1 + a²) give or take h², for 0 ≤ a ≤ b ≤ 1/5. -/
theorem turn_close {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 5) :
    (-(2 * ((b - a) * (b - a))) ≤ tr a b - 1 ∧ tr a b - 1 ≤ 2 * ((b - a) * (b - a))) ∧
      (-((b - a) * (b - a)) ≤ ti a b - 2 * (b - a) * (1 + a * a)⁻¹ ∧
        ti a b - 2 * (b - a) * (1 + a * a)⁻¹ ≤ (b - a) * (b - a)) := by
  obtain ⟨hA0, hA1, hAi⟩ := inv_one_add_sq a
  obtain ⟨hB0, hB1, hBi⟩ := inv_one_add_sq b
  have hAB := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hA0) (yield_weak_bound_from_strict_bound hB0)
  have hAB1 : (1 + a * a)⁻¹ * (1 + b * b)⁻¹ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first hA1 (yield_weak_bound_from_strict_bound hB0); grind
  have hhh := Moves.Missing.sq_nonneg (b - a)
  -- 1 − tr = 2h²·A·B
  have er : 1 - tr a b = 2 * ((b - a) * (b - a)) * ((1 + a * a)⁻¹ * (1 + b * b)⁻¹) := by
    unfold tr wr wi
    have one : (1 : Rat) = ((1 + a * a) * (1 + a * a)⁻¹) * ((1 + b * b) * (1 + b * b)⁻¹) := by rw [hAi, hBi]; grind
    rw [one]; grind
  -- ti − 2hA = −2h²·b·A·B
  have ei : ti a b - 2 * (b - a) * (1 + a * a)⁻¹ = -(2 * ((b - a) * (b - a)) * b * ((1 + a * a)⁻¹ * (1 + b * b)⁻¹)) := by
    unfold ti wr wi
    have : 2 * (b - a) * (1 + a * a)⁻¹ = 2 * (b - a) * (1 + a * a)⁻¹ * ((1 + b * b) * (1 + b * b)⁻¹) := by rw [hBi]; grind
    rw [this]; grind
  have k1 := yield_product_monotone_in_one_input .weak .second hAB1 (show 0 ≤ 2 * ((b - a) * (b - a)) by grind)
  have k0 := yield_product_keeps_sign_above_zero .weak (show 0 ≤ 2 * ((b - a) * (b - a)) by grind) hAB
  have hb0 : 0 ≤ b := by grind
  have k2 := yield_product_monotone_in_one_input .weak .first (show b ≤ 1 / 2 by grind) hAB
  have k3 := yield_product_monotone_in_one_input .weak .second k2 (show 0 ≤ 2 * ((b - a) * (b - a)) by grind)
  have k4 := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (show 0 ≤ 2 * ((b - a) * (b - a)) by grind) hb0) hAB
  have k5 := yield_product_monotone_in_one_input .weak .second hAB1 (show 0 ≤ (b - a) * (b - a) by grind)
  constructor
  · constructor <;> grind
  · rw [ei]; constructor <;> grind


/-! ## One step: the measured angle moves by at most a constant times h² -/

theorem greg_zero : ∀ n, greg 0 n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [greg, greg_zero n, gt]
    rw [view_as_power_with_one_factor_split_off]; grind

theorem pow_two_le_one {a : Rat} (ha : 0 ≤ a) (h1 : a ≤ 1) (n : Nat) : a ^ (2 * n) ≤ 1 := by
  exact Moves.Limits.pow_le_one_of_le_one ha h1 _

/-- Gregory's sum at a ≤ 1/5 stays within 1/2 of 0. -/
theorem greg_small {a : Rat} (ha : 0 ≤ a) (hb : a ≤ 1 / 5) (n : Nat) : -(1 / 2) ≤ greg a n ∧ greg a n ≤ 1 / 2 := by
  have h := greg_step_close (Rat.le_refl) ha hb n
  rw [greg_zero] at h
  have e : (1 + (0 : Rat) * 0)⁻¹ = 1 := by decide +kernel
  rw [e] at h
  have hp := pow_two_le_one (Rat.le_refl : (0:Rat) ≤ 0) (by grind) n
  have hp0 : 0 ≤ (0 : Rat) ^ (2 * n) := yield_product_keeps_sign_above_zero_power .weak (Rat.le_refl)
  have m := yield_product_monotone_in_one_input .weak .second hp (show 0 ≤ a - 0 by grind)
  have m2 := yield_product_monotone_in_one_input .weak .second hb (show 0 ≤ a by grind)
  constructor <;> grind

theorem series_at_zero {c : Nat → Rat} (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) :
    ∀ N, -1 ≤ seriesAt c 0 N ∧ seriesAt c 0 N ≤ 1
  | 0 => by show -1 ≤ (0 : Rat) ∧ (0 : Rat) ≤ 1; constructor <;> grind
  | 1 => by
    rw [show (1 : Nat) = 0 + 1 by rfl, seriesAt_succ]
    show -1 ≤ (0 : Rat) + c 0 * 1 ∧ (0 : Rat) + c 0 * 1 ≤ 1
    rcases hc 0 with h | h | h <;> rw [h] <;> constructor <;> grind
  | N + 2 => by
    have ih := series_at_zero hc (N + 1)
    rw [seriesAt_succ, expTerm_zero_succ]; grind

/-- Partial sums of cos and sin at |u| ≤ 1 stay within 4 of 0. -/
theorem series_bounded {c : Nat → Rat} (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) {u : Rat}
    (hu : -1 ≤ u ∧ u ≤ 1) (N : Nat) : -4 ≤ seriesAt c u N ∧ seriesAt c u N ≤ 4 := by
  have h := series_close_of_points_close hc (M := 1) (d := 1) (s := u) (t := 0) hu (by grind) (by grind) N
  have hz := series_at_zero hc N
  have hB := expBound_one_le
  constructor <;> grind

theorem expStart_le_six {x : Rat} (h : x ≤ 2) : expStart x ≤ 6 := by
  have : (2 * x).ceil ≤ (4 : Int) := Rat.ceil_le_iff.mpr (by push_cast; grind)
  show (2 * x).ceil.toNat + 2 ≤ 6; omega

/-- **The step algebra**: if the new angle is the old one turned by (cd, sd) within η, and (cd, sd) is the turn of w
    within κ, the measured angle moves by at most 2η + 16κ. -/
theorem step_algebra {a b p q cb sb cd sd η κ : Rat} (hp : -4 ≤ p ∧ p ≤ 4) (hq : -4 ≤ q ∧ q ≤ 4)
    (h1 : -η ≤ cb - (p * cd - q * sd) ∧ cb - (p * cd - q * sd) ≤ η)
    (h2 : -η ≤ sb - (q * cd + p * sd) ∧ sb - (q * cd + p * sd) ≤ η)
    (h3 : -κ ≤ cd - tr a b ∧ cd - tr a b ≤ κ) (h4 : -κ ≤ sd - ti a b ∧ sd - ti a b ≤ κ) :
    (-(2 * η + 16 * κ) ≤ Fr b cb sb - Fr a p q ∧ Fr b cb sb - Fr a p q ≤ 2 * η + 16 * κ) ∧
      (-(2 * η + 16 * κ) ≤ Fi b cb sb - Fi a p q ∧ Fi b cb sb - Fi a p q ≤ 2 * η + 16 * κ) := by
  obtain ⟨e1, e2⟩ := F_step a b p q cb sb
  obtain ⟨hwr, hwi⟩ := w_bounds b
  have a1 := mul_within hp h3
  have a2 := mul_within hq h4
  have a3 := mul_within hq h3
  have a4 := mul_within hp h4
  have hX : -(η + 8 * κ) ≤ cb - (p * tr a b - q * ti a b) ∧ cb - (p * tr a b - q * ti a b) ≤ η + 8 * κ := by
    constructor <;> grind
  have hY : -(η + 8 * κ) ≤ sb - (q * tr a b + p * ti a b) ∧ sb - (q * tr a b + p * ti a b) ≤ η + 8 * κ := by
    constructor <;> grind
  have b1 := mul_within hX hwr
  have b2 := mul_within hY hwi
  have b3 := mul_within hY hwr
  have b4 := mul_within hX hwi
  rw [e1, e2]
  constructor <;> constructor <;> grind


/-- **One short step**: between Gregory's sums at a and b (0 ≤ a ≤ b ≤ 1/5, h = b − a), the angle 2·(Gregory's sum)
    measured against w moves by at most 2η + 16κ, with η = 2·2ᴺ/N! the series' leftover and κ = 64h² + 2h·a^(2n). -/
theorem trig_step {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 5) (n N : Nat) (hN : 6 ≤ N) :
    (-(2 * (2 * expTerm (2 : Rat) N) + 16 * (64 * ((b - a) * (b - a)) + 2 * ((b - a) * a ^ (2 * n)))) ≤
        Fr b (seriesAt cw (2 * greg b n) N) (seriesAt sw (2 * greg b n) N) -
          Fr a (seriesAt cw (2 * greg a n) N) (seriesAt sw (2 * greg a n) N) ∧
      Fr b (seriesAt cw (2 * greg b n) N) (seriesAt sw (2 * greg b n) N) -
          Fr a (seriesAt cw (2 * greg a n) N) (seriesAt sw (2 * greg a n) N) ≤
        2 * (2 * expTerm (2 : Rat) N) + 16 * (64 * ((b - a) * (b - a)) + 2 * ((b - a) * a ^ (2 * n)))) ∧
    (-(2 * (2 * expTerm (2 : Rat) N) + 16 * (64 * ((b - a) * (b - a)) + 2 * ((b - a) * a ^ (2 * n)))) ≤
        Fi b (seriesAt cw (2 * greg b n) N) (seriesAt sw (2 * greg b n) N) -
          Fi a (seriesAt cw (2 * greg a n) N) (seriesAt sw (2 * greg a n) N) ∧
      Fi b (seriesAt cw (2 * greg b n) N) (seriesAt sw (2 * greg b n) N) -
          Fi a (seriesAt cw (2 * greg a n) N) (seriesAt sw (2 * greg a n) N) ≤
        2 * (2 * expTerm (2 : Rat) N) + 16 * (64 * ((b - a) * (b - a)) + 2 * ((b - a) * a ^ (2 * n)))) := by
  have hh : 0 ≤ b - a := by grind
  have hR := greg_step_close ha hab hb n
  obtain ⟨hA0, hA1, hAi⟩ := inv_one_add_sq a
  have hpa := pow_two_le_one ha (by grind) n
  have hpa0 : 0 ≤ a ^ (2 * n) := yield_product_keeps_sign_above_zero_power .weak ha
  have hga := greg_small ha (by grind) n
  -- the turn of the sums, w, is at most 22/5 · h
  have k1 := yield_product_monotone_in_one_input .weak .second hA1 hh
  have k2 := yield_product_keeps_sign_above_zero .weak hh (yield_weak_bound_from_strict_bound hA0)
  have k3 := yield_product_monotone_in_one_input .weak .second hpa hh
  have k4 := yield_product_monotone_in_one_input .weak .second (show b - a ≤ 1 / 5 by grind) hh
  have k5 := yield_product_keeps_sign_above_zero .weak hh hpa0
  have hw : -(22 / 5 * (b - a)) ≤ 2 * (greg b n - greg a n) ∧ 2 * (greg b n - greg a n) ≤ 22 / 5 * (b - a) := by
    constructor <;> grind
  have hw1 : -1 ≤ 2 * (greg b n - greg a n) ∧ 2 * (greg b n - greg a n) ≤ 1 := by constructor <;> grind
  have hu1 : -1 ≤ 2 * greg a n ∧ 2 * greg a n ≤ 1 := by constructor <;> grind
  have hww := mul_within hw hw
  -- the series pieces
  have hsplit : 2 * greg b n = 2 * greg a n + 2 * (greg b n - greg a n) := by grind
  rw [hsplit]
  have hsz : size (2 * greg a n) + size (2 * (greg b n - greg a n)) ≤ 2 := by
    unfold size; split <;> split <;> grind
  have hM : expStart (size (2 * greg a n) + size (2 * (greg b n - greg a n))) ≤ N :=
    Nat.le_trans (expStart_le_six hsz) hN
  have hη : 2 * expTerm (size (2 * greg a n) + size (2 * (greg b n - greg a n))) N ≤ 2 * expTerm (2 : Rat) N := by
    have := expTerm_le_of_le (Rat.add_nonneg (size_nonneg _) (size_nonneg _)) hsz N; grind
  have hc := combo_gap_le (2 * greg a n) (2 * (greg b n - greg a n)) (-1)
    (cp (2 * greg a n)) (cp (2 * (greg b n - greg a n))) (sp (2 * greg a n)) (sp (2 * (greg b n - greg a n))) cw
    (by intro i j; unfold cp sp; rw [(cw_sw_add i j).1]; grind) cw_cases hM
  have hs := combo_gap_le (2 * greg a n) (2 * (greg b n - greg a n)) 1
    (sp (2 * greg a n)) (cp (2 * (greg b n - greg a n))) (cp (2 * greg a n)) (sp (2 * (greg b n - greg a n))) sw
    (by intro i j; unfold cp sp; rw [(cw_sw_add i j).2]; grind) sw_cases hM
  have ec : ∀ t, rsum (cp t) N = seriesAt cw t N := fun _ => rfl
  have es : ∀ t, rsum (sp t) N = seriesAt sw t N := fun _ => rfl
  have ec' : ∀ t, rsum (fun N => cw N * expTerm t N) N = seriesAt cw t N := fun _ => rfl
  have es' : ∀ t, rsum (fun N => sw N * expTerm t N) N = seriesAt sw t N := fun _ => rfl
  simp only [ec, es, ec'] at hc
  simp only [ec, es, es'] at hs
  -- small angle
  have hN2 : N = (N - 2) + 2 := by constructive_linarith
  have sc := series_past_two cw_cases hw1 (N - 2)
  have ss := series_past_two sw_cases hw1 (N - 2)
  rw [← hN2, cos_two_terms] at sc
  rw [← hN2, sin_two_terms] at ss
  obtain ⟨htr, hti⟩ := turn_close ha hab hb
  have hp := series_bounded cw_cases hu1 N
  have hq := series_bounded sw_cases hu1 N
  have alg := step_algebra (a := a) (b := b) (cb := seriesAt cw (2 * greg a n + 2 * (greg b n - greg a n)) N)
    (sb := seriesAt sw (2 * greg a n + 2 * (greg b n - greg a n)) N)
    (cd := seriesAt cw (2 * (greg b n - greg a n)) N) (sd := seriesAt sw (2 * (greg b n - greg a n)) N)
    (η := 2 * expTerm (2 : Rat) N) (κ := 64 * ((b - a) * (b - a)) + 2 * ((b - a) * a ^ (2 * n))) hp hq
    (by constructor <;> grind) (by constructor <;> grind) (by constructor <;> grind) (by constructor <;> grind)
  exact alg

/-- **Adding up the steps**: if each of L steps moves f by at most e, the whole walk moves it by at most L·e. -/
theorem telescope {f : Nat → Rat} {e : Rat} : ∀ L : Nat,
    (∀ j, j < L → -e ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ e) →
      -((L : Rat) * e) ≤ f L - f 0 ∧ f L - f 0 ≤ (L : Rat) * e
  | 0 => by intro _; simp; constructor <;> grind
  | L + 1 => by
    intro h
    have ih := telescope L (fun j hj => h j (by constructive_linarith))
    have hl := h L (by constructive_linarith)
    have hc : ((L + 1 : Nat) : Rat) = (L : Rat) + 1 := by push_cast; rfl
    rw [hc]
    constructor <;> grind

/-- At angle 0 the cosine series is 1 and the sine series is 0, from two terms on. -/
theorem series_at_zero_eq (j : Nat) : seriesAt cw 0 (j + 2) = 1 ∧ seriesAt sw 0 (j + 2) = 0 := by
  have hz : (-1 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1 := by constructor <;> grind
  have a := series_past_two cw_cases hz j
  have b := series_past_two sw_cases hz j
  rw [cos_two_terms] at a
  rw [sin_two_terms] at b
  constructor <;> grind

theorem w_zero : wr 0 = 1 ∧ wi 0 = 0 := by
  have e : (1 + (0 : Rat) * 0)⁻¹ = 1 := by decide +kernel
  unfold wr wi; rw [e]; constructor <;> grind

/-- The walk starts at (1, 0): Gregory's sum at 0 is 0, so the angle is 0. -/
theorem walk_start (n j : Nat) :
    Fr 0 (seriesAt cw (2 * greg 0 n) (j + 2)) (seriesAt sw (2 * greg 0 n) (j + 2)) = 1 ∧
      Fi 0 (seriesAt cw (2 * greg 0 n) (j + 2)) (seriesAt sw (2 * greg 0 n) (j + 2)) = 0 := by
  rw [greg_zero, show (2 : Rat) * 0 = 0 by grind]
  obtain ⟨c, s⟩ := series_at_zero_eq j
  obtain ⟨w1, w2⟩ := w_zero
  unfold Fr Fi; rw [c, s, w1, w2]; constructor <;> grind

/-- **The walk**: L steps of size h from 0 to L·h ≤ 1/5. The angle 2·(Gregory's sum) measured against w(L·h)
    ends within L·e of (1, 0), e = 4·2ᴺ/N! + 16·(64h² + 2h·(Lh)^(2n)). -/
theorem walk {h : Rat} (h0 : 0 ≤ h) (L : Nat) (hL : (L : Rat) * h ≤ 1 / 5) (n N : Nat) (hN : 6 ≤ N) :
    let e := 4 * expTerm (2 : Rat) N + 16 * (64 * (h * h) + 2 * (h * ((L : Rat) * h) ^ (2 * n)))
    let x := (L : Rat) * h
    (-((L : Rat) * e) ≤ Fr x (seriesAt cw (2 * greg x n) N) (seriesAt sw (2 * greg x n) N) - 1 ∧
      Fr x (seriesAt cw (2 * greg x n) N) (seriesAt sw (2 * greg x n) N) - 1 ≤ (L : Rat) * e) ∧
    (-((L : Rat) * e) ≤ Fi x (seriesAt cw (2 * greg x n) N) (seriesAt sw (2 * greg x n) N) ∧
      Fi x (seriesAt cw (2 * greg x n) N) (seriesAt sw (2 * greg x n) N) ≤ (L : Rat) * e) := by
  intro e x
  have hN2 : N = (N - 2) + 2 := by constructive_linarith
  obtain ⟨s1, s2⟩ := walk_start n (N - 2)
  rw [← hN2] at s1 s2
  have hstep : ∀ j, j < L →
      (-e ≤ Fr ((j + 1 : Nat) * h) (seriesAt cw (2 * greg ((j + 1 : Nat) * h) n) N)
          (seriesAt sw (2 * greg ((j + 1 : Nat) * h) n) N) -
        Fr ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N) (seriesAt sw (2 * greg ((j : Nat) * h) n) N) ∧
       Fr ((j + 1 : Nat) * h) (seriesAt cw (2 * greg ((j + 1 : Nat) * h) n) N)
          (seriesAt sw (2 * greg ((j + 1 : Nat) * h) n) N) -
        Fr ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N) (seriesAt sw (2 * greg ((j : Nat) * h) n) N) ≤ e) ∧
      (-e ≤ Fi ((j + 1 : Nat) * h) (seriesAt cw (2 * greg ((j + 1 : Nat) * h) n) N)
          (seriesAt sw (2 * greg ((j + 1 : Nat) * h) n) N) -
        Fi ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N) (seriesAt sw (2 * greg ((j : Nat) * h) n) N) ∧
       Fi ((j + 1 : Nat) * h) (seriesAt cw (2 * greg ((j + 1 : Nat) * h) n) N)
          (seriesAt sw (2 * greg ((j + 1 : Nat) * h) n) N) -
        Fi ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N) (seriesAt sw (2 * greg ((j : Nat) * h) n) N) ≤ e) := by
    intro j hj
    have hc : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by push_cast; rfl
    have hjL : (j : Rat) + 1 ≤ (L : Rat) := by exact_mod_cast hj
    have hj0 := Rat.natCast_nonneg (a := j)
    have m1 := yield_product_monotone_in_one_input .weak .first hjL h0
    have m0 := yield_product_keeps_sign_above_zero .weak hj0 h0
    rw [hc]
    have ha : 0 ≤ (j : Rat) * h := m0
    have hab : (j : Rat) * h ≤ ((j : Rat) + 1) * h := by grind
    have hb : ((j : Rat) + 1) * h ≤ 1 / 5 := by grind
    have hst := trig_step ha hab hb n N hN
    have hd : ((j : Rat) + 1) * h - (j : Rat) * h = h := by grind
    rw [hd] at hst
    have hp := pow_le_pow_of_le ha (show (j : Rat) * h ≤ (L : Rat) * h by grind) (2 * n)
    have hpm := yield_product_monotone_in_one_input .weak .second hp h0
    have : 2 * (2 * expTerm (2 : Rat) N) + 16 * (64 * (h * h) + 2 * (h * ((j : Rat) * h) ^ (2 * n))) ≤ e := by
      show _ ≤ 4 * expTerm (2 : Rat) N + 16 * (64 * (h * h) + 2 * (h * ((L : Rat) * h) ^ (2 * n))); grind
    constructor <;> constructor <;> grind
  have tr1 := telescope (f := fun j => Fr ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N)
    (seriesAt sw (2 * greg ((j : Nat) * h) n) N)) (e := e) L (fun j hj => (hstep j hj).1)
  have tr2 := telescope (f := fun j => Fi ((j : Nat) * h) (seriesAt cw (2 * greg ((j : Nat) * h) n) N)
    (seriesAt sw (2 * greg ((j : Nat) * h) n) N)) (e := e) L (fun j hj => (hstep j hj).2)
  have z : ((0 : Nat) : Rat) * h = 0 := by simp
  simp only [z] at tr1 tr2
  rw [s1] at tr1
  rw [s2] at tr2
  exact ⟨tr1, by constructor <;> grind⟩

/-- For 0 ≤ a ≤ 1/2, aᵏ · (k + 1) ≤ 1. -/
theorem pow_mul_succ_le {a : Rat} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : ∀ k : Nat, a ^ k * ((k : Rat) + 1) ≤ 1
  | 0 => by simp <;> grind
  | k + 1 => by
    have ih := pow_mul_succ_le h0 h1 k
    have hp : 0 ≤ a ^ k := yield_product_keeps_sign_above_zero_power .weak h0
    have hk := Rat.natCast_nonneg (a := k)
    have q := yield_product_monotone_in_one_input .weak .second (show (k : Rat) + 2 ≤ 2 * ((k : Rat) + 1) by grind) hp
    have r := yield_product_monotone_in_one_input .weak .second (show a ^ k * ((k : Rat) + 2) ≤ 2 by grind) h0
    have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by push_cast; rfl
    rw [hc, view_as_power_with_one_factor_split_off]
    grind

/-- **The end of the walk**: for 0 ≤ x ≤ 1/5, past any start, the cosine and sine series at 2·(Gregory's even sum)
    come within ε of the real and imaginary parts of (1 + ix)²/(1 + x²). -/
theorem walk_end {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) (N0 : Nat) {ε : Rat} (hε : 0 < ε) :
    ∃ m N, N0 ≤ m ∧ N0 ≤ N ∧
      (-ε ≤ seriesAt cw (2 * greg x (2 * m)) N - wr x ∧ seriesAt cw (2 * greg x (2 * m)) N - wr x ≤ ε) ∧
      (-ε ≤ seriesAt sw (2 * greg x (2 * m)) N - wi x ∧ seriesAt sw (2 * greg x (2 * m)) N - wi x ≤ ε) := by
  have hεi : ε * ε⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hεi0 : 0 < ε⁻¹ := yield_inverse_keeps_sign_above_zero .strict hε
  -- the number of steps
  let L := (400 * ε⁻¹).ceil.toNat + 1
  have hL1 : 400 * ε⁻¹ ≤ ((400 * ε⁻¹).ceil.toNat : Rat) := le_ceil_toNat _
  have hLc : (L : Rat) = ((400 * ε⁻¹).ceil.toNat : Rat) + 1 := by show (((400 * ε⁻¹).ceil.toNat + 1 : Nat) : Rat) = _; push_cast; rfl
  have hL0 : (0 : Rat) < (L : Rat) := by have := Rat.natCast_nonneg (a := (400 * ε⁻¹).ceil.toNat); grind
  have hεL : 400 ≤ ε * (L : Rat) := by
    have := yield_product_monotone_in_one_input .weak .second (show 400 * ε⁻¹ ≤ (L : Rat) by grind) (yield_weak_bound_from_strict_bound hε)
    grind
  -- the Gregory count
  let m := (60 * ε⁻¹).ceil.toNat + N0
  have hm1 : 60 * ε⁻¹ ≤ ((60 * ε⁻¹).ceil.toNat : Rat) := le_ceil_toNat _
  have hmc : ((2 * (2 * m) : Nat) : Rat) + 1 = 4 * (((60 * ε⁻¹).ceil.toNat : Nat) : Rat) + 4 * (N0 : Rat) + 1 := by
    push_cast; grind
  have hN00 := Rat.natCast_nonneg (a := N0)
  have hεm : 60 ≤ ε * (((2 * (2 * m) : Nat) : Rat) + 1) := by
    have := yield_product_monotone_in_one_input .weak .second
      (show 60 * ε⁻¹ ≤ ((2 * (2 * m) : Nat) : Rat) + 1 by grind) (yield_weak_bound_from_strict_bound hε)
    grind
  -- the step size
  have hLi : (L : Rat) * (L : Rat)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hLi0 : 0 < (L : Rat)⁻¹ := yield_inverse_keeps_sign_above_zero .strict hL0
  let h := x * (L : Rat)⁻¹
  have hh0 : 0 ≤ h := yield_product_keeps_sign_above_zero .weak h0 (yield_weak_bound_from_strict_bound hLi0)
  have hLh : (L : Rat) * h = x := by
    show (L : Rat) * (x * (L : Rat)⁻¹) = x
    rw [show (L : Rat) * (x * (L : Rat)⁻¹) = x * ((L : Rat) * (L : Rat)⁻¹) by grind, hLi]; grind
  -- the series length
  have hLe : (0 : Rat) < 12 * (L : Rat) := by grind
  have hLei : (12 * (L : Rat)) * (12 * (L : Rat))⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hε' : 0 < ε * (12 * (L : Rat))⁻¹ := yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict hLe)
  obtain ⟨N, hN0, _, hNe⟩ := expTerm_eventually_le (M := 2) (by grind) (N0 + 6) hε'
  have hw := walk hh0 L (by grind) (2 * m) N (by constructive_linarith)
  dsimp only at hw
  rw [hLh] at hw
  obtain ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩ := hw
  refine ⟨m, N, by omega, by omega, ?_⟩
  -- read the cosine and sine back from the walk
  obtain ⟨⟨wr1, wr2⟩, ⟨wi1, wi2⟩⟩ := w_bounds x
  have hu := w_unit x
  have hT0 : 0 ≤ expTerm (2 : Rat) N := expTerm_nonneg (by grind) N
  have hpow0 : 0 ≤ x ^ (2 * (2 * m)) := yield_product_keeps_sign_above_zero_power .weak h0
  have hT : 0 ≤ (L : Rat) * (4 * expTerm (2 : Rat) N + 16 * (64 * (h * h) + 2 * (h * x ^ (2 * (2 * m))))) := by
    have := yield_product_keeps_sign_above_zero .weak hh0 hpow0
    have := yield_product_keeps_sign_above_zero .weak hh0 hh0
    exact yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hL0) (by grind)
  obtain ⟨T, hTd⟩ : ∃ T, T = (L : Rat) * (4 * expTerm (2 : Rat) N + 16 * (64 * (h * h) + 2 * (h * x ^ (2 * (2 * m))))) :=
    ⟨_, rfl⟩
  rw [← hTd] at f1 f2 g1 g2 hT
  obtain ⟨c, hcd⟩ : ∃ c, c = seriesAt cw (2 * greg x (2 * m)) N := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = seriesAt sw (2 * greg x (2 * m)) N := ⟨_, rfl⟩
  rw [← hcd, ← hsd] at f1 f2 g1 g2
  rw [← hcd, ← hsd]
  have ec : c - wr x = (Fr x c s - 1) * wr x - Fi x c s * wi x := by unfold Fr Fi; grind
  have es : s - wi x = Fi x c s * wr x + (Fr x c s - 1) * wi x := by unfold Fr Fi; grind
  have a1 := mul_within (u := Fr x c s - 1) (v := wr x) ⟨f1, f2⟩ ⟨wr1, wr2⟩
  have a2 := mul_within (u := Fi x c s) (v := wi x) ⟨g1, g2⟩ ⟨wi1, wi2⟩
  have a3 := mul_within (u := Fi x c s) (v := wr x) ⟨g1, g2⟩ ⟨wr1, wr2⟩
  have a4 := mul_within (u := Fr x c s - 1) (v := wi x) ⟨f1, f2⟩ ⟨wi1, wi2⟩
  -- 2T ≤ ε
  have b1 : (L : Rat) * (2 * expTerm (2 : Rat) N) ≤ (L : Rat) * (ε * (12 * (L : Rat))⁻¹) :=
    yield_product_monotone_in_one_input .weak .second hNe (yield_weak_bound_from_strict_bound hL0)
  have b1' : (L : Rat) * (ε * (12 * (L : Rat))⁻¹) * 12 = ε := by
    rw [show (L : Rat) * (ε * (12 * (L : Rat))⁻¹) * 12 = ε * ((12 * (L : Rat)) * (12 * (L : Rat))⁻¹) by grind,
      hLei]; grind
  have b2 := yield_product_monotone_in_one_input .weak .second hεL hh0
  have b3 := yield_product_monotone_in_one_input .weak .second h1 (yield_weak_bound_from_strict_bound hε)
  have b4 := yield_product_monotone_in_one_input .weak .first h1 hh0
  have hp := pow_mul_succ_le h0 (by grind) (2 * (2 * m))
  have b5 := yield_product_monotone_in_one_input .weak .second hεm hpow0
  have b6 := yield_product_monotone_in_one_input .weak .first hp (yield_weak_bound_from_strict_bound hε)
  have b7 := yield_product_monotone_in_one_input .weak .first h1 hpow0
  have hTe : 2 * T ≤ ε := by
    have e1 : (L : Rat) * (h * h) = x * h := by rw [← hLh]; grind
    have e2 : (L : Rat) * (h * x ^ (2 * (2 * m))) = x * x ^ (2 * (2 * m)) := by rw [← hLh]; grind
    have e3 : h * (ε * (L : Rat)) = ε * x := by rw [← hLh]; grind
    rw [hTd]
    grind
  constructor <;> constructor <;> grind

open Moves.Limits.PiNumber in
/-- **Twice Gregory's sum as a number** (twice arctan x, for 0 ≤ x ≤ 1): even sums below, odd sums above,
    gap after n rounds 2xᴺ/N with N = 4n + 1. -/
def gregoryDoubleAngle (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Bracket Rat where
  lo n := 2 * greg x (2 * n)
  hi n := 2 * greg x (2 * n + 1)
  lo_le_hi n := by have := greg_odd_above x h0 n; grind
  lo_up n := by
    have := greg_even_up x h0 h1 n
    rw [show 2 * (n + 1) = 2 * n + 2 by constructive_linarith]; grind
  hi_down n := by
    have := greg_odd_down x h0 h1 n
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by constructive_linarith]; grind
  narrows ε hε := by
    let N := (2 * ε⁻¹).ceil.toNat
    have hN : 2 * ε⁻¹ ≤ (N : Rat) := le_ceil_toNat _
    have hεN : 2 ≤ ε * (N : Rat) := by
      have := yield_product_monotone_in_one_input .weak .second hN (yield_weak_bound_from_strict_bound hε)
      have hm : ε * ε⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
      grind
    refine ⟨N, ?_⟩
    have hg := gt_mul_le_one h0 h1 (2 * N)
    have he := greg_even_succ x N
    have hc : ((2 * (2 * N) + 1 : Nat) : Rat) = 4 * (N : Rat) + 1 := by push_cast; grind
    rw [hc] at hg
    have hn := Rat.natCast_nonneg (a := N)
    have hgt := gt_nonneg x h0 (2 * N)
    apply Classical.byContradiction
    intro h
    have hlt : ε < 2 * gt x (2 * N) := by grind
    have := yield_product_monotone_in_one_input .strict .first hlt (show (0 : Rat) < 4 * (N : Rat) + 1 by grind)
    have h3 : 0 ≤ ε * (3 * (N : Rat) + 1) := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hε) (by grind)
    grind

/-- **cos of twice Gregory's sum** at 0 ≤ x ≤ 1/5 is (1 − x²)/(1 + x²): twice the arctan of x is the angle of
    (1 + ix)². -/
theorem cos_gregoryDoubleAngle {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) :
    cosOfNumber (gregoryDoubleAngle x h0 (by grind)) ≈ ofRat ((1 - x * x) * (1 + x * x)⁻¹) := by
  apply yield_equal_by_close_points_at_every_step
  intro k ε hε
  obtain ⟨m, N, hm, hN, ⟨c1, c2⟩, _⟩ :=
    walk_end h0 h1 (k + expStart (cutBound (gregoryDoubleAngle x h0 (by grind)))) hε
  have hp := cosOfNumber_holds (gregoryDoubleAngle x h0 (by grind))
    (holds_lo_later (gregoryDoubleAngle x h0 (by grind)) (show k ≤ m by constructive_linarith)) (N := N) (by constructive_linarith)
  have hlo : (gregoryDoubleAngle x h0 (by grind)).lo m = 2 * greg x (2 * m) := rfl
  rw [hlo] at hp
  have e : rsum (cp (2 * greg x (2 * m))) N = seriesAt cw (2 * greg x (2 * m)) N := rfl
  unfold wr at c1 c2
  rw [e] at hp
  refine ⟨_, _, hp, ofRat_holds _ k, ?_, ?_⟩ <;> grind

/-- **sin of twice Gregory's sum** at 0 ≤ x ≤ 1/5 is 2x/(1 + x²). -/
theorem sin_gregoryDoubleAngle {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) :
    sinOfNumber (gregoryDoubleAngle x h0 (by grind)) ≈ ofRat (2 * x * (1 + x * x)⁻¹) := by
  apply yield_equal_by_close_points_at_every_step
  intro k ε hε
  obtain ⟨m, N, hm, hN, _, ⟨s1, s2⟩⟩ :=
    walk_end h0 h1 (k + expStart (cutBound (gregoryDoubleAngle x h0 (by grind)))) hε
  have hp := sinOfNumber_holds (gregoryDoubleAngle x h0 (by grind))
    (holds_lo_later (gregoryDoubleAngle x h0 (by grind)) (show k ≤ m by constructive_linarith)) (N := N) (by constructive_linarith)
  have hlo : (gregoryDoubleAngle x h0 (by grind)).lo m = 2 * greg x (2 * m) := rfl
  rw [hlo] at hp
  have e : rsum (sp (2 * greg x (2 * m))) N = seriesAt sw (2 * greg x (2 * m)) N := rfl
  unfold wi at s1 s2
  rw [e] at hp
  refine ⟨_, _, hp, ofRat_holds _ k, ?_, ?_⟩ <;> grind

end Moves.Limits.GregoryAngle
