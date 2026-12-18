import FusedAlgebra.Foundations.Lean_9_2_5_4_5__Sin
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma

namespace Moves.Limits

open Bracket BracketConstructiveReals Moves.Limits.SeriesProduct

namespace LogAll

/-- z = (y − 1)/(y + 1): for every y > 0 it lies strictly between −1 and 1. -/
def zOf (y : Rat) : Rat := (y - 1) * (y + 1)⁻¹

/-- The k-th term of log y: 2 · z^(2k+1)/(2k + 1), written 2 · z · (z²)ᵏ/(2k + 1). -/
def atTerm (z : Rat) (k : Nat) : Rat := 2 * z * (z * z) ^ k * (2 * (k : Rat) + 1)⁻¹

/-- The first n terms. -/
def atSum (z : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => atSum z n + atTerm z n

/-- A bound on the rest past n terms: 2|z|·(z²)ⁿ/(1 − z²), the geometric series with every 1/(2k + 1) set to 1. -/
def tail (z : Rat) (n : Nat) : Rat := 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹

theorem size_sq (z : Rat) : size z * size z = z * z := by unfold size; split <;> grind

theorem size_cases (z : Rat) : z = size z ∨ z = -size z := by unfold size; split <;> grind

-- `sq_nonneg'`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

-- `pow_nonneg'`: same statement as `Moves.Limits.Gamma.X_pow_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- 1 − z² = 4y/(y + 1)², so it is positive for y > 0. -/
theorem one_sub_sq_zOf {y : Rat} (hy : 0 < y) : 0 < 1 - zOf y * zOf y := by
  have hu : (y + 1) * (y + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hpos : 0 < (y + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by grind)
  have e : 1 - zOf y * zOf y = 4 * y * ((y + 1)⁻¹ * (y + 1)⁻¹) := by unfold zOf; grind
  rw [e]; exact yield_product_keeps_sign_above_zero .strict (by grind) (yield_product_keeps_sign_above_zero .strict hpos hpos)

/-- 1/(2k + 1) lies in (0, 1]. -/
theorem odd_inv_le_one (k : Nat) : 0 ≤ (2 * (k : Rat) + 1)⁻¹ ∧ (2 * (k : Rat) + 1)⁻¹ ≤ 1 := by
  have hk := Rat.natCast_nonneg (a := k)
  have hp : (0 : Rat) < 2 * (k : Rat) + 1 := by grind
  have hd := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp)
  have hm : (2 * (k : Rat) + 1) * (2 * (k : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  refine ⟨hd, ?_⟩
  have := yield_product_monotone_in_one_input .weak .first (show (1 : Rat) ≤ 2 * (k : Rat) + 1 by grind) hd
  grind

section
variable {z : Rat} (hD : 0 < 1 - z * z)
include hD

theorem tail_nonneg (n : Nat) : 0 ≤ tail z n := by
  unfold tail
  exact yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (by have := size_nonneg z; grind) (Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) n))
    (yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD))

/-- The bound drops by exactly 2|z|·(z²)ⁿ from one step to the next. -/
theorem tail_step (n : Nat) : tail z n - tail z (n + 1) = 2 * size z * (z * z) ^ n := by
  have hm : (1 - z * z) * (1 - z * z)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  unfold tail; rw [view_as_power_with_one_factor_split_off]
  have e : 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹ - 2 * size z * ((z * z) ^ n * (z * z)) * (1 - z * z)⁻¹ =
      2 * size z * (z * z) ^ n * ((1 - z * z) * (1 - z * z)⁻¹) := by grind
  rw [e, hm]; grind

end

/-- Each term is at most 2|z|·(z²)ᵏ either side of 0. -/
theorem atTerm_bound (z : Rat) (k : Nat) :
    -(2 * size z * (z * z) ^ k) ≤ atTerm z k ∧ atTerm z k ≤ 2 * size z * (z * z) ^ k := by
  have hw := Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) k
  have hs := size_nonneg z
  obtain ⟨hd0, hd1⟩ := odd_inv_le_one k
  have hA : 0 ≤ 2 * size z * (z * z) ^ k := yield_product_keeps_sign_above_zero .weak (by grind) hw
  have hz : z ≤ size z ∧ -size z ≤ z := by unfold size; split <;> grind
  have hP : 0 ≤ 2 * ((z * z) ^ k * (2 * (k : Rat) + 1)⁻¹) := by have := yield_product_keeps_sign_above_zero .weak hw hd0; grind
  have a := yield_product_monotone_in_one_input .weak .first hz.1 hP
  have b := yield_product_monotone_in_one_input .weak .first hz.2 hP
  have c := yield_product_monotone_in_one_input .weak .second hd1 hA
  have d := yield_product_keeps_sign_above_zero .weak hA hd0
  unfold atTerm
  constructor <;> grind

/-- For 0 ≤ r ≤ 1, rⁿ · (1 + n(1 − r)) ≤ 1 (Bernoulli's inequality turned round), so rⁿ goes to 0 when r < 1. -/
theorem pow_mul_le_one {r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∀ n : Nat, r ^ n * (1 + (n : Rat) * (1 - r)) ≤ 1
  | 0 => by simp <;> grind
  | n + 1 => by
    have ih := pow_mul_le_one h0 h1 n
    have hp := Moves.Limits.Gamma.X_pow_nonneg h0 n
    have hn := Rat.natCast_nonneg (a := n)
    have hq : 0 ≤ r ^ n * ((1 - r) * (1 - r)) * ((n : Rat) + 1) :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hp (Moves.Missing.sq_nonneg (1 - r))) (by grind)
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [view_as_power_with_one_factor_split_off, hc]
    have e : r ^ n * r * (1 + ((n : Rat) + 1) * (1 - r)) =
        r ^ n * (1 + (n : Rat) * (1 - r)) - r ^ n * ((1 - r) * (1 - r)) * ((n : Rat) + 1) := by grind
    rw [e]; grind

theorem atSum_zero (n : Nat) : atSum 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [atSum, atTerm, ih] <;> grind

theorem atTerm_neg (z : Rat) (k : Nat) : atTerm (-z) k = -atTerm z k := by
  unfold atTerm; rw [show -z * -z = z * z by grind]; grind

theorem atSum_neg (z : Rat) (n : Nat) : atSum (-z) n = -atSum z n := by
  induction n with
  | zero => simp [atSum]
  | succ n ih => simp only [atSum]; rw [ih, atTerm_neg]; grind

theorem size_neg (z : Rat) : size (-z) = size z := by unfold size; split <;> split <;> grind

theorem tail_neg (z : Rat) (n : Nat) : tail (-z) n = tail z n := by
  unfold tail; rw [size_neg, show -z * -z = z * z by grind]

/-- z for 1/y is −z for y. -/
theorem zOf_inv {y : Rat} (hy : 0 < y) : zOf y⁻¹ = -zOf y := by
  have h1 : y * y⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have h2 : (y + 1) * (y + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hyi : 0 < y⁻¹ := yield_inverse_keeps_sign_above_zero .strict hy
  have h3 : (y⁻¹ + 1) * (y⁻¹ + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  -- (1/y + 1) = (y + 1)/y, so its inverse is y/(y + 1)
  have h4 : (y⁻¹ + 1)⁻¹ = y * (y + 1)⁻¹ := by
    have : (y⁻¹ + 1) * (y * (y + 1)⁻¹) = 1 := by grind
    have e : (y⁻¹ + 1)⁻¹ * ((y⁻¹ + 1) * (y * (y + 1)⁻¹)) = (y⁻¹ + 1)⁻¹ * 1 := by rw [this]
    have h5 : (y⁻¹ + 1)⁻¹ * (y⁻¹ + 1) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
    grind
  unfold zOf; rw [h4]; grind

end LogAll

open LogAll in
/-- **log y** for every fraction y > 0, by one series: log y = 2(z + z³/3 + z⁵/5 + …) with z = (y − 1)/(y + 1).
    The cuts are the partial sums ∓ the geometric bound on the rest. -/
def log (y : Rat) (hy : 0 < y) : Bracket Rat where
  lo n := atSum (zOf y) n - tail (zOf y) n
  hi n := atSum (zOf y) n + tail (zOf y) n
  lo_le_hi n := by have := tail_nonneg (one_sub_sq_zOf hy) n; grind
  lo_up n := by
    have hs := tail_step (one_sub_sq_zOf hy) n
    have hb := (atTerm_bound (zOf y) n).1
    show _ ≤ atSum (zOf y) n + atTerm (zOf y) n - tail (zOf y) (n + 1)
    grind
  hi_down n := by
    have hs := tail_step (one_sub_sq_zOf hy) n
    have hb := (atTerm_bound (zOf y) n).2
    show atSum (zOf y) n + atTerm (zOf y) n + tail (zOf y) (n + 1) ≤ _
    grind
  narrows ε hε := by
    let z := zOf y
    have hD := one_sub_sq_zOf hy
    have hr0 := Moves.Missing.sq_nonneg z
    let A := 4 * size z * (1 - z * z)⁻¹
    have hA : 0 ≤ A := yield_product_keeps_sign_above_zero .weak (by have := size_nonneg z; grind) (yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD))
    have hden : 0 < (1 - z * z) * ε := yield_product_keeps_sign_above_zero .strict hD hε
    let n := (A * ((1 - z * z) * ε)⁻¹).ceil.toNat
    have hn : A * ((1 - z * z) * ε)⁻¹ ≤ (n : Rat) := le_ceil_toNat _
    have hnA : A ≤ (n : Rat) * ((1 - z * z) * ε) := by
      have := yield_product_monotone_in_one_input .weak .first hn (yield_weak_bound_from_strict_bound hden)
      have hm : ((1 - z * z) * ε)⁻¹ * ((1 - z * z) * ε) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
      grind
    have hb := pow_mul_le_one hr0 (show z * z ≤ 1 by grind) n
    have hp := Moves.Limits.Gamma.X_pow_nonneg hr0 n
    have hk := yield_product_monotone_in_one_input .weak .second hnA hp
    refine ⟨n, ?_⟩
    show atSum z n + tail z n - (atSum z n - tail z n) ≤ ε
    have e : atSum z n + tail z n - (atSum z n - tail z n) = (z * z) ^ n * A := by unfold tail; grind
    rw [e]
    have hn0 := Rat.natCast_nonneg (a := n)
    have : (z * z) ^ n * ((n : Rat) * (1 - z * z)) ≤ 1 := by grind
    have := yield_product_monotone_in_one_input .weak .first this (yield_weak_bound_from_strict_bound hε)
    grind

namespace LogAll

theorem log_lo (y : Rat) (hy : 0 < y) (n : Nat) : (log y hy).lo n = atSum (zOf y) n - tail (zOf y) n := rfl
theorem log_hi (y : Rat) (hy : 0 < y) (n : Nat) : (log y hy).hi n = atSum (zOf y) n + tail (zOf y) n := rfl

/-- The cuts of log (1/y) are those of −log y. -/
theorem log_inv_lo (y : Rat) (hy : 0 < y) (n : Nat) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n = -(log y hy).hi n := by
  rw [log_lo, log_hi, zOf_inv hy, atSum_neg, tail_neg]; grind

theorem log_inv_hi (y : Rat) (hy : 0 < y) (n : Nat) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).hi n = -(log y hy).lo n := by
  rw [log_lo, log_hi, zOf_inv hy, atSum_neg, tail_neg]; grind

/-- 2z/(1 − z²) ≤ y − 1 and 2z ≤ y − 1, for every y > 0. -/
theorem two_z_bounds {y : Rat} (hy : 0 < y) :
    2 * zOf y * (1 - zOf y * zOf y)⁻¹ ≤ y - 1 ∧ 2 * zOf y ≤ y - 1 := by
  have hu : (y + 1) * (y + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hupos : 0 < (y + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by grind)
  have hD := one_sub_sq_zOf hy
  have sq := Moves.Missing.sq_nonneg ((y - 1) * (y + 1)⁻¹)
  have e1 : (y - 1) * (1 - zOf y * zOf y) - 2 * zOf y = 2 * (((y - 1) * (y + 1)⁻¹) * ((y - 1) * (y + 1)⁻¹)) := by
    unfold zOf; grind
  have e2 : (y - 1) - 2 * zOf y = (y - 1) * (y - 1) * (y + 1)⁻¹ := by unfold zOf; grind
  have sq2 := yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg (y - 1)) (yield_weak_bound_from_strict_bound hupos)
  refine ⟨?_, by grind⟩
  have h : 2 * zOf y ≤ (y - 1) * (1 - zOf y * zOf y) := by grind
  have hi := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD)
  have := yield_product_monotone_in_one_input .weak .first h hi
  have hm : (1 - zOf y * zOf y) * (1 - zOf y * zOf y)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  grind

/-- With every term at or below 0, the sum of n + 1 terms is at most the first. -/
theorem atSum_le_first {z : Rat} (hz : z ≤ 0) : ∀ n, atSum z (n + 1) ≤ atTerm z 0
  | 0 => by show (0 : Rat) + atTerm z 0 ≤ atTerm z 0; grind
  | n + 1 => by
    have ih := atSum_le_first hz n
    have : atTerm z (n + 1) ≤ 0 := by
      unfold atTerm
      have hw := Moves.Limits.Gamma.X_pow_nonneg (Moves.Missing.sq_nonneg z) (n + 1)
      have hd := (odd_inv_le_one (n + 1)).1
      have := yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hw hd) (show (0 : Rat) ≤ -(2 * z) by grind)
      grind
    show atSum z (n + 1) + atTerm z (n + 1) ≤ _
    grind

end LogAll

open LogAll in
/-- **log y ≤ y − 1** for every y > 0, by **yield upper bound of limit by every lower bracket end**. Above y = 1 every cut is under the
    whole geometric bound 2z/(1 − z²); below y = 1 every term is negative, so every cut is under the first, 2z. -/
theorem log_le_sub_one (y : Rat) (hy : 0 < y) : log y hy ≤ ofRat (y - 1) := by
  apply yield_upper_bound_of_limit_by_every_lower_bracket_end
  intro n
  obtain ⟨b1, b2⟩ := two_z_bounds hy
  have hD := one_sub_sq_zOf hy
  by_cases hz : 0 ≤ zOf y
  · have h1 := (log y hy).lo_le_hi n
    have h2 := (log y hy).hi_anti (Nat.zero_le n)
    rw [log_hi, log_hi] at h2
    have h0 : atSum (zOf y) 0 + tail (zOf y) 0 = 2 * zOf y * (1 - zOf y * zOf y)⁻¹ := by
      simp only [atSum, tail]; unfold size; simp [hz] <;> grind
    rw [log_lo, log_hi] at h1
    rw [log_lo]
    grind
  · have h1 := (log y hy).lo_up n
    have ht := tail_nonneg hD (n + 1)
    have hs := atSum_le_first (show zOf y ≤ 0 by grind) n
    have h0 : atTerm (zOf y) 0 = 2 * zOf y := by
      have h1i : ((0 : Rat) + 1)⁻¹ = 1 := by decide +kernel
      simp [atTerm, h1i]
    rw [log_lo, log_lo] at h1
    rw [log_lo]
    grind

open LogAll in
/-- **1 − 1/y ≤ log y** for every y > 0: the bound above for 1/y, turned over. -/
theorem one_sub_inv_le_log (y : Rat) (hy : 0 < y) : ofRat (1 - y⁻¹) ≤ log y hy := by
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h := log_le_sub_one y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy) n
  have e := log_inv_lo y hy n
  change (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n ≤ y⁻¹ - 1 at h
  grind

open LogAll in
/-- **log 1 = 0**: z = 0, so every cut is 0. -/
theorem log_one_equal_zero : (log 1 (by decide) : BracketConstructiveReal Rat) = 0 := by
  apply BracketConstructiveReal.sound
  rw [equal_ofRat_iff]
  intro n
  have hz : zOf 1 = 0 := by decide +kernel
  have ht : tail 0 n = 0 := by simp [tail, size]
  constructor
  · show atSum (zOf 1) n - tail (zOf 1) n ≤ 0
    rw [hz, atSum_zero, ht]; decide +kernel
  · show 0 ≤ atSum (zOf 1) n + tail (zOf 1) n
    rw [hz, atSum_zero, ht]; decide +kernel

open LogAll in
/-- **log (1/y) = −log y**: the two brackets have the same cuts. -/
theorem log_inv_equal_neg (y : Rat) (hy : 0 < y) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy) : BracketConstructiveReal Rat) = -(log y hy : BracketConstructiveReal Rat) := by
  apply BracketConstructiveReal.sound
  apply yield_equal_by_shared_point_at_every_step
  intro n
  refine ⟨(log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n, holds_lo _ n, ?_⟩
  rw [log_inv_lo]
  exact ⟨Rat.le_refl, by have := (log y hy).lo_le_hi n; show -(log y hy).hi n ≤ -(log y hy).lo n; grind⟩

/-- log 2 to four places: 0.6931 ≤ log 2 ≤ 0.6932 (log 2 = 0.693147…). -/
theorem log_two_four_places : ofRat (6931 / 10000 : Rat) ≤ log 2 (by decide) ∧ log 2 (by decide) ≤ ofRat (6932 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (6931 / 10000 : Rat) ≤ (log 2 (by decide)).lo 6 := by
      show (6931 / 10000 : Rat) ≤ LogAll.atSum (LogAll.zOf 2) 6 - LogAll.tail (LogAll.zOf 2) 6
      decide +kernel
    exact Rat.le_trans hs ((log 2 (by decide)).lo_le_hi_any 6 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (log 2 (by decide)).hi 6 ≤ (6932 / 10000 : Rat) := by
      show LogAll.atSum (LogAll.zOf 2) 6 + LogAll.tail (LogAll.zOf 2) 6 ≤ (6932 / 10000 : Rat)
      decide +kernel
    exact Rat.le_trans ((log 2 (by decide)).lo_le_hi_any m 6) hu

/-- Past 2 by far: log 10 to four places, 2.3025 ≤ log 10 ≤ 2.3026 (log 10 = 2.302585…). -/
theorem log_ten_four_places :
    ofRat (23025 / 10000 : Rat) ≤ log 10 (by decide) ∧ log 10 (by decide) ≤ ofRat (23026 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (23025 / 10000 : Rat) ≤ (log 10 (by decide)).lo 34 := by
      show (23025 / 10000 : Rat) ≤ LogAll.atSum (LogAll.zOf 10) 34 - LogAll.tail (LogAll.zOf 10) 34
      decide +kernel
    exact Rat.le_trans hs ((log 10 (by decide)).lo_le_hi_any 34 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (log 10 (by decide)).hi 34 ≤ (23026 / 10000 : Rat) := by
      show LogAll.atSum (LogAll.zOf 10) 34 + LogAll.tail (LogAll.zOf 10) 34 ≤ (23026 / 10000 : Rat)
      decide +kernel
    exact Rat.le_trans ((log 10 (by decide)).lo_le_hi_any m 34) hu

end Moves.Limits
