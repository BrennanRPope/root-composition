import FusedAlgebra.Foundations.Lean_9_2_5_4_5__Sin
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma

namespace Moves.Limits

open Bracket BracketConstructiveReals Moves.Limits.SeriesProduct

-- To move to OrderedFieldFacts (batch D, Dec 18, 2026): a general ordered-field fact this page needed; the main
-- thread moves it to Foundations/Lean_9_2_5__OrderedFieldFacts.lean, so shared files stay in one place.
section ToMove
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- For y > 0: y + 1 > 0, and (y + 1)·(y + 1)⁻¹ = 1. -/
theorem _root_.OrderedFieldFacts.add_one_pos_and_mul_inv {y : α} (hy : 0 < y) : 0 < y + 1 ∧ (y + 1) * (y + 1)⁻¹ = 1 := by
  have h1 : (0 : α) < y + 1 := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  exact ⟨h1, Field.mul_inv_cancel (OrderedFieldFacts.ne_of_gt h1)⟩

end ToMove

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

namespace LogAll

/-- z = (y − 1)/(y + 1): for every y > 0 it lies strictly between −1 and 1. -/
def zOf (y : α) : α := (y - 1) * (y + 1)⁻¹

/-- The k-th term of log y: 2 · z^(2k+1)/(2k + 1), written 2 · z · (z²)ᵏ/(2k + 1). -/
def atTerm (z : α) (k : Nat) : α := 2 * z * (z * z) ^ k * (2 * (k : α) + 1)⁻¹

/-- The first n terms. -/
def atSum (z : α) : Nat → α
  | 0 => 0
  | n + 1 => atSum z n + atTerm z n

/-- A bound on the rest past n terms: 2|z|·(z²)ⁿ/(1 − z²), the geometric series with every 1/(2k + 1) set to 1. -/
def tail (z : α) (n : Nat) : α := 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹

-- `sq_nonneg'`: same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

-- `pow_nonneg'`: same statement as `OrderedFieldFacts.pow_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- 1 − z² = 4y/(y + 1)², so it is positive for y > 0. -/
theorem one_sub_sq_zOf {y : α} (hy : 0 < y) : 0 < 1 - zOf y * zOf y := by
  obtain ⟨hy1, hu⟩ := OrderedFieldFacts.add_one_pos_and_mul_inv hy
  have hpos : 0 < (y + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict hy1
  have hu2 : (y + 1) * (y + 1)⁻¹ * ((y + 1) * (y + 1)⁻¹) = 1 := by rw [hu, OrderedFieldFacts.mul_one]
  have e : 1 - zOf y * zOf y = 4 * y * ((y + 1)⁻¹ * (y + 1)⁻¹) := by unfold zOf; constructive_linarith
  rw [e]; exact yield_product_keeps_sign_above_zero .strict
    (yield_product_keeps_sign_above_zero .strict (OrderedFieldFacts.ofNat_pos 3) hy)
    (yield_product_keeps_sign_above_zero .strict hpos hpos)

/-- 1/(2k + 1) lies in (0, 1]. -/
theorem odd_inv_le_one (k : Nat) : 0 ≤ (2 * (k : α) + 1)⁻¹ ∧ (2 * (k : α) + 1)⁻¹ ≤ 1 := by
  have hk := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  have h01 := OrderedFieldFacts.zero_lt_one (α := α)
  have hp : (0 : α) < 2 * (k : α) + 1 := by constructive_linarith
  have hd := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hp)
  have hm : (2 * (k : α) + 1) * (2 * (k : α) + 1)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hp)
  refine ⟨hd, ?_⟩
  have h : 1 * (2 * (k : α) + 1)⁻¹ ≤ (2 * (k : α) + 1) * (2 * (k : α) + 1)⁻¹ :=
    yield_product_monotone_in_one_input .weak .first (show (1 : α) ≤ 2 * (k : α) + 1 by constructive_linarith) hd
  constructive_linarith

section
variable {z : α} (hD : 0 < 1 - z * z)
include hD

theorem tail_nonneg (n : Nat) : 0 ≤ tail z n := by
  unfold tail
  have hs := size_nonneg z
  exact yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak
    (show (0 : α) ≤ 2 * size z by constructive_linarith) (OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.mul_self_nonneg z)))
    (yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD))

/-- The bound drops by exactly 2|z|·(z²)ⁿ from one step to the next. -/
theorem tail_step (n : Nat) : tail z n - tail z (n + 1) = 2 * size z * (z * z) ^ n := by
  have hm : (1 - z * z) * (1 - z * z)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hD)
  unfold tail; rw [view_as_power_with_one_factor_split_off]
  have e : 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹ - 2 * size z * ((z * z) ^ n * (z * z)) * (1 - z * z)⁻¹ =
      2 * size z * (z * z) ^ n * ((1 - z * z) * (1 - z * z)⁻¹) := by constructive_ring
  rw [e, hm, OrderedFieldFacts.mul_one]

end

/-- Each term is at most 2|z|·(z²)ᵏ either side of 0. -/
theorem atTerm_bound (z : α) (k : Nat) :
    -(2 * size z * (z * z) ^ k) ≤ atTerm z k ∧ atTerm z k ≤ 2 * size z * (z * z) ^ k := by
  have hw : 0 ≤ (z * z) ^ k := OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.mul_self_nonneg z)
  have hs := size_nonneg z
  obtain ⟨hd0, hd1⟩ := odd_inv_le_one (α := α) k
  have hA : 0 ≤ 2 * size z * (z * z) ^ k :=
    yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ 2 * size z by constructive_linarith) hw
  have hz : z ≤ size z ∧ -size z ≤ z := by
    unfold size; split
    · exact ⟨OrderedFieldFacts.le_refl, by constructive_linarith⟩
    · exact ⟨by constructive_linarith, by constructive_linarith⟩
  have hP0 : 0 ≤ (z * z) ^ k * (2 * (k : α) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak hw hd0
  have hP : 0 ≤ 2 * ((z * z) ^ k * (2 * (k : α) + 1)⁻¹) := by constructive_linarith
  have a : z * (2 * ((z * z) ^ k * (2 * (k : α) + 1)⁻¹)) ≤ size z * (2 * ((z * z) ^ k * (2 * (k : α) + 1)⁻¹)) :=
    yield_product_monotone_in_one_input .weak .first hz.1 hP
  have b : -size z * (2 * ((z * z) ^ k * (2 * (k : α) + 1)⁻¹)) ≤ z * (2 * ((z * z) ^ k * (2 * (k : α) + 1)⁻¹)) :=
    yield_product_monotone_in_one_input .weak .first hz.2 hP
  have c : 2 * size z * (z * z) ^ k * (2 * (k : α) + 1)⁻¹ ≤ 2 * size z * (z * z) ^ k * 1 :=
    yield_product_monotone_in_one_input .weak .second hd1 hA
  have d : 0 ≤ 2 * size z * (z * z) ^ k * (2 * (k : α) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak hA hd0
  unfold atTerm
  constructor <;> constructive_linarith

/-- For 0 ≤ r ≤ 1, rⁿ · (1 + n(1 − r)) ≤ 1 (Bernoulli's inequality turned round), so rⁿ goes to 0 when r < 1. -/
theorem pow_mul_le_one {r : α} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∀ n : Nat, r ^ n * (1 + (n : α) * (1 - r)) ≤ 1
  | 0 => by
    rw [OrderedFieldFacts.pow_zero, Semiring.natCast_zero]
    have := OrderedFieldFacts.zero_lt_one (α := α)
    constructive_linarith
  | n + 1 => by
    have ih := pow_mul_le_one h0 h1 n
    have hp : 0 ≤ r ^ n := OrderedFieldFacts.pow_nonneg h0
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    have hq : 0 ≤ r ^ n * ((1 - r) * (1 - r)) * ((n : α) + 1) :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hp
        (OrderedFieldFacts.mul_self_nonneg (1 - r))) (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    rw [view_as_power_with_one_factor_split_off, Semiring.natCast_succ]
    have e : r ^ n * r * (1 + ((n : α) + 1) * (1 - r)) =
        r ^ n * (1 + (n : α) * (1 - r)) - r ^ n * ((1 - r) * (1 - r)) * ((n : α) + 1) := by constructive_ring
    rw [e]; constructive_linarith

/-- The sum is a sum over 0, …, n − 1 (page 0.3.1). -/
theorem atSum_eq_rsum (z : α) (n : Nat) : atSum z n = CircleOp.E.rsum (atTerm z) n :=
  CircleOp.E.eq_rsum (atSum z) _ rfl (fun _ => rfl) n

theorem atSum_zero (n : Nat) : atSum (0 : α) n = 0 := by
  rw [atSum_eq_rsum, CircleOp.E.rsum_congr n fun k _ => show atTerm (0 : α) k = 0 by unfold atTerm; constructive_ring, CircleOp.E.rsum_zero]

theorem atTerm_neg (z : α) (k : Nat) : atTerm (-z) k = -atTerm z k := by
  unfold atTerm; rw [show -z * -z = z * z by constructive_ring]; constructive_ring

theorem atSum_neg (z : α) (n : Nat) : atSum (-z) n = -atSum z n := by
  rw [atSum_eq_rsum, atSum_eq_rsum,
    CircleOp.E.map_rsum (fun a : α => -a) (by constructive_ring) (fun a b => by constructive_ring)]
  exact CircleOp.E.rsum_congr n fun k _ => atTerm_neg z k

theorem size_neg (z : α) : size (-z) = size z := by
  unfold size; split <;> split
  · constructive_linarith
  · constructive_ring
  · constructive_ring
  · rename_i h1 h2
    have := (OrderedFieldFacts.le_total : (0 : α) ≤ z ∨ z ≤ 0)
    exact absurd (this.resolve_left h2) (fun h => h1 (by constructive_linarith))

theorem tail_neg (z : α) (n : Nat) : tail (-z) n = tail z n := by
  unfold tail; rw [size_neg, show -z * -z = z * z by constructive_ring]

/-- z for 1/y is −z for y. -/
theorem zOf_inv {y : α} (hy : 0 < y) : zOf y⁻¹ = -zOf y := by
  have h1 : y * y⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hy)
  obtain ⟨hy1, h2⟩ := OrderedFieldFacts.add_one_pos_and_mul_inv hy
  have hyi : 0 < y⁻¹ := yield_inverse_keeps_sign_above_zero .strict hy
  obtain ⟨hyi1, h3⟩ := OrderedFieldFacts.add_one_pos_and_mul_inv hyi
  -- (1/y + 1) = (y + 1)/y, so its inverse is y/(y + 1)
  have h4 : (y⁻¹ + 1)⁻¹ = y * (y + 1)⁻¹ := by
    have hp : (y⁻¹ + 1) * (y * (y + 1)⁻¹) = 1 := by
      have e : (y⁻¹ + 1) * (y * (y + 1)⁻¹) = (y * y⁻¹) * (y + 1)⁻¹ + y * (y + 1)⁻¹ := by constructive_ring
      rw [e, h1]
      have e2 : 1 * (y + 1)⁻¹ + y * (y + 1)⁻¹ = (y + 1) * (y + 1)⁻¹ := by constructive_ring
      rw [e2, h2]
    have h5 : (y⁻¹ + 1)⁻¹ * (y⁻¹ + 1) = 1 :=
      yield_equal_one_from_product_with_inverse .first _ (OrderedFieldFacts.ne_of_gt hyi1)
    have e : (y⁻¹ + 1)⁻¹ = (y⁻¹ + 1)⁻¹ * ((y⁻¹ + 1) * (y * (y + 1)⁻¹)) := by
      rw [hp, OrderedFieldFacts.mul_one]
    rw [e, ← OrderedFieldFacts.mul_assoc, h5, OrderedFieldFacts.one_mul]
  unfold zOf; rw [h4]
  have e : (y⁻¹ - 1) * (y * (y + 1)⁻¹) = (y * y⁻¹) * (y + 1)⁻¹ - y * (y + 1)⁻¹ := by constructive_ring
  rw [e, h1]; constructive_ring

end LogAll

open LogAll in
/-- **log y** for every y > 0 (in any ordered field with whole numbers unbounded), by one series:
    log y = 2(z + z³/3 + z⁵/5 + …) with z = (y − 1)/(y + 1). The cuts are the partial sums ∓ the geometric bound on
    the rest. -/
def log (y : α) (hy : 0 < y) : Bracket α where
  lo n := atSum (zOf y) n - tail (zOf y) n
  hi n := atSum (zOf y) n + tail (zOf y) n
  lo_le_hi n := by have := tail_nonneg (one_sub_sq_zOf hy) n; constructive_linarith
  lo_up n := by
    have hs := tail_step (one_sub_sq_zOf hy) n
    have hb := (atTerm_bound (zOf y) n).1
    show _ ≤ atSum (zOf y) n + atTerm (zOf y) n - tail (zOf y) (n + 1)
    constructive_linarith
  hi_down n := by
    have hs := tail_step (one_sub_sq_zOf hy) n
    have hb := (atTerm_bound (zOf y) n).2
    show atSum (zOf y) n + atTerm (zOf y) n + tail (zOf y) (n + 1) ≤ _
    constructive_linarith
  narrows ε hε := by
    let z := zOf y
    have hD := one_sub_sq_zOf hy
    have hr0 := OrderedFieldFacts.mul_self_nonneg z
    have hs := size_nonneg z
    let A := 4 * size z * (1 - z * z)⁻¹
    have hA : 0 ≤ A := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ 4 * size z by constructive_linarith)
      (yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD))
    have hden : 0 < (1 - z * z) * ε := yield_product_keeps_sign_above_zero .strict hD hε
    let n := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (A * ((1 - z * z) * ε)⁻¹)
    have hn : A * ((1 - z * z) * ε)⁻¹ ≤ (n : α) := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _
    have hnA : A ≤ (n : α) * ((1 - z * z) * ε) := by
      have h : A * ((1 - z * z) * ε)⁻¹ * ((1 - z * z) * ε) ≤ (n : α) * ((1 - z * z) * ε) :=
        yield_product_monotone_in_one_input .weak .first hn (yield_weak_bound_from_strict_bound hden)
      have hm : ((1 - z * z) * ε)⁻¹ * ((1 - z * z) * ε) = 1 :=
        yield_equal_one_from_product_with_inverse .first _ (OrderedFieldFacts.ne_of_gt hden)
      rw [OrderedFieldFacts.mul_assoc, hm, OrderedFieldFacts.mul_one] at h; exact h
    have hb := pow_mul_le_one hr0 (show z * z ≤ 1 by constructive_linarith) n
    have hp : 0 ≤ (z * z) ^ n := OrderedFieldFacts.pow_nonneg hr0
    have hk : (z * z) ^ n * A ≤ (z * z) ^ n * ((n : α) * ((1 - z * z) * ε)) :=
      yield_product_monotone_in_one_input .weak .second hnA hp
    refine ⟨n, ?_⟩
    show atSum z n + tail z n - (atSum z n - tail z n) ≤ ε
    have e : atSum z n + tail z n - (atSum z n - tail z n) = (z * z) ^ n * A := by
      show atSum z n + 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹ - (atSum z n - 2 * size z * (z * z) ^ n * (1 - z * z)⁻¹) =
        (z * z) ^ n * (4 * size z * (1 - z * z)⁻¹)
      constructive_ring
    rw [e]
    have hn0 := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    have hnz : 0 ≤ (z * z) ^ n * ((n : α) * (1 - z * z)) :=
      yield_product_keeps_sign_above_zero .weak hp
        (yield_product_keeps_sign_above_zero .weak hn0 (yield_weak_bound_from_strict_bound hD))
    have h1 : (z * z) ^ n * ((n : α) * (1 - z * z)) ≤ 1 := by
      have e2 : (z * z) ^ n * (1 + (n : α) * (1 - z * z)) = (z * z) ^ n + (z * z) ^ n * ((n : α) * (1 - z * z)) := by
        constructive_ring
      rw [e2] at hb; constructive_linarith
    have h2 : (z * z) ^ n * ((n : α) * (1 - z * z)) * ε ≤ 1 * ε :=
      yield_product_monotone_in_one_input .weak .first h1 (yield_weak_bound_from_strict_bound hε)
    have e3 : (z * z) ^ n * ((n : α) * ((1 - z * z) * ε)) = (z * z) ^ n * ((n : α) * (1 - z * z)) * ε := by
      constructive_ring
    rw [e3] at hk
    constructive_linarith

namespace LogAll


theorem log_lo (y : α) (hy : 0 < y) (n : Nat) : (log y hy).lo n = atSum (zOf y) n - tail (zOf y) n := rfl
theorem log_hi (y : α) (hy : 0 < y) (n : Nat) : (log y hy).hi n = atSum (zOf y) n + tail (zOf y) n := rfl

/-- The cuts of log (1/y) are those of −log y. -/
theorem log_inv_lo (y : α) (hy : 0 < y) (n : Nat) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n = -(log y hy).hi n := by
  rw [log_lo, log_hi, zOf_inv hy, atSum_neg, tail_neg]; constructive_ring

theorem log_inv_hi (y : α) (hy : 0 < y) (n : Nat) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).hi n = -(log y hy).lo n := by
  rw [log_lo, log_hi, zOf_inv hy, atSum_neg, tail_neg]; constructive_ring

/-- 2z/(1 − z²) ≤ y − 1 and 2z ≤ y − 1, for every y > 0. -/
theorem two_z_bounds {y : α} (hy : 0 < y) :
    2 * zOf y * (1 - zOf y * zOf y)⁻¹ ≤ y - 1 ∧ 2 * zOf y ≤ y - 1 := by
  obtain ⟨hy1, hu⟩ := OrderedFieldFacts.add_one_pos_and_mul_inv hy
  have hupos : 0 < (y + 1)⁻¹ := yield_inverse_keeps_sign_above_zero .strict hy1
  have hD := one_sub_sq_zOf hy
  have sq := OrderedFieldFacts.mul_self_nonneg ((y - 1) * (y + 1)⁻¹)
  have e1 : (y - 1) * (1 - zOf y * zOf y) - 2 * zOf y = 2 * (((y - 1) * (y + 1)⁻¹) * ((y - 1) * (y + 1)⁻¹)) :=
    Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-((y - 1) * (1 + (y - 1) * (y + 1)⁻¹))) hu
      (by unfold zOf; constructive_ring)
  have e2 : (y - 1) - 2 * zOf y = (y - 1) * (y - 1) * (y + 1)⁻¹ :=
    Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (1 - y) hu (by unfold zOf; constructive_ring)
  have sq2 : 0 ≤ (y - 1) * (y - 1) * (y + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak
    (OrderedFieldFacts.mul_self_nonneg (y - 1)) (yield_weak_bound_from_strict_bound hupos)
  refine ⟨?_, by constructive_linarith⟩
  have h : 2 * zOf y ≤ (y - 1) * (1 - zOf y * zOf y) := by constructive_linarith
  have hi := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict hD)
  have h' : 2 * zOf y * (1 - zOf y * zOf y)⁻¹ ≤ (y - 1) * (1 - zOf y * zOf y) * (1 - zOf y * zOf y)⁻¹ :=
    yield_product_monotone_in_one_input .weak .first h hi
  have hm : (1 - zOf y * zOf y) * (1 - zOf y * zOf y)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hD)
  rw [OrderedFieldFacts.mul_assoc (y - 1), hm, OrderedFieldFacts.mul_one] at h'; exact h'

/-- With every term at or below 0, the sum of n + 1 terms is at most the first. -/
theorem atSum_le_first {z : α} (hz : z ≤ 0) : ∀ n, atSum z (n + 1) ≤ atTerm z 0 := fun n =>
  CircleOp.E.le_of_start_le_of_steps_le (fun n => atSum z (n + 1)) (fun _ => atTerm z 0) n
    (by show (0 : α) + atTerm z 0 ≤ atTerm z 0; constructive_linarith) fun n _ => by
    have : atTerm z (n + 1) ≤ 0 := by
      unfold atTerm
      have hw : 0 ≤ (z * z) ^ (n + 1) := OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.mul_self_nonneg z)
      have hd := (odd_inv_le_one (α := α) (n + 1)).1
      have h : 0 ≤ (z * z) ^ (n + 1) * (2 * ((n + 1 : Nat) : α) + 1)⁻¹ * -(2 * z) :=
        yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hw hd)
          (show (0 : α) ≤ -(2 * z) by constructive_linarith)
      have e : 2 * z * (z * z) ^ (n + 1) * (2 * ((n + 1 : Nat) : α) + 1)⁻¹ =
          -((z * z) ^ (n + 1) * (2 * ((n + 1 : Nat) : α) + 1)⁻¹ * -(2 * z)) := by constructive_ring
      rw [e]; constructive_linarith
    show atSum z (n + 1) + atTerm z (n + 1) - atSum z (n + 1) ≤ atTerm z 0 - atTerm z 0
    constructive_linarith

end LogAll

open LogAll in
/-- **log y ≤ y − 1** for every y > 0, by **yield upper bound of limit by every lower bracket end**. Above y = 1 every cut is under the
    whole geometric bound 2z/(1 − z²); below y = 1 every term is negative, so every cut is under the first, 2z. -/
theorem log_le_sub_one (y : α) (hy : 0 < y) : log y hy ≤ ofRat (y - 1) := by
  apply yield_upper_bound_of_limit_by_every_lower_bracket_end
  intro n
  obtain ⟨b1, b2⟩ := two_z_bounds hy
  have hD := one_sub_sq_zOf hy
  by_cases hz : 0 ≤ zOf y
  · have h1 := (log y hy).lo_le_hi n
    have h2 := (log y hy).hi_anti (Nat.zero_le n)
    rw [log_hi, log_hi] at h2
    have h0 : atSum (zOf y) 0 + tail (zOf y) 0 = 2 * zOf y * (1 - zOf y * zOf y)⁻¹ := by
      have hs : size (zOf y) = zOf y := by simp only [size, hz, ↓reduceIte]
      show 0 + 2 * size (zOf y) * (zOf y * zOf y) ^ 0 * (1 - zOf y * zOf y)⁻¹ = _
      rw [hs, OrderedFieldFacts.pow_zero]; constructive_ring
    rw [log_lo, log_hi] at h1
    rw [log_lo]
    constructive_linarith
  · have h1 := (log y hy).lo_up n
    have ht := tail_nonneg hD (n + 1)
    have hs := atSum_le_first (show zOf y ≤ 0 by
      have := (OrderedFieldFacts.le_total : (0 : α) ≤ zOf y ∨ zOf y ≤ 0)
      exact this.resolve_left hz) n
    have h0 : atTerm (zOf y) 0 = 2 * zOf y := by
      show 2 * zOf y * (zOf y * zOf y) ^ 0 * (2 * ((0 : Nat) : α) + 1)⁻¹ = 2 * zOf y
      rw [OrderedFieldFacts.pow_zero, Semiring.natCast_zero,
        show 2 * (0 : α) + 1 = 1 by constructive_ring, OrderedFieldFacts.inv_one]
      constructive_ring
    rw [log_lo, log_lo] at h1
    rw [log_lo]
    constructive_linarith

open LogAll in
/-- **1 − 1/y ≤ log y** for every y > 0: the bound above for 1/y, turned over. -/
theorem one_sub_inv_le_log (y : α) (hy : 0 < y) :
    ofRat (1 - y⁻¹) ≤ log y hy := by
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h := log_le_sub_one y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy) n
  have e := log_inv_lo y hy n
  change (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n ≤ y⁻¹ - 1 at h
  constructive_linarith

open LogAll in
/-- **log 1 = 0**: z = 0, so every cut is 0. -/
theorem log_one_equal_zero :
    (log (1 : α) OrderedFieldFacts.zero_lt_one : BracketConstructiveReal α) = 0 := by
  apply BracketConstructiveReal.sound
  rw [equal_ofRat_iff]
  intro n
  have hz : zOf (1 : α) = 0 := by
    show (1 - 1) * (1 + 1)⁻¹ = (0 : α)
    rw [show (1 : α) - 1 = 0 by constructive_ring, OrderedFieldFacts.zero_mul]
  have ht : tail (0 : α) n = 0 := by
    have hs : size (0 : α) = 0 := by simp only [size, OrderedFieldFacts.le_refl, ↓reduceIte]
    unfold tail; rw [hs]; constructive_ring
  constructor
  · show atSum (zOf 1) n - tail (zOf 1) n ≤ (0 : α)
    rw [hz, atSum_zero, ht]; constructive_linarith
  · show (0 : α) ≤ atSum (zOf 1) n + tail (zOf 1) n
    rw [hz, atSum_zero, ht]; constructive_linarith

open LogAll in
/-- **log (1/y) = −log y**: the two brackets have the same cuts. -/
theorem log_inv_equal_neg (y : α) (hy : 0 < y) :
    (log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy) : BracketConstructiveReal α) =
      -(log y hy : BracketConstructiveReal α) := by
  apply BracketConstructiveReal.sound
  apply yield_equal_by_shared_point_at_every_step
  intro n
  refine ⟨(log y⁻¹ (yield_inverse_keeps_sign_above_zero .strict hy)).lo n, holds_lo _ n, ?_⟩
  rw [log_inv_lo]
  exact ⟨OrderedFieldFacts.le_refl, by
    have := (log y hy).lo_le_hi n; show -(log y hy).hi n ≤ -(log y hy).lo n; constructive_linarith⟩

end Generic

/-- log 2 to four places: 0.6931 ≤ log 2 ≤ 0.6932 (log 2 = 0.693147…). -/
theorem log_two_four_places : ofRat (6931 / 10000 : Fraction) ≤ log (2 : Fraction) (by decide) ∧ log (2 : Fraction) (by decide) ≤ ofRat (6932 / 10000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (6931 / 10000 : Fraction) ≤ (log (2 : Fraction) (by decide)).lo 6 := by
      show (6931 / 10000 : Fraction) ≤ LogAll.atSum (LogAll.zOf 2) 6 - LogAll.tail (LogAll.zOf 2) 6
      decide +kernel
    exact OrderedFieldFacts.le_trans hs ((log (2 : Fraction) (by decide)).lo_le_hi_any 6 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (log (2 : Fraction) (by decide)).hi 6 ≤ (6932 / 10000 : Fraction) := by
      show LogAll.atSum (LogAll.zOf 2) 6 + LogAll.tail (LogAll.zOf 2) 6 ≤ (6932 / 10000 : Fraction)
      decide +kernel
    exact OrderedFieldFacts.le_trans ((log (2 : Fraction) (by decide)).lo_le_hi_any m 6) hu

/-- Past 2 by far: log 10 to four places, 2.3025 ≤ log 10 ≤ 2.3026 (log 10 = 2.302585…). -/
theorem log_ten_four_places :
    ofRat (23025 / 10000 : Fraction) ≤ log (10 : Fraction) (by decide) ∧ log (10 : Fraction) (by decide) ≤ ofRat (23026 / 10000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (23025 / 10000 : Fraction) ≤ (log (10 : Fraction) (by decide)).lo 34 := by
      show (23025 / 10000 : Fraction) ≤ LogAll.atSum (LogAll.zOf 10) 34 - LogAll.tail (LogAll.zOf 10) 34
      decide +kernel
    exact OrderedFieldFacts.le_trans hs ((log (10 : Fraction) (by decide)).lo_le_hi_any 34 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (log (10 : Fraction) (by decide)).hi 34 ≤ (23026 / 10000 : Fraction) := by
      show LogAll.atSum (LogAll.zOf 10) 34 + LogAll.tail (LogAll.zOf 10) 34 ≤ (23026 / 10000 : Fraction)
      decide +kernel
    exact OrderedFieldFacts.le_trans ((log (10 : Fraction) (by decide)).lo_le_hi_any m 34) hu

end Moves.Limits
