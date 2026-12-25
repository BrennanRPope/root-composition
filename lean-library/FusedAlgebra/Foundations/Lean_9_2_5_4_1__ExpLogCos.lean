/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos: exp, log and cos as numbers (tree 9.2.5.4.1)

  Brennan, Dec 12, 2026 (relayed): "Go on to exp, log, cos". Page 9.2.5.4 made a number out of shrinking brackets of
  fractions. This file builds three functions that way, at any fraction where the series is known to close:
  * **exp x** for every fraction x. For x ≥ 0 the terms xᵏ/k! are all positive: past the step where k + 1 ≥ 2x each
    term is at most half the one before, so the rest of the sum is at most twice the next term. That gives the upper
    cut. For x < 0 the series alternates and is handled like cos.
  * **log(1 + x)** for 0 ≤ x ≤ 1: x − x²/2 + x³/3 − …, an alternating series whose terms shrink to 0.
  * **cos t** for every fraction t: 1 − t²/2! + t⁴/4! − …. The terms only start shrinking once (2k + 1)(2k + 2) passes
    t², so the first 2K terms are added exactly and the brackets start from there.

  **One shared piece.** An alternating sum of terms that are not negative, never grow and shrink to 0 closes between
  its even cuts (from below) and its odd cuts (from above): that is Leibniz's estimate, already proved on page
  9.2.5.3.14 as `yield_alternating_sum_between_zero_and_first_term` / `altSum_bracket`. `ofAlternating` turns it into a
  number. Terms that halve from some step on shrink to 0 (`halving_to_zero`).

  **The moves used.** No new moves: every bound below is **yield upper bound of limit by every lower bracket end** or **yield floor of
  limit by every upper bracket end** (page 9.2.5.4) applied to cuts that Leibniz's estimate or a plain sum bounds.

  Known math: the Taylor series of exp, log(1 + x) and cos, the ratio test, Leibniz's alternating series estimate.
  Mathlib: `Real.exp`, `Real.log`, `Real.cos`, `Real.add_one_le_exp`, `Real.log_le_sub_one_of_pos`,
  `Real.cos_bound`. Ours: each function as brackets of fractions in core Lean, with no real-number type underneath.
  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4__Limits
import FusedAlgebra.Foundations.Lean_9_2_5_3_14__GolfAlternating
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits

open Bracket Moves.ProofGolf.Alternating

/-! ## Shared pieces -/

section RingSigns
variable {α : Type} [Lean.Grind.CommRing α]

/-- Signs alternate: (−1)^(2n) = 1. A ring fact, so it holds in any commutative ring, the fractions included. -/
theorem neg_one_pow_even : ∀ n : Nat, ((-1 : α)) ^ (2 * n) = 1
  | 0 => Lean.Grind.Semiring.pow_zero _
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by rw [Nat.mul_succ], view_as_power_with_one_factor_split_off,
      view_as_power_with_one_factor_split_off, neg_one_pow_even n]; constructive_ring

/-- Signs alternate: (−1)^(2n+1) = −1. -/
theorem neg_one_pow_odd (n : Nat) : ((-1 : α)) ^ (2 * n + 1) = -1 := by
  rw [view_as_power_with_one_factor_split_off, neg_one_pow_even n]; constructive_ring

end RingSigns

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Terms that never grow are smaller further on. -/
theorem antitone_of_step (a : Nat → α) (hdec : ∀ i, a (i + 1) ≤ a i) {n m : Nat} (h : n ≤ m) : a m ≤ a n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact OrderedFieldFacts.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact OrderedFieldFacts.le_trans (hdec m) (ih (by constructive_linarith))
    · have : n = m + 1 := by constructive_linarith
      subst this; exact OrderedFieldFacts.le_refl

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE


/-- Halving terms: after j steps a term is at most the first over 2ʲ. -/
theorem halving_pow (b : Nat → α) (hhalf : ∀ j, b (j + 1) * 2 ≤ b j) : ∀ j, b j * 2 ^ j ≤ b 0
  | 0 => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.mul_one]; exact OrderedFieldFacts.le_refl
  | j + 1 => by
    have ih := halving_pow b hhalf j
    have hp : (0 : α) ≤ 2 ^ j := OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.ofNat_nonneg 2)
    have h1 : b (j + 1) * 2 * 2 ^ j ≤ b j * 2 ^ j := yield_product_monotone_in_one_input .weak .first (hhalf j) hp
    have h2 : b (j + 1) * 2 ^ (j + 1) = b (j + 1) * 2 * 2 ^ j := by
      rw [OrderedFieldFacts.pow_succ]; constructive_ring
    rw [h2]; exact OrderedFieldFacts.le_trans h1 ih

/-- Terms that halve at every step get as small as you like. -/
theorem halving_to_zero (b : Nat → α) (hhalf : ∀ j, b (j + 1) * 2 ≤ b j) :
    ∀ ε : α, 0 < ε → ∃ n, b n ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (b 0 / ε)
  refine ⟨N, ?_⟩
  have hpow := halving_pow b hhalf N
  have hlt : ((N : Nat) : α) ≤ ((2 ^ N : Nat) : α) :=
    OrderedFieldFacts.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hcast : ((2 ^ N : Nat) : α) = (2 : α) ^ N := by
    rw [OrderedFieldFacts.natCast_pow, ← Semiring.ofNat_eq_natCast]
  have h2pos : (0 : α) < 2 ^ N := OrderedFieldFacts.pow_pos (OrderedFieldFacts.ofNat_pos 1)
  rw [hcast] at hlt
  have hb0 : b 0 / ε * ε = b 0 := OrderedFieldFacts.div_mul_cancel (by constructive_linarith)
  have hle : b 0 / ε ≤ 2 ^ N := OrderedFieldFacts.le_trans hN hlt
  have h3 : b 0 / ε * ε ≤ 2 ^ N * ε :=
    yield_product_monotone_in_one_input .weak .first hle (yield_weak_bound_from_strict_bound hε)
  have hfin : b N * 2 ^ N ≤ ε * 2 ^ N := by constructive_linarith
  exact OrderedFieldFacts.le_of_mul_le_mul_right hfin h2pos

/-- Shift a number by a fraction. -/
def addRat (c : α) (x : Bracket α) : Bracket α where
  lo n := x.lo n + c
  hi n := x.hi n + c
  lo_le_hi n := by have := x.lo_le_hi n; constructive_linarith
  lo_up n := by have := x.lo_up n; constructive_linarith
  hi_down n := by have := x.hi_down n; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, hn⟩ := x.narrows ε hε
    exact ⟨n, by constructive_linarith⟩

/-- The alternating sum a 0 − a 1 + a 2 − … of terms that are not negative, never grow and shrink to 0, as a number:
    the even cuts climb to it, the odd cuts come down to it, and the gap at step n is a (2n). -/
def ofAlternating (a : Nat → α) (hpos : ∀ i, 0 ≤ a i) (hdec : ∀ i, a (i + 1) ≤ a i)
    (hzero : ∀ ε : α, 0 < ε → ∃ n, a n ≤ ε) : Bracket α where
  lo n := altSum a (2 * n)
  hi n := altSum a (2 * n + 1)
  lo_le_hi n := by
    have h := (altSum_bracket (2 * n) 1 a hpos hdec).1
    rw [neg_one_pow_even] at h; constructive_linarith
  lo_up n := by
    have h := (altSum_bracket (2 * n) 2 a hpos hdec).1
    rw [neg_one_pow_even, show 2 * n + 2 = 2 * (n + 1) by constructive_linarith] at h; constructive_linarith
  hi_down n := by
    have h := (altSum_bracket (2 * n + 1) 2 a hpos hdec).1
    rw [neg_one_pow_odd, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by constructive_linarith] at h; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, hn⟩ := hzero ε hε
    refine ⟨n, ?_⟩
    have h := (altSum_bracket (2 * n) 1 a hpos hdec).2
    rw [neg_one_pow_even] at h
    have := antitone_of_step a hdec (show n ≤ 2 * n by constructive_linarith)
    constructive_linarith

/-- An alternating sum whose terms are not negative and halve from step 2K on: the first 2K terms are added exactly
    and the brackets start there. -/
def ofAlternatingFrom (a : Nat → α) (K : Nat) (hpos : ∀ i, 0 ≤ a (2 * K + i))
    (hhalf : ∀ i, a (2 * K + (i + 1)) * 2 ≤ a (2 * K + i)) : Bracket α :=
  addRat (altSum a (2 * K))
    (ofAlternating (fun i => a (2 * K + i)) hpos (fun i => by have := hhalf i; have := hpos (i + 1); constructive_linarith)
      (halving_to_zero (fun i => a (2 * K + i)) hhalf))

theorem ofAlternatingFrom_lo (a : Nat → α) (K : Nat) hpos hhalf (n : Nat) :
    (ofAlternatingFrom a K hpos hhalf).lo n = altSum a (2 * K + 2 * n) := by
  have h := altSum_cut (2 * K) (2 * n) a
  rw [neg_one_pow_even] at h
  simp only [ofAlternatingFrom, addRat, ofAlternating]
  constructive_linarith

theorem ofAlternatingFrom_hi (a : Nat → α) (K : Nat) hpos hhalf (n : Nat) :
    (ofAlternatingFrom a K hpos hhalf).hi n = altSum a (2 * K + (2 * n + 1)) := by
  have h := altSum_cut (2 * K) (2 * n + 1) a
  rw [neg_one_pow_even] at h
  simp only [ofAlternatingFrom, addRat, ofAlternating]
  constructive_linarith

/-- The ratio step: if 0 ≤ t, 0 ≤ r and r·2 ≤ 1, then (t·r)·2 ≤ t. -/
theorem half_step {t r : α} (ht : 0 ≤ t) (hr : r * 2 ≤ 1) : t * r * 2 ≤ t := by
  have h : t * (r * 2) ≤ t * 1 := yield_product_monotone_in_one_input .weak .second hr ht
  constructive_linarith

/-- 1/d is not negative when d is positive. -/
theorem inv_nonneg_of_pos {d : α} (h : 0 < d) : 0 ≤ d⁻¹ := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict h)

/-- y · (1/d) · 2 ≤ 1 when 2y ≤ d and d is positive. -/
theorem ratio_le_half {y d : α} (hd : 0 < d) (h : 2 * y ≤ d) : y * d⁻¹ * 2 ≤ 1 := by
  have hw := inv_nonneg_of_pos hd
  have hdw : d * d⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by constructive_linarith)
  have h1 : 2 * y * d⁻¹ ≤ d * d⁻¹ := yield_product_monotone_in_one_input .weak .first h hw
  constructive_linarith

end Generic


/-! ## exp -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE


/-- The k-th term xᵏ/k!, built step by step: x⁰/0! = 1 and each next term is the last times x/(k + 1). -/
def expTerm (x : α) : Nat → α
  | 0 => 1
  | k + 1 => expTerm x k * (x * ((k : α) + 1)⁻¹)

/-- The sum of the first m terms. -/
def expSum (x : α) : Nat → α
  | 0 => 0
  | m + 1 => expSum x m + expTerm x m

/-- Where the terms start halving: a whole number at least 2|x| + 2. -/
def expStart (x : α) : Nat := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (2 * x) + 2

theorem two_mul_le_expStart (x : α) : 2 * x ≤ (expStart x : α) := by
  have h := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove (2 * x)
  have h2 := OrderedFieldFacts.ofNat_nonneg (α := α) 2
  show 2 * x ≤ ((OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (2 * x) + 2 : Nat) : α)
  rw [OrderedFieldFacts.natCast_add, ← Semiring.ofNat_eq_natCast (n := 2)]
  constructive_linarith

/-- The k-th term is a product of k factors, x/1 · x/2 ⋯ x/k. -/
theorem expTerm_eq_prodL (x : α) (k : Nat) : expTerm x k = CircleOp.prodL ((List.range k).map fun i : Nat => x * ((i : α) + 1)⁻¹) :=
  Moves.running_product_eq_prodL (expTerm x) _ rfl (fun _ => rfl) k

/-- **A factor in x comes out of the k-th term as its k-th power**: (c·x)ᵏ/k! = (cᵏ/k!)·xᵏ. The products are taken factor by
    factor. Settings: x = −1 is the sign rule, c = 1 reads the term as a power over a factorial. -/
theorem expTerm_of_product (c x : α) (k : Nat) : expTerm (c * x) k = expTerm c k * x ^ k := by
  have powers : x ^ k = CircleOp.prodL ((List.range k).map fun _ => x) := by
    rw [List.map_const', List.length_range, Moves.prodL_replicate]
  rw [expTerm_eq_prodL, expTerm_eq_prodL, powers, ← Moves.prodL_map_mul]
  exact congrArg CircleOp.prodL (List.map_congr_left fun i _ => by constructive_ring)

theorem expTerm_nonneg {x : α} (hx : 0 ≤ x) : ∀ k, 0 ≤ expTerm x k := fun k => by
  rw [expTerm_eq_prodL]
  refine Moves.prodL_property (fun a : α => 0 ≤ a) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (fun _ _ => OrderedFieldFacts.mul_nonneg) _ fun y hy => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  exact yield_product_keeps_sign_above_zero .weak hx (inv_nonneg_of_pos (by constructive_linarith))

/-- Past the start, each term is at most half the one before. -/
theorem expTerm_half {x : α} (hx : 0 ≤ x) {k : Nat} (hk : expStart x ≤ k) :
    expTerm x (k + 1) * 2 ≤ expTerm x k := by
  have hkpos : (0 : α) < (k : α) + 1 := by
    have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
  have hM := two_mul_le_expStart x
  have hkM : ((expStart x : Nat) : α) ≤ (k : α) := OrderedFieldFacts.natCast_le_natCast.mpr hk
  simp only [expTerm]
  exact half_step (expTerm_nonneg hx k) (ratio_le_half hkpos (by constructive_linarith))

theorem expSum_mono {x : α} (hx : 0 ≤ x) {n m : Nat} (h : n ≤ m) : expSum x n ≤ expSum x m := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact OrderedFieldFacts.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · have := expTerm_nonneg hx m
      simp only [expSum]; have := ih (by constructive_linarith); constructive_linarith
    · have : n = m + 1 := by constructive_linarith
      subst this; exact OrderedFieldFacts.le_refl

/-- exp x for x ≥ 0: lower cuts are the partial sums, upper cuts add twice the next term (the rest halves). -/
def expOfNonneg (x : α) (hx : 0 ≤ x) : Bracket α where
  lo n := expSum x (n + expStart x)
  hi n := expSum x (n + expStart x) + 2 * expTerm x (n + expStart x)
  lo_le_hi n := by have := expTerm_nonneg hx (n + expStart x); constructive_linarith
  lo_up n := by
    have := expTerm_nonneg hx (n + expStart x)
    show expSum x (n + expStart x) ≤ expSum x (n + 1 + expStart x)
    rw [show n + 1 + expStart x = (n + expStart x) + 1 by constructive_linarith, expSum]; constructive_linarith
  hi_down n := by
    have := expTerm_half hx (show expStart x ≤ n + expStart x by constructive_linarith)
    show expSum x (n + 1 + expStart x) + 2 * expTerm x (n + 1 + expStart x) ≤ _
    rw [show n + 1 + expStart x = (n + expStart x) + 1 by constructive_linarith, expSum]; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => expTerm x (j + expStart x))
      (fun j => by
        have := expTerm_half hx (show expStart x ≤ j + expStart x by constructive_linarith)
        rw [show j + 1 + expStart x = (j + expStart x) + 1 by constructive_linarith]; exact this)
      (ε / 2) (by constructive_linarith)
    refine ⟨n, ?_⟩
    constructive_linarith

/-- exp of a number at or below 0: an alternating series in y = −x, with the first 2K terms added exactly. -/
def expOfNonpos (y : α) (hy : 0 ≤ y) : Bracket α :=
  ofAlternatingFrom (expTerm y) (expStart y) (fun i => expTerm_nonneg hy _)
    (fun i => by
      have := expTerm_half hy (show expStart y ≤ 2 * expStart y + i by constructive_linarith)
      rw [show 2 * expStart y + (i + 1) = (2 * expStart y + i) + 1 by constructive_linarith]; exact this)

/-- **exp x** for every fraction x. -/
def exp (x : α) : Bracket α :=
  if h : 0 ≤ x then expOfNonneg x h else expOfNonpos (-x) (by constructive_linarith)

/-- 1 + x ≤ eˣ for x ≥ 0, by **yield lower bound of limit by every upper bracket end**: every upper cut is at least the first two terms. -/
theorem one_add_le_exp (x : α) (hx : 0 ≤ x) : ofRat (1 + x) ≤ exp x := by
  simp only [exp, hx, ↓reduceDIte]
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h2 : expSum x 2 = 1 + x := by
    simp only [expSum, expTerm, Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one]
    constructive_ring
  have hm := expSum_mono hx (show 2 ≤ n + expStart x by simp only [expStart]; constructive_linarith)
  have := expTerm_nonneg hx (n + expStart x)
  show 1 + x ≤ expSum x (n + expStart x) + 2 * expTerm x (n + expStart x)
  constructive_linarith

end Generic


/-! Cached values (docs/CACHED-VALUES.md): computed once here, by the kernel, and cited by name after. -/
/-- Cached: exp 1's lower cut at step 8 (the series to 12 terms) is 13563139/4989600 = 2.71828182…. -/
theorem cached_exp_one_lower_cut_at_step_8 : expSum (1 : Fraction) (8 + expStart (1 : Fraction)) = 13563139 / 4989600 := by decide +kernel
/-- Cached: exp 1's upper cut at step 8 (lower cut plus twice the next term) is 651030673/239500800 = 2.71828183…. -/
theorem cached_exp_one_upper_cut_at_step_8 :
    expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction)) = 651030673 / 239500800 := by decide +kernel

/-- e to six places from the series: 2.718281 ≤ exp 1 ≤ 2.718282. -/
theorem exp_one_six_places : ofRat (2718281 / 1000000 : Fraction) ≤ exp (1 : Fraction) ∧ exp (1 : Fraction) ≤ ofRat (2718282 / 1000000 : Fraction) := by
  have he : exp (1 : Fraction) = expOfNonneg (1 : Fraction) (by decide) := by simp only [exp]; rfl
  rw [he]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (2718281 / 1000000 : Fraction) ≤ expSum (1 : Fraction) (8 + expStart (1 : Fraction)) := by
      rw [cached_exp_one_lower_cut_at_step_8]; decide +kernel
    exact OrderedFieldFacts.le_trans hs ((expOfNonneg (1 : Fraction) (by decide)).lo_le_hi_any 8 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction)) ≤ (2718282 / 1000000 : Fraction) := by
      rw [cached_exp_one_upper_cut_at_step_8]; decide +kernel
    exact OrderedFieldFacts.le_trans ((expOfNonneg (1 : Fraction) (by decide)).lo_le_hi_any m 8) hu

/-- 1/e to four places from the alternating series: 0.3678 ≤ exp (−1) ≤ 0.3679. -/
theorem exp_neg_one_four_places : ofRat (3678 / 10000 : Fraction) ≤ exp (-1 : Fraction) ∧ exp (-1 : Fraction) ≤ ofRat (3679 / 10000 : Fraction) := by
  have he : exp (-1 : Fraction) = expOfNonpos (1 : Fraction) (by decide) := by simp only [exp]; rfl
  rw [he]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (3678 / 10000 : Fraction) ≤ altSum (expTerm (1 : Fraction)) (2 * expStart (1 : Fraction) + 2 * 2) := by decide +kernel
    have := (expOfNonpos (1 : Fraction) (by decide)).lo_le_hi_any 2 m
    simp only [expOfNonpos] at this ⊢
    rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (expTerm (1 : Fraction)) (2 * expStart (1 : Fraction) + (2 * 2 + 1)) ≤ (3679 / 10000 : Fraction) := by decide +kernel
    have := (expOfNonpos (1 : Fraction) (by decide)).lo_le_hi_any m 2
    simp only [expOfNonpos] at this ⊢
    rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu

/-! ## log(1 + x) -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE


/-- The k-th size of log(1 + x): x^(k+1)/(k + 1). -/
def logTerm (x : α) (k : Nat) : α := x ^ (k + 1) * ((k : α) + 1)⁻¹

omit [OrderedFieldFacts.WholeNumbersUnbounded α] in
theorem pow_le_one_of_le_one {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by rw [OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_refl
  | n + 1 => by
    have ih := pow_le_one_of_le_one h0 h1 n
    have hp : 0 ≤ x ^ n := yield_product_keeps_sign_above_zero_power .weak h0
    have h2 : x ^ n * x ≤ x ^ n * 1 := yield_product_monotone_in_one_input .weak .second h1 hp
    rw [view_as_power_with_one_factor_split_off]; constructive_linarith

theorem logTerm_nonneg {x : α} (h0 : 0 ≤ x) (k : Nat) : 0 ≤ logTerm x k := by
  have hk : (0 : α) < (k : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
  exact yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero_power .weak h0) (inv_nonneg_of_pos hk)

theorem logTerm_step {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) : logTerm x (k + 1) ≤ logTerm x k := by
  have hk : (0 : α) < (k : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
  have hk2 : (0 : α) < ((k + 1 : Nat) : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k + 1); constructive_linarith
  have hinv : ((k + 1 : Nat) : α) + 1 ≥ (k : α) + 1 := by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_linarith
  have hw : (((k + 1 : Nat) : α) + 1)⁻¹ ≤ ((k : α) + 1)⁻¹ := by
    have := OrderedFieldFacts.one_div_le_one_div hk hinv
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul] at this
    exact this
  have hp : 0 ≤ x ^ (k + 1) := yield_product_keeps_sign_above_zero_power .weak h0
  have hpx : x ^ (k + 1 + 1) ≤ x ^ (k + 1) := by
    rw [view_as_power_with_one_factor_split_off (n := k + 1)]
    have h2 : x ^ (k + 1) * x ≤ x ^ (k + 1) * 1 := yield_product_monotone_in_one_input .weak .second h1 hp
    constructive_linarith
  have hw0 := inv_nonneg_of_pos hk2
  have a1 := yield_product_monotone_in_one_input .weak .first hpx hw0
  have a2 := yield_product_monotone_in_one_input .weak .second hw hp
  unfold logTerm
  exact OrderedFieldFacts.le_trans a1 a2

theorem logTerm_small {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ ε : α, 0 < ε → ∃ n, logTerm x n ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (1 / ε)
  refine ⟨N, ?_⟩
  have hk : (0 : α) < (N : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := N); constructive_linarith
  have hpos : 0 < 1 / ε := by rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul]; exact yield_inverse_keeps_sign_above_zero .strict hε
  have h1e : 1 / ε ≤ (N : α) + 1 := by constructive_linarith
  have hw : 1 / ((N : α) + 1) ≤ 1 / (1 / ε) := OrderedFieldFacts.one_div_le_one_div hpos h1e
  have h2 : 1 / (1 / ε) = ε := by
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul, OrderedFieldFacts.inv_inv]
  have hp := pow_le_one_of_le_one h0 h1 (N + 1)
  have hw0 := inv_nonneg_of_pos hk
  have h3 : x ^ (N + 1) * ((N : α) + 1)⁻¹ ≤ 1 * ((N : α) + 1)⁻¹ := yield_product_monotone_in_one_input .weak .first hp hw0
  unfold logTerm
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul] at hw
  constructive_linarith

/-- **log(1 + x)** for 0 ≤ x ≤ 1: x − x²/2 + x³/3 − …, closed between its even and odd cuts. -/
def logOnePlus (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Bracket α :=
  ofAlternating (logTerm x) (logTerm_nonneg h0) (logTerm_step h0 h1) (logTerm_small h0 h1)

/-- log(1 + x) ≤ x, by **yield upper bound of limit by every lower bracket end**: every lower cut is at most the first term
    (Leibniz's estimate). -/
theorem log_one_add_le (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) : logOnePlus x h0 h1 ≤ ofRat x := by
  apply yield_upper_bound_of_limit_by_every_lower_bracket_end
  intro n
  have h := (yield_alternating_sum_between_zero_and_first_term (2 * n) (logTerm x) (logTerm_nonneg h0)
    (logTerm_step h0 h1)).2
  have : logTerm x 0 = x := by
    simp only [logTerm, Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one,
      OrderedFieldFacts.pow_one, OrderedFieldFacts.mul_one]
  show altSum (logTerm x) (2 * n) ≤ x
  constructive_linarith

/-- x − x²/2 ≤ log(1 + x), by **yield lower bound of limit by every upper bracket end**: every upper cut is at least the cut after two
    terms. -/
theorem sub_half_sq_le_log_one_add (x : α) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ofRat (x - x * x / 2) ≤ logOnePlus x h0 h1 := by
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h := (logOnePlus x h0 h1).lo_le_hi_any 1 n
  have h2 : altSum (logTerm x) 2 = x - x * x / 2 := by
    have e1 : (((0 : Nat) : α) + 1)⁻¹ = 1 := by
      rw [Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one]
    have e2 : (((1 : Nat) : α) + 1)⁻¹ = 1 / 2 := by
      rw [Semiring.natCast_one, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, show (1 : α) + 1 = 2 by constructive_ring]
    simp only [altSum, logTerm, view_as_power_with_one_factor_split_off, OrderedFieldFacts.pow_zero, e1, e2]
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_linarith
  show x - x * x / 2 ≤ altSum (logTerm x) (2 * n + 1)
  have : (logOnePlus x h0 h1).lo 1 = altSum (logTerm x) 2 := rfl
  have : (logOnePlus x h0 h1).hi n = altSum (logTerm x) (2 * n + 1) := rfl
  constructive_linarith

end Generic


theorem half_nonneg : (0 : Fraction) ≤ 1 / 2 := by decide +kernel
theorem half_le_one : (1 / 2 : Fraction) ≤ 1 := by decide +kernel

/-- log 1.5 to four places: 0.4054 ≤ log(1 + 1/2) ≤ 0.4055. -/
theorem log_three_halves_four_places :
    ofRat (4054 / 10000 : Fraction) ≤ logOnePlus (1 / 2 : Fraction) half_nonneg half_le_one ∧
      logOnePlus (1 / 2 : Fraction) half_nonneg half_le_one ≤ ofRat (4055 / 10000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (4054 / 10000 : Fraction) ≤ altSum (logTerm (1 / 2 : Fraction)) (2 * 5) := by decide +kernel
    exact OrderedFieldFacts.le_trans hs ((logOnePlus (1 / 2 : Fraction) half_nonneg half_le_one).lo_le_hi_any 5 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (logTerm (1 / 2 : Fraction)) (2 * 5 + 1) ≤ (4055 / 10000 : Fraction) := by decide +kernel
    exact OrderedFieldFacts.le_trans ((logOnePlus (1 / 2 : Fraction) half_nonneg half_le_one).lo_le_hi_any m 5) hu

/-! ## cos -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE


/-- The k-th size of cos t: t^(2k)/(2k)!, built step by step (each next is the last times t²/((2k + 1)(2k + 2))). -/
def cosTerm (t : α) : Nat → α
  | 0 => 1
  | k + 1 => cosTerm t k * (t * t * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹)

/-- Where cos's sizes start halving: a whole number at least t². -/
def cosStart (t : α) : Nat := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (t * t)

theorem cosTerm_nonneg (t : α) : ∀ k, 0 ≤ cosTerm t k := fun k => by
  rw [Moves.running_product_eq_prodL (cosTerm t) _ rfl (fun _ => rfl) k]
  refine Moves.prodL_property (fun a : α => 0 ≤ a) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (fun _ _ => OrderedFieldFacts.mul_nonneg) _ fun y hy => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  exact yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg t) (inv_nonneg_of_pos
    (yield_product_keeps_sign_above_zero .strict (by constructive_linarith) (by constructive_linarith)))

/-- Once 2k + 1 ≥ t², each size is at most half the one before. -/
theorem cosTerm_half (t : α) {k : Nat} (hk : t * t ≤ 2 * (k : α) + 1) :
    cosTerm t (k + 1) * 2 ≤ cosTerm t k := by
  have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  have hpos : (0 : α) < (2 * (k : α) + 1) * (2 * (k : α) + 2) := yield_product_keeps_sign_above_zero .strict (by constructive_linarith) (by constructive_linarith)
  have hsq := Moves.Missing.sq_nonneg t
  have h2 : 2 * (t * t) ≤ (2 * (k : α) + 1) * (2 * (k : α) + 2) := by
    have h3 : (2 * (k : α) + 1) * 2 ≤ (2 * (k : α) + 1) * (2 * (k : α) + 2) :=
      yield_product_monotone_in_one_input .weak .second (show (2 : α) ≤ 2 * (k : α) + 2 by constructive_linarith)
        (show (0 : α) ≤ 2 * (k : α) + 1 by constructive_linarith)
    constructive_linarith
  simp only [cosTerm]
  exact half_step (cosTerm_nonneg t k) (ratio_le_half hpos h2)

/-- **cos t** for every fraction t: the first 2K sizes added exactly (K ≥ t²), then even and odd cuts. -/
def cos (t : α) : Bracket α :=
  ofAlternatingFrom (cosTerm t) (cosStart t) (fun i => cosTerm_nonneg t _)
    (fun i => by
      have h := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove (t * t)
      have hc : ((cosStart t : Nat) : α) ≤ ((2 * cosStart t + i : Nat) : α) :=
        OrderedFieldFacts.natCast_le_natCast.mpr (by constructive_linarith)
      have hK : t * t ≤ (cosStart t : α) := h
      have hi := OrderedFieldFacts.natCast_nonneg (α := α) (a := 2 * cosStart t + i)
      have := cosTerm_half t (k := 2 * cosStart t + i) (by constructive_linarith)
      rw [show 2 * cosStart t + (i + 1) = (2 * cosStart t + i) + 1 by constructive_linarith]; exact this)

/-- For t² ≤ 2 the sizes never grow from the very first. -/
theorem cosTerm_step_small (t : α) (ht : t * t ≤ 2) (k : Nat) : cosTerm t (k + 1) ≤ cosTerm t k := by
  have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  have hpos : (0 : α) < (2 * (k : α) + 1) * (2 * (k : α) + 2) := yield_product_keeps_sign_above_zero .strict (by constructive_linarith) (by constructive_linarith)
  have hw := inv_nonneg_of_pos hpos
  have hww : (2 * (k : α) + 1) * (2 * (k : α) + 2) * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (by constructive_linarith)
  have h2 : t * t ≤ (2 * (k : α) + 1) * (2 * (k : α) + 2) := by
    have h3 : (2 * (k : α) + 1) * 2 ≤ (2 * (k : α) + 1) * (2 * (k : α) + 2) :=
      yield_product_monotone_in_one_input .weak .second (show (2 : α) ≤ 2 * (k : α) + 2 by constructive_linarith)
        (show (0 : α) ≤ 2 * (k : α) + 1 by constructive_linarith)
    constructive_linarith
  have hr : t * t * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹ ≤ 1 := by
    have h4 : t * t * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹ ≤
        (2 * (k : α) + 1) * (2 * (k : α) + 2) * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹ :=
      yield_product_monotone_in_one_input .weak .first h2 hw
    rw [hww] at h4; exact h4
  have h5 : cosTerm t k * (t * t * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹) ≤ cosTerm t k * 1 :=
    yield_product_monotone_in_one_input .weak .second hr (cosTerm_nonneg t k)
  show cosTerm t k * (t * t * ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹) ≤ cosTerm t k
  constructive_linarith

/-- For t² ≤ 2, cos t is squeezed between its cuts after two and three terms:
    1 − t²/2 ≤ cos t ≤ 1 − t²/2 + t⁴/24. Lower by **yield lower bound of limit by every upper bracket end**, upper by **yield bound of
    limit by every lower bracket end**, each cut bounded by Leibniz's estimate. -/
theorem cos_squeeze (t : α) (ht : t * t ≤ 2) :
    ofRat (1 - t * t / 2) ≤ cos t ∧ cos t ≤ ofRat (1 - t * t / 2 + t * t * (t * t) / 24) := by
  have hc1 : cosTerm t 1 = t * t / 2 := by
    show (1 : α) * (t * t * ((2 * ((0 : Nat) : α) + 1) * (2 * ((0 : Nat) : α) + 2))⁻¹) = t * t / 2
    rw [Semiring.natCast_zero, show (2 * (0 : α) + 1) * (2 * 0 + 2) = 2 by constructive_ring, OrderedFieldFacts.div_def]
    constructive_ring
  have hc2 : cosTerm t 2 = t * t * (t * t) / 24 := by
    show cosTerm t 1 * (t * t * ((2 * ((1 : Nat) : α) + 1) * (2 * ((1 : Nat) : α) + 2))⁻¹) = t * t * (t * t) / 24
    rw [hc1, Semiring.natCast_one, show (2 * (1 : α) + 1) * (2 * 1 + 2) = 12 by constructive_ring,
      OrderedFieldFacts.div_def, OrderedFieldFacts.div_def,
      show (24 : α) = 12 * 2 by constructive_ring, OrderedFieldFacts.inv_mul_rev]
    constructive_ring
  have hA2 : altSum (cosTerm t) 2 = 1 - t * t / 2 := by
    have : altSum (cosTerm t) 2 = cosTerm t 0 - cosTerm t 1 := by simp only [altSum]; constructive_linarith
    rw [this, hc1]; rfl
  have hA3 : altSum (cosTerm t) 3 = 1 - t * t / 2 + t * t * (t * t) / 24 := by
    have : altSum (cosTerm t) 3 = cosTerm t 0 - cosTerm t 1 + cosTerm t 2 := by simp [altSum]; constructive_linarith
    rw [this, hc1, hc2]; rfl
  have hpos := cosTerm_nonneg t
  have hdec := cosTerm_step_small t ht
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro n
    have hl := (cos t).lo_le_hi_any 1 n
    have h := (altSum_bracket 2 (2 * cosStart t) (cosTerm t) hpos hdec).1
    have hev : ((-1 : α)) ^ 2 = 1 := neg_one_pow_even 1
    rw [hev, show 2 + 2 * cosStart t = 2 * cosStart t + 2 * 1 by constructive_linarith] at h
    show 1 - t * t / 2 ≤ (cos t).hi n
    simp only [cos] at hl ⊢; rw [ofAlternatingFrom_lo] at hl
    constructive_linarith
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro n
    have hl := (cos t).lo_le_hi_any n 1
    have h := (altSum_bracket 3 (2 * cosStart t + (2 * 1 + 1) - 3) (cosTerm t) hpos hdec).1
    have hod : ((-1 : α)) ^ 3 = -1 := neg_one_pow_odd 1
    rw [hod] at h
    rw [show 3 + (2 * cosStart t + (2 * 1 + 1) - 3) = 2 * cosStart t + (2 * 1 + 1) by constructive_linarith] at h
    show (cos t).lo n ≤ 1 - t * t / 2 + t * t * (t * t) / 24
    rw [← hA3]
    have hX : altSum (cosTerm t) (2 * cosStart t + (2 * 1 + 1)) ≤ altSum (cosTerm t) 3 := by
      generalize altSum (cosTerm t) (2 * cosStart t + (2 * 1 + 1)) = X at h
      generalize altSum (cosTerm t) 3 = Y at h
      constructive_linarith
    simp only [cos] at hl; rw [ofAlternatingFrom_hi] at hl
    exact OrderedFieldFacts.le_trans hl hX

end Generic


/-- cos 1 to four places: 0.5403 ≤ cos 1 ≤ 0.5404. -/
theorem cos_one_four_places : ofRat (5403 / 10000 : Fraction) ≤ cos (1 : Fraction) ∧ cos (1 : Fraction) ≤ ofRat (5404 / 10000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (5403 / 10000 : Fraction) ≤ altSum (cosTerm (1 : Fraction)) (2 * cosStart (1 : Fraction) + 2 * 3) := by decide +kernel
    have := (cos (1 : Fraction)).lo_le_hi_any 3 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (1 : Fraction)) (2 * cosStart (1 : Fraction) + (2 * 3 + 1)) ≤ (5404 / 10000 : Fraction) := by decide +kernel
    have := (cos (1 : Fraction)).lo_le_hi_any m 3
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu

/-- Past t² = 2 too: cos 3 to four places, −0.9900 ≤ cos 3 ≤ −0.9899 (cos 3 = −0.98999…). -/
theorem cos_three_four_places : ofRat (-9900 / 10000 : Fraction) ≤ cos (3 : Fraction) ∧ cos (3 : Fraction) ≤ ofRat (-9899 / 10000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (-9900 / 10000 : Fraction) ≤ altSum (cosTerm (3 : Fraction)) (2 * cosStart (3 : Fraction) + 2 * 3) := by decide +kernel
    have := (cos (3 : Fraction)).lo_le_hi_any 3 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (3 : Fraction)) (2 * cosStart (3 : Fraction) + (2 * 3 + 1)) ≤ (-9899 / 10000 : Fraction) := by decide +kernel
    have := (cos (3 : Fraction)).lo_le_hi_any m 3
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu


end Moves.Limits
