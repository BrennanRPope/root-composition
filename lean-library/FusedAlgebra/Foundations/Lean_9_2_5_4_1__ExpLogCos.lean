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

theorem neg_one_pow_even : ∀ n : Nat, ((-1 : Rat)) ^ (2 * n) = 1
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by constructive_linarith, view_as_power_with_one_factor_split_off, view_as_power_with_one_factor_split_off, neg_one_pow_even n]; grind

theorem neg_one_pow_odd (n : Nat) : ((-1 : Rat)) ^ (2 * n + 1) = -1 := by
  rw [view_as_power_with_one_factor_split_off, neg_one_pow_even n]; grind

/-- Terms that never grow are smaller further on. -/
theorem antitone_of_step (a : Nat → Rat) (hdec : ∀ i, a (i + 1) ≤ a i) {n m : Nat} (h : n ≤ m) : a m ≤ a n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Rat.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact Rat.le_trans (hdec m) (ih (by constructive_linarith))
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Rat.le_refl

/-- Every fraction is at most the whole number its ceiling gives. -/
theorem le_ceil_toNat (x : Rat) : x ≤ (x.ceil.toNat : Rat) := by
  have h1 := @Rat.le_ceil x
  have h2 : (x.ceil : Int) ≤ (x.ceil.toNat : Int) := Int.self_le_toNat _
  have h3 : ((x.ceil : Int) : Rat) ≤ ((x.ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
  have h4 : (((x.ceil.toNat : Nat) : Int) : Rat) = ((x.ceil.toNat : Nat) : Rat) := Rat.intCast_natCast _
  grind

/-- Halving terms: after j steps a term is at most the first over 2ʲ. -/
theorem halving_pow (b : Nat → Rat) (hhalf : ∀ j, b (j + 1) * 2 ≤ b j) : ∀ j, b j * 2 ^ j ≤ b 0
  | 0 => by simp
  | j + 1 => by
    have ih := halving_pow b hhalf j
    have hp : (0 : Rat) ≤ 2 ^ j := yield_product_keeps_sign_above_zero_power .weak (by decide)
    have := yield_product_monotone_in_one_input .weak .first (hhalf j) hp
    rw [view_as_power_with_one_factor_split_off]
    grind

/-- Terms that halve at every step get as small as you like. -/
theorem halving_to_zero (b : Nat → Rat) (hhalf : ∀ j, b (j + 1) * 2 ≤ b j) :
    ∀ ε : Rat, 0 < ε → ∃ n, b n ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := OrderedFieldFacts.Archimedean.exists_nat_ge (b 0 / ε)
  refine ⟨N, ?_⟩
  have hpow := halving_pow b hhalf N
  have hlt : ((N : Nat) : Rat) ≤ ((2 ^ N : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hcast : ((2 ^ N : Nat) : Rat) = (2 : Rat) ^ N := by push_cast; rfl
  have h2pos : (0 : Rat) < 2 ^ N := by
    have : (0 : Nat) < 2 ^ N := Nat.two_pow_pos N
    have := Rat.natCast_lt_natCast.mpr this
    rw [hcast] at this; simpa using this
  have hb0 : b 0 / ε * ε = b 0 := Rat.div_mul_cancel (by grind)
  have hle : b 0 / ε ≤ 2 ^ N := by grind
  have := yield_product_monotone_in_one_input .weak .first hle (yield_weak_bound_from_strict_bound hε)
  have hfin : b N * 2 ^ N ≤ ε * 2 ^ N := by grind
  exact Rat.le_of_mul_le_mul_right hfin h2pos

/-- Shift a number by a fraction. -/
def addRat (c : Rat) (x : Bracket Rat) : Bracket Rat where
  lo n := x.lo n + c
  hi n := x.hi n + c
  lo_le_hi n := by have := x.lo_le_hi n; grind
  lo_up n := by have := x.lo_up n; grind
  hi_down n := by have := x.hi_down n; grind
  narrows ε hε := by
    obtain ⟨n, hn⟩ := x.narrows ε hε
    exact ⟨n, by grind⟩

/-- The alternating sum a 0 − a 1 + a 2 − … of terms that are not negative, never grow and shrink to 0, as a number:
    the even cuts climb to it, the odd cuts come down to it, and the gap at step n is a (2n). -/
def ofAlternating (a : Nat → Rat) (hpos : ∀ i, 0 ≤ a i) (hdec : ∀ i, a (i + 1) ≤ a i)
    (hzero : ∀ ε : Rat, 0 < ε → ∃ n, a n ≤ ε) : Bracket Rat where
  lo n := altSum a (2 * n)
  hi n := altSum a (2 * n + 1)
  lo_le_hi n := by
    have h := (altSum_bracket (2 * n) 1 a hpos hdec).1
    rw [neg_one_pow_even] at h; grind
  lo_up n := by
    have h := (altSum_bracket (2 * n) 2 a hpos hdec).1
    rw [neg_one_pow_even, show 2 * n + 2 = 2 * (n + 1) by constructive_linarith] at h; grind
  hi_down n := by
    have h := (altSum_bracket (2 * n + 1) 2 a hpos hdec).1
    rw [neg_one_pow_odd, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by constructive_linarith] at h; grind
  narrows ε hε := by
    obtain ⟨n, hn⟩ := hzero ε hε
    refine ⟨n, ?_⟩
    have h := (altSum_bracket (2 * n) 1 a hpos hdec).2
    rw [neg_one_pow_even] at h
    have := antitone_of_step a hdec (show n ≤ 2 * n by constructive_linarith)
    grind

/-- An alternating sum whose terms are not negative and halve from step 2K on: the first 2K terms are added exactly
    and the brackets start there. -/
def ofAlternatingFrom (a : Nat → Rat) (K : Nat) (hpos : ∀ i, 0 ≤ a (2 * K + i))
    (hhalf : ∀ i, a (2 * K + (i + 1)) * 2 ≤ a (2 * K + i)) : Bracket Rat :=
  addRat (altSum a (2 * K))
    (ofAlternating (fun i => a (2 * K + i)) hpos (fun i => by have := hhalf i; have := hpos (i + 1); grind)
      (halving_to_zero (fun i => a (2 * K + i)) hhalf))

theorem ofAlternatingFrom_lo (a : Nat → Rat) (K : Nat) hpos hhalf (n : Nat) :
    (ofAlternatingFrom a K hpos hhalf).lo n = altSum a (2 * K + 2 * n) := by
  have h := altSum_cut (2 * K) (2 * n) a
  rw [neg_one_pow_even] at h
  simp only [ofAlternatingFrom, addRat, ofAlternating]
  grind

theorem ofAlternatingFrom_hi (a : Nat → Rat) (K : Nat) hpos hhalf (n : Nat) :
    (ofAlternatingFrom a K hpos hhalf).hi n = altSum a (2 * K + (2 * n + 1)) := by
  have h := altSum_cut (2 * K) (2 * n + 1) a
  rw [neg_one_pow_even] at h
  simp only [ofAlternatingFrom, addRat, ofAlternating]
  grind

/-- The ratio step: if 0 ≤ t, 0 ≤ r and r·2 ≤ 1, then (t·r)·2 ≤ t. -/
theorem half_step {t r : Rat} (ht : 0 ≤ t) (hr : r * 2 ≤ 1) : t * r * 2 ≤ t := by
  have := yield_product_monotone_in_one_input .weak .second hr ht
  grind

/-- 1/d is not negative when d is positive. -/
theorem inv_nonneg_of_pos {d : Rat} (h : 0 < d) : 0 ≤ d⁻¹ := yield_weak_bound_from_strict_bound (yield_inverse_keeps_sign_above_zero .strict h)

/-- y · (1/d) · 2 ≤ 1 when 2y ≤ d and d is positive. -/
theorem ratio_le_half {y d : Rat} (hd : 0 < d) (h : 2 * y ≤ d) : y * d⁻¹ * 2 ≤ 1 := by
  have hw := inv_nonneg_of_pos hd
  have hdw : d * d⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have := yield_product_monotone_in_one_input .weak .first h hw
  grind

/-! ## exp -/

/-- The k-th term xᵏ/k!, built step by step: x⁰/0! = 1 and each next term is the last times x/(k + 1). -/
def expTerm (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => expTerm x k * (x * ((k : Rat) + 1)⁻¹)

/-- The sum of the first m terms. -/
def expSum (x : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => expSum x m + expTerm x m

/-- Where the terms start halving: a whole number at least 2|x| + 2. -/
def expStart (x : Rat) : Nat := (2 * x).ceil.toNat + 2

theorem two_mul_le_expStart (x : Rat) : 2 * x ≤ (expStart x : Rat) := by
  have := le_ceil_toNat (2 * x)
  simp only [expStart]; push_cast; grind

theorem expTerm_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ k, 0 ≤ expTerm x k
  | 0 => by show (0 : Rat) ≤ 1; decide
  | k + 1 => by
    have ih := expTerm_nonneg hx k
    have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hw := inv_nonneg_of_pos hk
    simp only [expTerm]
    exact yield_product_keeps_sign_above_zero .weak ih (yield_product_keeps_sign_above_zero .weak hx hw)

/-- Past the start, each term is at most half the one before. -/
theorem expTerm_half {x : Rat} (hx : 0 ≤ x) {k : Nat} (hk : expStart x ≤ k) :
    expTerm x (k + 1) * 2 ≤ expTerm x k := by
  have hkpos : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
  have hM := two_mul_le_expStart x
  have hkM : ((expStart x : Nat) : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr hk
  simp only [expTerm]
  exact half_step (expTerm_nonneg hx k) (ratio_le_half hkpos (by grind))

theorem expSum_mono {x : Rat} (hx : 0 ≤ x) {n m : Nat} (h : n ≤ m) : expSum x n ≤ expSum x m := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Rat.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · have := expTerm_nonneg hx m
      simp only [expSum]; have := ih (by constructive_linarith); grind
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Rat.le_refl

/-- exp x for x ≥ 0: lower cuts are the partial sums, upper cuts add twice the next term (the rest halves). -/
def expOfNonneg (x : Rat) (hx : 0 ≤ x) : Bracket Rat where
  lo n := expSum x (n + expStart x)
  hi n := expSum x (n + expStart x) + 2 * expTerm x (n + expStart x)
  lo_le_hi n := by have := expTerm_nonneg hx (n + expStart x); grind
  lo_up n := by
    have := expTerm_nonneg hx (n + expStart x)
    show expSum x (n + expStart x) ≤ expSum x (n + 1 + expStart x)
    rw [show n + 1 + expStart x = (n + expStart x) + 1 by constructive_linarith, expSum]; grind
  hi_down n := by
    have := expTerm_half hx (show expStart x ≤ n + expStart x by constructive_linarith)
    show expSum x (n + 1 + expStart x) + 2 * expTerm x (n + 1 + expStart x) ≤ _
    rw [show n + 1 + expStart x = (n + expStart x) + 1 by constructive_linarith, expSum]; grind
  narrows ε hε := by
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => expTerm x (j + expStart x))
      (fun j => by
        have := expTerm_half hx (show expStart x ≤ j + expStart x by constructive_linarith)
        rw [show j + 1 + expStart x = (j + expStart x) + 1 by constructive_linarith]; exact this)
      (ε / 2) (by grind)
    refine ⟨n, ?_⟩
    grind

/-- exp of a number at or below 0: an alternating series in y = −x, with the first 2K terms added exactly. -/
def expOfNonpos (y : Rat) (hy : 0 ≤ y) : Bracket Rat :=
  ofAlternatingFrom (expTerm y) (expStart y) (fun i => expTerm_nonneg hy _)
    (fun i => by
      have := expTerm_half hy (show expStart y ≤ 2 * expStart y + i by constructive_linarith)
      rw [show 2 * expStart y + (i + 1) = (2 * expStart y + i) + 1 by constructive_linarith]; exact this)

/-- **exp x** for every fraction x. -/
def exp (x : Rat) : Bracket Rat :=
  if h : 0 ≤ x then expOfNonneg x h else expOfNonpos (-x) (by grind)

/-- 1 + x ≤ eˣ for x ≥ 0, by **yield lower bound of limit by every upper bracket end**: every upper cut is at least the first two terms. -/
theorem one_add_le_exp (x : Rat) (hx : 0 ≤ x) : ofRat (1 + x) ≤ exp x := by
  simp only [exp, hx, ↓reduceDIte]
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h2 : expSum x 2 = 1 + x := by simp [expSum, expTerm]; grind
  have hm := expSum_mono hx (show 2 ≤ n + expStart x by simp only [expStart]; constructive_linarith)
  have := expTerm_nonneg hx (n + expStart x)
  show 1 + x ≤ expSum x (n + expStart x) + 2 * expTerm x (n + expStart x)
  grind

/-! Cached values (docs/CACHED-VALUES.md): computed once here, by the kernel, and cited by name after. -/
/-- Cached: exp 1's lower cut at step 8 (the series to 12 terms) is 13563139/4989600 = 2.71828182…. -/
theorem cached_exp_one_lower_cut_at_step_8 : expSum 1 (8 + expStart 1) = 13563139 / 4989600 := by decide +kernel
/-- Cached: exp 1's upper cut at step 8 (lower cut plus twice the next term) is 651030673/239500800 = 2.71828183…. -/
theorem cached_exp_one_upper_cut_at_step_8 :
    expSum 1 (8 + expStart 1) + 2 * expTerm 1 (8 + expStart 1) = 651030673 / 239500800 := by decide +kernel

/-- e to six places from the series: 2.718281 ≤ exp 1 ≤ 2.718282. -/
theorem exp_one_six_places : ofRat (2718281 / 1000000 : Rat) ≤ exp 1 ∧ exp 1 ≤ ofRat (2718282 / 1000000 : Rat) := by
  have he : exp 1 = expOfNonneg 1 (by decide) := by simp only [exp]; rfl
  rw [he]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (2718281 / 1000000 : Rat) ≤ expSum 1 (8 + expStart 1) := by
      rw [cached_exp_one_lower_cut_at_step_8]; decide +kernel
    exact Rat.le_trans hs ((expOfNonneg 1 (by decide)).lo_le_hi_any 8 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : expSum 1 (8 + expStart 1) + 2 * expTerm 1 (8 + expStart 1) ≤ (2718282 / 1000000 : Rat) := by
      rw [cached_exp_one_upper_cut_at_step_8]; decide +kernel
    exact Rat.le_trans ((expOfNonneg 1 (by decide)).lo_le_hi_any m 8) hu

/-- 1/e to four places from the alternating series: 0.3678 ≤ exp (−1) ≤ 0.3679. -/
theorem exp_neg_one_four_places : ofRat (3678 / 10000 : Rat) ≤ exp (-1) ∧ exp (-1) ≤ ofRat (3679 / 10000 : Rat) := by
  have he : exp (-1) = expOfNonpos 1 (by decide) := by simp only [exp]; rfl
  rw [he]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (3678 / 10000 : Rat) ≤ altSum (expTerm 1) (2 * expStart 1 + 2 * 2) := by decide +kernel
    have := (expOfNonpos 1 (by decide)).lo_le_hi_any 2 m
    simp only [expOfNonpos] at this ⊢
    rw [ofAlternatingFrom_lo] at this
    exact Rat.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (expTerm 1) (2 * expStart 1 + (2 * 2 + 1)) ≤ (3679 / 10000 : Rat) := by decide +kernel
    have := (expOfNonpos 1 (by decide)).lo_le_hi_any m 2
    simp only [expOfNonpos] at this ⊢
    rw [ofAlternatingFrom_hi] at this
    exact Rat.le_trans this hu

/-! ## log(1 + x) -/

/-- The k-th size of log(1 + x): x^(k+1)/(k + 1). -/
def logTerm (x : Rat) (k : Nat) : Rat := x ^ (k + 1) * ((k : Rat) + 1)⁻¹

theorem pow_le_one_of_le_one {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, x ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := pow_le_one_of_le_one h0 h1 n
    have hp : 0 ≤ x ^ n := yield_product_keeps_sign_above_zero_power .weak h0
    have := yield_product_monotone_in_one_input .weak .second h1 hp
    rw [view_as_power_with_one_factor_split_off]; grind

theorem logTerm_nonneg {x : Rat} (h0 : 0 ≤ x) (k : Nat) : 0 ≤ logTerm x k := by
  have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
  exact yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero_power .weak h0) (inv_nonneg_of_pos hk)

theorem logTerm_step {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) : logTerm x (k + 1) ≤ logTerm x k := by
  have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
  have hk2 : (0 : Rat) < ((k + 1 : Nat) : Rat) + 1 := by have := Rat.natCast_nonneg (a := k + 1); grind
  have hinv : ((k + 1 : Nat) : Rat) + 1 ≥ (k : Rat) + 1 := by push_cast; grind
  have hw : (((k + 1 : Nat) : Rat) + 1)⁻¹ ≤ ((k : Rat) + 1)⁻¹ := by
    have := OrderedFieldFacts.one_div_le_one_div hk hinv
    simpa [Rat.div_def] using this
  have hp : 0 ≤ x ^ (k + 1) := yield_product_keeps_sign_above_zero_power .weak h0
  have hpx : x ^ (k + 1 + 1) ≤ x ^ (k + 1) := by
    rw [view_as_power_with_one_factor_split_off (n := k + 1)]
    have := yield_product_monotone_in_one_input .weak .second h1 hp; grind
  have hw0 := inv_nonneg_of_pos hk2
  have a1 := yield_product_monotone_in_one_input .weak .first hpx hw0
  have a2 := yield_product_monotone_in_one_input .weak .second hw hp
  unfold logTerm
  exact Rat.le_trans a1 a2

theorem logTerm_small {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ ε : Rat, 0 < ε → ∃ n, logTerm x n ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := OrderedFieldFacts.Archimedean.exists_nat_ge (1 / ε)
  refine ⟨N, ?_⟩
  have hk : (0 : Rat) < (N : Rat) + 1 := by have := Rat.natCast_nonneg (a := N); grind
  have hpos : 0 < 1 / ε := by rw [Rat.div_def, Rat.one_mul]; exact yield_inverse_keeps_sign_above_zero .strict hε
  have h1e : 1 / ε ≤ (N : Rat) + 1 := by grind
  have hw : 1 / ((N : Rat) + 1) ≤ 1 / (1 / ε) := OrderedFieldFacts.one_div_le_one_div hpos h1e
  have h2 : 1 / (1 / ε) = ε := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv]
  have hp := pow_le_one_of_le_one h0 h1 (N + 1)
  have hw0 := inv_nonneg_of_pos hk
  have := yield_product_monotone_in_one_input .weak .first hp hw0
  unfold logTerm
  rw [Rat.div_def, Rat.one_mul] at hw
  grind

/-- **log(1 + x)** for 0 ≤ x ≤ 1: x − x²/2 + x³/3 − …, closed between its even and odd cuts. -/
def logOnePlus (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Bracket Rat :=
  ofAlternating (logTerm x) (logTerm_nonneg h0) (logTerm_step h0 h1) (logTerm_small h0 h1)

/-- log(1 + x) ≤ x, by **yield upper bound of limit by every lower bracket end**: every lower cut is at most the first term
    (Leibniz's estimate). -/
theorem log_one_add_le (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : logOnePlus x h0 h1 ≤ ofRat x := by
  apply yield_upper_bound_of_limit_by_every_lower_bracket_end
  intro n
  have h := (yield_alternating_sum_between_zero_and_first_term (2 * n) (logTerm x) (logTerm_nonneg h0)
    (logTerm_step h0 h1)).2
  have : logTerm x 0 = x := by
    simp [logTerm]; rw [show ((0 : Rat) + 1) = 1 by grind]; grind
  show altSum (logTerm x) (2 * n) ≤ x
  grind

/-- x − x²/2 ≤ log(1 + x), by **yield lower bound of limit by every upper bracket end**: every upper cut is at least the cut after two
    terms. -/
theorem sub_half_sq_le_log_one_add (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ofRat (x - x * x / 2) ≤ logOnePlus x h0 h1 := by
  apply yield_lower_bound_of_limit_by_every_upper_bracket_end
  intro n
  have h := (logOnePlus x h0 h1).lo_le_hi_any 1 n
  have h2 : altSum (logTerm x) 2 = x - x * x / 2 := by
    have e1 : (((0 : Nat) : Rat) + 1)⁻¹ = 1 := by decide +kernel
    have e2 : (((1 : Nat) : Rat) + 1)⁻¹ = 1 / 2 := by decide +kernel
    simp only [altSum, logTerm, view_as_power_with_one_factor_split_off, Rat.pow_zero, e1, e2]
    rw [Rat.div_def, Rat.div_def]; grind
  show x - x * x / 2 ≤ altSum (logTerm x) (2 * n + 1)
  have : (logOnePlus x h0 h1).lo 1 = altSum (logTerm x) 2 := rfl
  have : (logOnePlus x h0 h1).hi n = altSum (logTerm x) (2 * n + 1) := rfl
  grind

theorem half_nonneg : (0 : Rat) ≤ 1 / 2 := by decide +kernel
theorem half_le_one : (1 / 2 : Rat) ≤ 1 := by decide +kernel

/-- log 1.5 to four places: 0.4054 ≤ log(1 + 1/2) ≤ 0.4055. -/
theorem log_three_halves_four_places :
    ofRat (4054 / 10000 : Rat) ≤ logOnePlus (1 / 2) half_nonneg half_le_one ∧
      logOnePlus (1 / 2) half_nonneg half_le_one ≤ ofRat (4055 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (4054 / 10000 : Rat) ≤ altSum (logTerm (1 / 2)) (2 * 5) := by decide +kernel
    exact Rat.le_trans hs ((logOnePlus (1 / 2) half_nonneg half_le_one).lo_le_hi_any 5 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (logTerm (1 / 2)) (2 * 5 + 1) ≤ (4055 / 10000 : Rat) := by decide +kernel
    exact Rat.le_trans ((logOnePlus (1 / 2) half_nonneg half_le_one).lo_le_hi_any m 5) hu

/-! ## cos -/

/-- The k-th size of cos t: t^(2k)/(2k)!, built step by step (each next is the last times t²/((2k + 1)(2k + 2))). -/
def cosTerm (t : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => cosTerm t k * (t * t * ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 2))⁻¹)

/-- Where cos's sizes start halving: a whole number at least t². -/
def cosStart (t : Rat) : Nat := (t * t).ceil.toNat

theorem cosTerm_nonneg (t : Rat) : ∀ k, 0 ≤ cosTerm t k
  | 0 => by show (0 : Rat) ≤ 1; decide
  | k + 1 => by
    have ih := cosTerm_nonneg t k
    have hk : (0 : Rat) < (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) := by
      have := Rat.natCast_nonneg (a := k)
      exact yield_product_keeps_sign_above_zero .strict (by grind) (by grind)
    simp only [cosTerm]
    exact yield_product_keeps_sign_above_zero .weak ih (yield_product_keeps_sign_above_zero .weak (Moves.Missing.sq_nonneg t) (inv_nonneg_of_pos hk))

/-- Once 2k + 1 ≥ t², each size is at most half the one before. -/
theorem cosTerm_half (t : Rat) {k : Nat} (hk : t * t ≤ 2 * (k : Rat) + 1) :
    cosTerm t (k + 1) * 2 ≤ cosTerm t k := by
  have hn := Rat.natCast_nonneg (a := k)
  have hpos : (0 : Rat) < (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) := yield_product_keeps_sign_above_zero .strict (by grind) (by grind)
  have hsq := Moves.Missing.sq_nonneg t
  have h2 : 2 * (t * t) ≤ (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) := by
    have := yield_product_monotone_in_one_input .weak .second (show (2 : Rat) ≤ 2 * (k : Rat) + 2 by grind) (show (0 : Rat) ≤ 2 * (k : Rat) + 1 by grind)
    grind
  simp only [cosTerm]
  exact half_step (cosTerm_nonneg t k) (ratio_le_half hpos h2)

/-- **cos t** for every fraction t: the first 2K sizes added exactly (K ≥ t²), then even and odd cuts. -/
def cos (t : Rat) : Bracket Rat :=
  ofAlternatingFrom (cosTerm t) (cosStart t) (fun i => cosTerm_nonneg t _)
    (fun i => by
      have h := le_ceil_toNat (t * t)
      have hc : ((cosStart t : Nat) : Rat) ≤ ((2 * cosStart t + i : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by constructive_linarith)
      have hK : t * t ≤ (cosStart t : Rat) := h
      have hi := Rat.natCast_nonneg (a := 2 * cosStart t + i)
      have := cosTerm_half t (k := 2 * cosStart t + i) (by grind)
      rw [show 2 * cosStart t + (i + 1) = (2 * cosStart t + i) + 1 by constructive_linarith]; exact this)

/-- For t² ≤ 2 the sizes never grow from the very first. -/
theorem cosTerm_step_small (t : Rat) (ht : t * t ≤ 2) (k : Nat) : cosTerm t (k + 1) ≤ cosTerm t k := by
  have hn := Rat.natCast_nonneg (a := k)
  have hpos : (0 : Rat) < (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) := yield_product_keeps_sign_above_zero .strict (by grind) (by grind)
  have hw := inv_nonneg_of_pos hpos
  have hww : (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) * ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 2))⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (by grind)
  have h2 : t * t ≤ (2 * (k : Rat) + 1) * (2 * (k : Rat) + 2) := by
    have := yield_product_monotone_in_one_input .weak .second (show (2 : Rat) ≤ 2 * (k : Rat) + 2 by grind) (show (0 : Rat) ≤ 2 * (k : Rat) + 1 by grind)
    grind
  have hr : t * t * ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 2))⁻¹ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first h2 hw
    simp only [Strictness.bound, ProductInput.withFactor] at this; rw [hww] at this; exact this
  have := yield_product_monotone_in_one_input .weak .second hr (cosTerm_nonneg t k)
  simp only [cosTerm]; grind

/-- For t² ≤ 2, cos t is squeezed between its cuts after two and three terms:
    1 − t²/2 ≤ cos t ≤ 1 − t²/2 + t⁴/24. Lower by **yield lower bound of limit by every upper bracket end**, upper by **yield bound of
    limit by every lower bracket end**, each cut bounded by Leibniz's estimate. -/
theorem cos_squeeze (t : Rat) (ht : t * t ≤ 2) :
    ofRat (1 - t * t / 2) ≤ cos t ∧ cos t ≤ ofRat (1 - t * t / 2 + t * t * (t * t) / 24) := by
  have hc1 : cosTerm t 1 = t * t / 2 := by simp [cosTerm, Rat.div_def]; grind
  have hc2 : cosTerm t 2 = t * t * (t * t) / 24 := by
    simp [cosTerm, Rat.div_def]
    have : ((2 : Rat) * 1 + 1) * (2 * 1 + 2) = 12 := by decide +kernel
    grind
  have hA2 : altSum (cosTerm t) 2 = 1 - t * t / 2 := by
    have : altSum (cosTerm t) 2 = cosTerm t 0 - cosTerm t 1 := by simp only [altSum]; grind
    rw [this, hc1]; rfl
  have hA3 : altSum (cosTerm t) 3 = 1 - t * t / 2 + t * t * (t * t) / 24 := by
    have : altSum (cosTerm t) 3 = cosTerm t 0 - cosTerm t 1 + cosTerm t 2 := by simp [altSum]; grind
    rw [this, hc1, hc2]; rfl
  have hpos := cosTerm_nonneg t
  have hdec := cosTerm_step_small t ht
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro n
    have hl := (cos t).lo_le_hi_any 1 n
    have h := (altSum_bracket 2 (2 * cosStart t) (cosTerm t) hpos hdec).1
    have hev : ((-1 : Rat)) ^ 2 = 1 := by decide +kernel
    rw [hev, show 2 + 2 * cosStart t = 2 * cosStart t + 2 * 1 by constructive_linarith] at h
    show 1 - t * t / 2 ≤ (cos t).hi n
    simp only [cos] at hl ⊢; rw [ofAlternatingFrom_lo] at hl
    grind
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro n
    have hl := (cos t).lo_le_hi_any n 1
    have h := (altSum_bracket 3 (2 * cosStart t + (2 * 1 + 1) - 3) (cosTerm t) hpos hdec).1
    have hod : ((-1 : Rat)) ^ 3 = -1 := by decide +kernel
    rw [hod] at h
    rw [show 3 + (2 * cosStart t + (2 * 1 + 1) - 3) = 2 * cosStart t + (2 * 1 + 1) by constructive_linarith] at h
    show (cos t).lo n ≤ 1 - t * t / 2 + t * t * (t * t) / 24
    simp only [cos] at hl ⊢; rw [ofAlternatingFrom_hi] at hl
    grind

/-- cos 1 to four places: 0.5403 ≤ cos 1 ≤ 0.5404. -/
theorem cos_one_four_places : ofRat (5403 / 10000 : Rat) ≤ cos 1 ∧ cos 1 ≤ ofRat (5404 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (5403 / 10000 : Rat) ≤ altSum (cosTerm 1) (2 * cosStart 1 + 2 * 3) := by decide +kernel
    have := (cos 1).lo_le_hi_any 3 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact Rat.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm 1) (2 * cosStart 1 + (2 * 3 + 1)) ≤ (5404 / 10000 : Rat) := by decide +kernel
    have := (cos 1).lo_le_hi_any m 3
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact Rat.le_trans this hu

/-- Past t² = 2 too: cos 3 to four places, −0.9900 ≤ cos 3 ≤ −0.9899 (cos 3 = −0.98999…). -/
theorem cos_three_four_places : ofRat (-9900 / 10000 : Rat) ≤ cos 3 ∧ cos 3 ≤ ofRat (-9899 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (-9900 / 10000 : Rat) ≤ altSum (cosTerm 3) (2 * cosStart 3 + 2 * 3) := by decide +kernel
    have := (cos 3).lo_le_hi_any 3 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact Rat.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm 3) (2 * cosStart 3 + (2 * 3 + 1)) ≤ (-9899 / 10000 : Rat) := by decide +kernel
    have := (cos 3).lo_le_hi_any m 3
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact Rat.le_trans this hu

end Moves.Limits
