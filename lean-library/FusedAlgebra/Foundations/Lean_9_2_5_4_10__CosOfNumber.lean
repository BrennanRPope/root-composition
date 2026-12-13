/-
# cos and sin of a number (9.2.5.4.10)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_10__cos-of-a-number/

  Brennan (Dec 13, 2026, after "Let's prove that pi is the turning point of cos"): "Build it in that order".
  Step 2 of 4 toward cos (π/2) = 0. Step 1 (page 9.2.5.4.9) gave angle addition for fractions; π/2 is a number,
  not a fraction, so cos and sin have to take numbers.

  * The series moves slowly: two fractions s and t within d of each other, both inside [−M, M], have partial sums
    of cos (or sin) within d · B of each other, B a bound on exp M's partial sums (`series_close_of_points_close`).
    The reason is one line on the terms: sᵏ⁺¹/(k+1)! − tᵏ⁺¹/(k+1)! is within d · Mᵏ/k!.
  * A number X is a nested run of brackets. At step k take cos's partial sum at the lower cut, and widen it by the
    rest of the series and by B times the bracket's width. These widened cuts never cross and shrink to nothing,
    so they are a number: `cosOfNumber X` (and `sinOfNumber X`), built by `ofConsistentCuts` (largest lower cut
    so far, smallest upper cut so far).
  * The one fact everything else uses (`cosOfNumber_holds`): at step n, cos's partial sum at any fraction inside
    X's step-n bracket, taken far enough, sits inside cosOfNumber X's step-n bracket.
  * From it: a fraction as a number gets the old cos and sin; equal numbers get equal cos and sin;
    cos² + sin² = 1; and both angle addition formulas, now for numbers.

  Known math: cos and sin are continuous (Lipschitz with constant 1), so they extend from the rationals to the
  reals (Cauchy, 1821; the extension by uniform continuity is textbook). Mathlib: `Real.cos`, `Real.sin` are
  defined on ℝ from the start by Complex.exp. Ours: the extension done by hand on brackets in core Lean.
  Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_9__AngleAddition
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits.CosOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.Trig Moves.Limits.AngleAddition

/-! ## Products of things inside a window -/

/-- If u is within U of 0 and v within V of 0, then u · v is within U · V of 0. -/
theorem mul_within {u U v V : Rat} (hu : -U ≤ u ∧ u ≤ U) (hv : -V ≤ v ∧ v ≤ V) :
    -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have hU : 0 ≤ U := by grind
  have hV : 0 ≤ V := by grind
  by_cases h : 0 ≤ u
  · have a := yield_product_monotone_in_one_input .weak .second hv.2 h
    have b := yield_product_monotone_in_one_input .weak .second hv.1 h
    have c := yield_product_monotone_in_one_input .weak .first hu.2 hV
    constructor <;> grind
  · have h' : 0 ≤ -u := by grind
    have a := yield_product_monotone_in_one_input .weak .second hv.2 h'
    have b := yield_product_monotone_in_one_input .weak .second hv.1 h'
    have c := yield_product_monotone_in_one_input .weak .first (show -u ≤ U by grind) hV
    constructor <;> grind

theorem sign_within {c : Rat} (hc : c = 1 ∨ c = 0 ∨ c = -1) {u U : Rat} (hu : -U ≤ u ∧ u ≤ U) :
    -U ≤ c * u ∧ c * u ≤ U := by
  rcases hc with h | h | h <;> subst h <;> constructor <;> grind

/-! ## Terms of the series: bounded, and moving slowly -/

theorem expTerm_le_of_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ k, expTerm x k ≤ expTerm y k
  | 0 => Rat.le_refl
  | k + 1 => by
    have ih := expTerm_le_of_le hx hxy k
    have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hw := inv_nonneg_of_pos hk
    have h1 : 0 ≤ x * ((k : Rat) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak hx hw
    have h2 : x * ((k : Rat) + 1)⁻¹ ≤ y * ((k : Rat) + 1)⁻¹ := yield_product_monotone_in_one_input .weak .first hxy hw
    have h3 := yield_product_monotone_in_one_input .weak .first ih h1
    have h4 := yield_product_monotone_in_one_input .weak .second h2 (Rat.le_trans (expTerm_nonneg hx k) ih)
    simp only [expTerm]
    exact Rat.le_trans h3 h4

/-- Inside [−M, M], each term sᵏ/k! is within Mᵏ/k! of 0. -/
theorem expTerm_within {s M : Rat} (hs : -M ≤ s ∧ s ≤ M) (k : Nat) :
    -expTerm M k ≤ expTerm s k ∧ expTerm s k ≤ expTerm M k := by
  have hsz : size s ≤ M := by unfold size; split <;> grind
  have hle := expTerm_le_of_le (size_nonneg s) hsz k
  have hn := expTerm_nonneg (size_nonneg s) k
  rcases expTerm_sign s k with h | h <;> rw [h] <;> constructor <;> grind

/-- **Terms move slowly**: for s, t in [−M, M] within d, the (k+1)-th terms are within d · Mᵏ/k!. -/
theorem expTerm_succ_close {s t M d : Rat} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ k, -(d * expTerm M k) ≤ expTerm s (k + 1) - expTerm t (k + 1) ∧
      expTerm s (k + 1) - expTerm t (k + 1) ≤ d * expTerm M k
  | 0 => by
    have e : ∀ x : Rat, expTerm x 1 = x := by
      intro x
      have h : (((0:Nat):Rat) + 1)⁻¹ = 1 := by decide +kernel
      show 1 * (x * (((0:Nat):Rat) + 1)⁻¹) = x
      rw [h]; grind
    rw [e, e]; simp only [expTerm]; constructor <;> grind
  | k + 1 => by
    have hM : 0 ≤ M := by grind
    have ih := expTerm_succ_close hs ht hd k
    have a := mul_within ih hs
    have b := mul_within (expTerm_within ht (k + 1)) hd
    have hk : (0 : Rat) < ((k + 1 : Nat) : Rat) + 1 := by have := Rat.natCast_nonneg (a := k + 1); grind
    have hw := inv_nonneg_of_pos hk
    have hwk : (((k + 1 : Nat) : Rat) + 1) * (((k + 1 : Nat) : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hk' : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hwk' : ((k : Rat) + 1) * ((k : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    -- Mᵏ/k! · M = (k + 1) · Mᵏ⁺¹/(k + 1)!
    have hstep : expTerm M k * M = ((k : Rat) + 1) * expTerm M (k + 1) := by
      simp only [expTerm]
      have : ((k : Rat) + 1) * (expTerm M k * (M * ((k : Rat) + 1)⁻¹)) =
        expTerm M k * M * (((k : Rat) + 1) * ((k : Rat) + 1)⁻¹) := by grind
      rw [this, hwk']; grind
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_cast
    -- the difference of the next terms is (the difference times s plus t's term times s − t) / (k + 2)
    have hid : expTerm s (k + 1 + 1) - expTerm t (k + 1 + 1) =
        ((expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t)) *
          (((k + 1 : Nat) : Rat) + 1)⁻¹ := by
      simp only [expTerm]; grind
    have hS : -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1))) ≤
          (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ∧
        (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ≤
          (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) := by
      have e : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) =
          d * expTerm M k * M + expTerm M (k + 1) * d := by
        rw [hcast]; have := congrArg (fun z => d * z) hstep; grind
      rw [e]; constructor <;> grind
    have m1 := yield_product_monotone_in_one_input .weak .first hS.1 hw
    have m2 := yield_product_monotone_in_one_input .weak .first hS.2 hw
    simp only [Strictness.bound, ProductInput.withFactor] at m1 m2
    have e2 : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : Rat) + 1)⁻¹ =
        d * expTerm M (k + 1) := by
      have : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : Rat) + 1)⁻¹ =
        d * expTerm M (k + 1) * ((((k + 1 : Nat) : Rat) + 1) * (((k + 1 : Nat) : Rat) + 1)⁻¹) := by grind
      rw [this, hwk]; grind
    rw [hid]
    constructor
    · have := m1; rw [show -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1))) *
        (((k + 1 : Nat) : Rat) + 1)⁻¹ = -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) *
        (((k + 1 : Nat) : Rat) + 1)⁻¹) by grind, e2] at this; exact this
    · rw [← e2]; exact m2

/-! ## The series: bounded, moving slowly, and settled past its start -/

/-- The first N terms of cos's series (c = cw) or sin's (c = sw) at s. -/
def seriesAt (c : Nat → Rat) (s : Rat) (N : Nat) : Rat := rsum (fun k => c k * expTerm s k) N

theorem seriesAt_succ (c : Nat → Rat) (s : Rat) (N : Nat) :
    seriesAt c s (N + 1) = seriesAt c s N + c N * expTerm s N := rfl

/-- One bound for every partial sum of exp M: the cut at the start (the rest halves). -/
def expBound (M : Rat) : Rat := expSum M (expStart M) + 2 * expTerm M (expStart M)

theorem expSum_le_expBound {M : Rat} (hM : 0 ≤ M) (N : Nat) : expSum M N ≤ expBound M := by
  unfold expBound
  have hE := expTerm_nonneg hM (expStart M)
  rcases Nat.lt_or_ge N (expStart M) with h | h
  · have := expSum_mono hM (Nat.le_of_lt h); grind
  · have := expSum_tail_le hM (Nat.le_refl (expStart M)) (N - expStart M)
    rw [show expStart M + (N - expStart M) = N by omega] at this; exact this

theorem expBound_nonneg {M : Rat} (hM : 0 ≤ M) : 0 ≤ expBound M := by
  have := expSum_le_expBound hM 0; simp only [expSum] at this; exact this

/-- **The series moves slowly**: for s, t in [−M, M] within d, the partial sums of cos (or sin) are within
    d · expBound M. -/
theorem series_close_of_points_close {c : Nat → Rat} (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1)
    {s t M d : Rat} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M) (hd : -d ≤ s - t ∧ s - t ≤ d) (N : Nat) :
    -(d * expBound M) ≤ seriesAt c s N - seriesAt c t N ∧ seriesAt c s N - seriesAt c t N ≤ d * expBound M := by
  have hM : 0 ≤ M := by grind
  have hd0 : 0 ≤ d := by grind
  have hB := expBound_nonneg hM
  have hdB := yield_product_keeps_sign_above_zero .weak hd0 hB
  -- the sums after N + 1 terms differ by at most d · (the first N terms of exp M)
  have key : ∀ N, -(d * expSum M N) ≤ seriesAt c s (N + 1) - seriesAt c t (N + 1) ∧
      seriesAt c s (N + 1) - seriesAt c t (N + 1) ≤ d * expSum M N := by
    intro N
    induction N with
    | zero => simp [seriesAt, rsum, expSum, expTerm] <;> grind
    | succ N ih =>
      rw [seriesAt_succ c s (N + 1), seriesAt_succ c t (N + 1)]
      have hterm := sign_within (hc (N + 1)) (expTerm_succ_close hs ht hd N)
      have e : c (N + 1) * expTerm s (N + 1) - c (N + 1) * expTerm t (N + 1) =
        c (N + 1) * (expTerm s (N + 1) - expTerm t (N + 1)) := by grind
      simp only [expSum]
      constructor <;> grind
  cases N with
  | zero => simp [seriesAt, rsum]; constructor <;> grind
  | succ N =>
    have h1 := key N
    have h2 := yield_product_monotone_in_one_input .weak .second (expSum_le_expBound hM N) hd0
    constructor <;> grind

/-- **Past the start the series is settled**: once K is past exp M's start, the first K + j terms at s in [−M, M]
    are within 2 · Mᴷ/K! of the first K. -/
theorem series_settled {c : Nat → Rat} (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) {s M : Rat}
    (hs : -M ≤ s ∧ s ≤ M) {K : Nat} (hK : expStart M ≤ K) (j : Nat) :
    -(2 * expTerm M K) ≤ seriesAt c s (K + j) - seriesAt c s K ∧
      seriesAt c s (K + j) - seriesAt c s K ≤ 2 * expTerm M K := by
  have hM : 0 ≤ M := by grind
  have key : ∀ j, -(2 * expTerm M K - 2 * expTerm M (K + j)) ≤ seriesAt c s (K + j) - seriesAt c s K ∧
      seriesAt c s (K + j) - seriesAt c s K ≤ 2 * expTerm M K - 2 * expTerm M (K + j) := by
    intro j
    induction j with
    | zero => simp <;> constructor <;> grind
    | succ j ih =>
      rw [show K + (j + 1) = (K + j) + 1 by omega, seriesAt_succ]
      have hterm := sign_within (hc (K + j)) (expTerm_within hs (K + j))
      have hh := expTerm_half hM (show expStart M ≤ K + j by omega)
      constructor <;> grind
  have := key j
  have := expTerm_nonneg hM (K + j)
  constructor <;> grind

/-! ## A number from cuts that never cross -/

/-- The largest of a 0, …, a n. -/
def runMax (a : Nat → Rat) : Nat → Rat
  | 0 => a 0
  | n + 1 => if runMax a n ≤ a (n + 1) then a (n + 1) else runMax a n

/-- The smallest of b 0, …, b n. -/
def runMin (b : Nat → Rat) : Nat → Rat
  | 0 => b 0
  | n + 1 => if b (n + 1) ≤ runMin b n then b (n + 1) else runMin b n

theorem le_runMax (a : Nat → Rat) : ∀ n k, k ≤ n → a k ≤ runMax a n
  | 0, k, h => by have : k = 0 := by omega
                  subst this; exact Rat.le_refl
  | n + 1, k, h => by
    have ih := le_runMax a n
    simp only [runMax]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by omega); split <;> grind
    · have : k = n + 1 := by omega
      subst this; split <;> grind

theorem runMax_le (a : Nat → Rat) {p : Rat} : ∀ n, (∀ k, k ≤ n → a k ≤ p) → runMax a n ≤ p
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := runMax_le a n (fun k hk => h k (by omega))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMax]; split <;> grind

theorem runMin_le (b : Nat → Rat) : ∀ n k, k ≤ n → runMin b n ≤ b k
  | 0, k, h => by have : k = 0 := by omega
                  subst this; exact Rat.le_refl
  | n + 1, k, h => by
    have ih := runMin_le b n
    simp only [runMin]
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · have := ih k (by omega); split <;> grind
    · have : k = n + 1 := by omega
      subst this; split <;> grind

theorem le_runMin (b : Nat → Rat) {p : Rat} : ∀ n, (∀ k, k ≤ n → p ≤ b k) → p ≤ runMin b n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := le_runMin b n (fun k hk => h k (by omega))
    have := h (n + 1) (Nat.le_refl _)
    simp only [runMin]; split <;> grind

/-- A number from cuts a k (below) and b j (above) that never cross and close in: the lower cut at step n is the
    largest a so far, the upper cut the smallest b so far. Familiar name: the completeness of nested intervals,
    here only for cuts already known to close (no choice, no limit taken). -/
def ofConsistentCuts (a b : Nat → Rat) (hab : ∀ k j, a k ≤ b j) (hw : ∀ ε : Rat, 0 < ε → ∃ k, b k - a k ≤ ε) :
    Bracket where
  lo := runMax a
  hi := runMin b
  lo_le_hi n := runMax_le a n (fun k _ => le_runMin b n (fun j _ => hab k j))
  lo_up n := runMax_le a n (fun k hk => le_runMax a (n + 1) k (by omega))
  hi_down n := le_runMin b n (fun k hk => runMin_le b (n + 1) k (by omega))
  narrows ε hε := by
    obtain ⟨k, hk⟩ := hw ε hε
    have := le_runMax a k k (Nat.le_refl k)
    have := runMin_le b k k (Nat.le_refl k)
    exact ⟨k, by grind⟩

/-- A fraction that sits between a k and b k for every k ≤ n is inside the step-n bracket. -/
theorem ofConsistentCuts_holds (a b : Nat → Rat) hab hw {n : Nat} {p : Rat}
    (h : ∀ k, k ≤ n → a k ≤ p ∧ p ≤ b k) : (ofConsistentCuts a b hab hw).Holds n p :=
  ⟨runMax_le a n (fun k hk => (h k hk).1), le_runMin b n (fun k hk => (h k hk).2)⟩

/-! ## cos and sin of a number -/

/-- A bound on the size of every cut of X: |lower cut at 0| + |upper cut at 0|. -/
def cutBound (X : Bracket) : Rat := size (X.lo 0) + size (X.hi 0)

theorem cutBound_within (X : Bracket) {n : Nat} {s : Rat} (hs : X.Holds n s) :
    -cutBound X ≤ s ∧ s ≤ cutBound X := by
  have a := X.lo_mono (Nat.zero_le n)
  have b := X.hi_anti (Nat.zero_le n)
  have := hs.1; have := hs.2
  unfold cutBound size
  constructor <;> split <;> split <;> grind

section TrigOfNumber

variable (c : Nat → Rat) (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) (X : Bracket)

/-- Cut k from below: the series at X's lower cut, to k + start terms, less the rest and less expBound times the
    bracket's width. -/
def trigLo (k : Nat) : Rat :=
  seriesAt c (X.lo k) (k + expStart (cutBound X)) - 2 * expTerm (cutBound X) (k + expStart (cutBound X))
    - expBound (cutBound X) * (X.hi k - X.lo k)

/-- Cut k from above: the same, plus. -/
def trigHi (k : Nat) : Rat :=
  seriesAt c (X.lo k) (k + expStart (cutBound X)) + 2 * expTerm (cutBound X) (k + expStart (cutBound X))
    + expBound (cutBound X) * (X.hi k - X.lo k)

include hc in
/-- **The partial sums sit between the cuts**: at any fraction s inside X's step-n bracket, the series to N terms
    (N at least n + start) lies between the cuts of every step k ≤ n. -/
theorem series_between_cuts {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) (k : Nat) (hk : k ≤ n) :
    trigLo c X k ≤ seriesAt c s N ∧ seriesAt c s N ≤ trigHi c X k := by
  have hu := cutBound_within X (holds_lo X k)
  have hs' := cutBound_within X hs
  have h1 := X.lo_mono hk
  have h2 := X.hi_anti hk
  have hs1 := hs.1; have hs2 := hs.2
  have hd : -(X.hi k - X.lo k) ≤ X.lo k - s ∧ X.lo k - s ≤ X.hi k - X.lo k := by constructor <;> grind
  have hclose := series_close_of_points_close hc hu hs' hd N
  have hset := series_settled hc hu (show expStart (cutBound X) ≤ k + expStart (cutBound X) by omega)
    (N - (k + expStart (cutBound X)))
  rw [show k + expStart (cutBound X) + (N - (k + expStart (cutBound X))) = N by omega] at hset
  unfold trigLo trigHi
  constructor <;> grind

include hc in
theorem trig_cuts_never_cross (k j : Nat) : trigLo c X k ≤ trigHi c X j := by
  have hs := holds_lo X (k + j)
  have a := series_between_cuts c hc X hs (Nat.le_refl _) k (by omega)
  have b := series_between_cuts c hc X hs (Nat.le_refl _) j (by omega)
  exact Rat.le_trans a.1 b.2

/-- Past exp M's start the terms never grow. -/
theorem expTerm_le_past_start {M : Rat} (hM : 0 ≤ M) {K : Nat} (hK : expStart M ≤ K) :
    ∀ d, expTerm M (K + d) ≤ expTerm M K
  | 0 => Rat.le_refl
  | d + 1 => by
    have ih := expTerm_le_past_start hM hK d
    have := expTerm_half hM (show expStart M ≤ K + d by omega)
    have := expTerm_nonneg hM (K + d + 1)
    rw [show K + (d + 1) = (K + d) + 1 by omega]; grind

/-- For every ε > 0, far enough past exp M's start, twice the term is at most ε. -/
theorem expTerm_eventually_le {M : Rat} (hM : 0 ≤ M) (N0 : Nat) {ε : Rat} (hε : 0 < ε) :
    ∃ N, N0 ≤ N ∧ expStart M ≤ N ∧ 2 * expTerm M N ≤ ε := by
  let S := expStart M
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm M (j + S))
    (fun j => by
      have := expTerm_half hM (show S ≤ j + S by omega)
      rw [show j + 1 + S = (j + S) + 1 by omega]; exact this)
    (ε / 2) (by grind)
  have := expTerm_le_past_start hM (show S ≤ j + S by omega) N0
  refine ⟨j + S + N0, by omega, by omega, ?_⟩
  grind

theorem trig_cuts_close (ε : Rat) (hε : 0 < ε) : ∃ k, trigHi c X k - trigLo c X k ≤ ε := by
  let M := cutBound X
  have hM : 0 ≤ M := Rat.add_nonneg (size_nonneg _) (size_nonneg _)
  have hB := expBound_nonneg hM
  obtain ⟨N, -, hN, hNε⟩ := expTerm_eventually_le hM 0 (show 0 < ε / 4 by grind)
  let δ := ε * (4 * (expBound M + 1))⁻¹
  have hδ : 0 < δ := yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict (by grind))
  have hδε : 4 * (expBound M + 1) * δ = ε := by
    have h1 : (4 * (expBound M + 1)) * (4 * (expBound M + 1))⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have : 4 * (expBound M + 1) * δ = ε * ((4 * (expBound M + 1)) * (4 * (expBound M + 1))⁻¹) := by
      simp only [δ]; grind
    rw [this, h1]; grind
  obtain ⟨j, hj⟩ := X.narrows δ hδ
  let k := N + j
  have hw := X.gap_anti (show j ≤ k by omega)
  have hw0 : 0 ≤ X.hi k - X.lo k := by have := X.lo_le_hi k; grind
  have hE := expTerm_le_past_start hM hN (j + expStart M)
  rw [show N + (j + expStart M) = k + expStart M by omega] at hE
  have hm := yield_product_monotone_in_one_input .weak .second (Rat.le_trans hw hj) hB
  have hδ0 := yield_weak_bound_from_strict_bound hδ
  refine ⟨k, ?_⟩
  unfold trigLo trigHi
  grind

/-- cos (c = cw) or sin (c = sw) of a number X, from cuts that never cross. -/
def trigOfNumber : Bracket :=
  ofConsistentCuts (trigLo c X) (trigHi c X) (trig_cuts_never_cross c hc X) (trig_cuts_close c X)

/-- **The partial sums sit inside the bracket**: at any fraction s inside X's step-n bracket, the series to N
    terms, N at least n + start, sits inside the step-n bracket of trigOfNumber X. -/
theorem trigOfNumber_holds {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (trigOfNumber c hc X).Holds n (seriesAt c s N) :=
  ofConsistentCuts_holds _ _ _ _ (fun k hk => series_between_cuts c hc X hs hN k hk)

end TrigOfNumber

/-- **cos of a number** X. -/
def cosOfNumber (X : Bracket) : Bracket := trigOfNumber cw cw_cases X

/-- **sin of a number** X. -/
def sinOfNumber (X : Bracket) : Bracket := trigOfNumber sw sw_cases X

theorem cosOfNumber_holds (X : Bracket) {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (cosOfNumber X).Holds n (rsum (cp s) N) :=
  trigOfNumber_holds cw cw_cases X hs hN

theorem sinOfNumber_holds (X : Bracket) {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (sinOfNumber X).Holds n (rsum (sp s) N) :=
  trigOfNumber_holds sw sw_cases X hs hN

/-! ## What cos and sin of a number keep -/

/-- A fraction as a number gets the old cos: cosOfNumber (ofRat t) = cos t. -/
theorem cosOfNumber_ofRat_equal (t : Rat) : cosOfNumber (ofRat t) ≈ cos t := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨N0, h⟩ := cos_holds t n
  let N := N0 + n + expStart (cutBound (ofRat t))
  exact ⟨rsum (cp t) N, cosOfNumber_holds _ (ofRat_holds t n) (by omega), h N (by omega)⟩

/-- A fraction as a number gets the old sin: sinOfNumber (ofRat t) = sin t. -/
theorem sinOfNumber_ofRat_equal (t : Rat) : sinOfNumber (ofRat t) ≈ sin t := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨N0, h⟩ := sin_holds t n
  let N := N0 + n + expStart (cutBound (ofRat t))
  exact ⟨rsum (sp t) N, sinOfNumber_holds _ (ofRat_holds t n) (by omega), h N (by omega)⟩

/-- Equal numbers get equal cos. -/
theorem cosOfNumber_congr {X Y : Bracket} (h : X ≈ Y) : cosOfNumber X ≈ cosOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  let N := n + expStart (cutBound X) + expStart (cutBound Y)
  exact ⟨rsum (cp s) N, cosOfNumber_holds X hX (by omega), cosOfNumber_holds Y hY (by omega)⟩

/-- Equal numbers get equal sin. -/
theorem sinOfNumber_congr {X Y : Bracket} (h : X ≈ Y) : sinOfNumber X ≈ sinOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  let N := n + expStart (cutBound X) + expStart (cutBound Y)
  exact ⟨rsum (sp s) N, sinOfNumber_holds X hX (by omega), sinOfNumber_holds Y hY (by omega)⟩

/-- **cos² + sin² = 1** for every number. -/
theorem cos_sq_add_sin_sq_of_number (X : Bracket) :
    add (mul (cosOfNumber X) (cosOfNumber X)) (mul (sinOfNumber X) (sinOfNumber X)) ≈ ofRat 1 := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  have hc : 0 ≤ size s + size s := Rat.add_nonneg (size_nonneg s) (size_nonneg s)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc (n + expStart (cutBound X)) hε
  have hcos := cosOfNumber_holds X (holds_lo X n) hM0
  have hsin := sinOfNumber_holds X (holds_lo X n) hM0
  have hg := cos_sin_gap_le s hMs
  refine ⟨_, 1, add_holds (mul_holds hcos hcos) (mul_holds hsin hsin), ofRat_holds 1 n, ?_, ?_⟩ <;> grind

/-- **cos (X + Y) = cos X · cos Y − sin X · sin Y** for numbers. -/
theorem cosOfNumber_add_equal (X Y : Bracket) :
    cosOfNumber (add X Y) ≈
      add (mul (cosOfNumber X) (cosOfNumber Y)) (neg (mul (sinOfNumber X) (sinOfNumber Y))) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  let t := Y.lo n
  have hc : 0 ≤ size s + size t := Rat.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := cosOfNumber_holds (add X Y) (add_holds (holds_lo X n) (holds_lo Y n)) (N := M) (by omega)
  have a := cosOfNumber_holds X (holds_lo X n) (N := M) (by omega)
  have b := cosOfNumber_holds Y (holds_lo Y n) (N := M) (by omega)
  have c := sinOfNumber_holds X (holds_lo X n) (N := M) (by omega)
  have d := sinOfNumber_holds Y (holds_lo Y n) (N := M) (by omega)
  have hpt : ∀ i j, cp s i * cp t j + (-1) * (sp s i * sp t j) = cw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).1]; grind
  have hg := combo_gap_le s t (-1) (cp s) (cp t) (sp s) (sp t) cw hpt cw_cases hMs
  have e : rsum (fun N => cw N * expTerm (s + t) N) M = rsum (cp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (neg_holds (mul_holds c d)), ?_, ?_⟩ <;> grind

/-- **sin (X + Y) = sin X · cos Y + cos X · sin Y** for numbers. -/
theorem sinOfNumber_add_equal (X Y : Bracket) :
    sinOfNumber (add X Y) ≈
      add (mul (sinOfNumber X) (cosOfNumber Y)) (mul (cosOfNumber X) (sinOfNumber Y)) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  let t := Y.lo n
  have hc : 0 ≤ size s + size t := Rat.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := sinOfNumber_holds (add X Y) (add_holds (holds_lo X n) (holds_lo Y n)) (N := M) (by omega)
  have a := sinOfNumber_holds X (holds_lo X n) (N := M) (by omega)
  have b := cosOfNumber_holds Y (holds_lo Y n) (N := M) (by omega)
  have c := cosOfNumber_holds X (holds_lo X n) (N := M) (by omega)
  have d := sinOfNumber_holds Y (holds_lo Y n) (N := M) (by omega)
  have hpt : ∀ i j, sp s i * cp t j + 1 * (cp s i * sp t j) = sw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).2]; grind
  have hg := combo_gap_le s t 1 (sp s) (cp t) (cp s) (sp t) sw hpt sw_cases hMs
  have e : rsum (fun N => sw N * expTerm (s + t) N) M = rsum (sp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (mul_holds c d), ?_, ?_⟩ <;> grind

end Moves.Limits.CosOfNumber
