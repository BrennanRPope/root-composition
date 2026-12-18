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

/-! The window bounds `mul_within` and `sign_within` and the term bounds `expTerm_le_of_le`, `expTerm_within` and
    `expTerm_succ_close` now live on the series-product page (9.2.5.4.4), where the integral of e^(−t) uses them too. -/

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
    rw [show expStart M + (N - expStart M) = N by constructive_linarith] at this; exact this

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
      rw [show K + (j + 1) = (K + j) + 1 by constructive_linarith, seriesAt_succ]
      have hterm := sign_within (hc (K + j)) (expTerm_within hs (K + j))
      have hh := expTerm_half hM (show expStart M ≤ K + j by constructive_linarith)
      constructor <;> grind
  have := key j
  have := expTerm_nonneg hM (K + j)
  constructor <;> grind

/-! The number from cuts that never cross (`runMax`, `runMin`, `ofConsistentCuts`) now lives on the equality page
    (9.2.5.4.3), where the integral of a number curve uses it too. -/

/-! ## cos and sin of a number -/

/-- A bound on the size of every cut of X: |lower cut at 0| + |upper cut at 0|. -/
def cutBound (X : Bracket Rat) : Rat := size (X.lo 0) + size (X.hi 0)

theorem cutBound_within (X : Bracket Rat) {n : Nat} {s : Rat} (hs : X.Holds n s) :
    -cutBound X ≤ s ∧ s ≤ cutBound X := by
  have a := X.lo_mono (Nat.zero_le n)
  have b := X.hi_anti (Nat.zero_le n)
  have := hs.1; have := hs.2
  unfold cutBound size
  constructor <;> split <;> split <;> grind

section TrigOfNumber

variable (c : Nat → Rat) (hc : ∀ n, c n = 1 ∨ c n = 0 ∨ c n = -1) (X : Bracket Rat)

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
  have hset := series_settled hc hu (show expStart (cutBound X) ≤ k + expStart (cutBound X) by constructive_linarith)
    (N - (k + expStart (cutBound X)))
  rw [show k + expStart (cutBound X) + (N - (k + expStart (cutBound X))) = N by constructive_linarith] at hset
  unfold trigLo trigHi
  constructor <;> grind

include hc in
theorem trig_cuts_never_cross (k j : Nat) : trigLo c X k ≤ trigHi c X j := by
  have hs := holds_lo X (k + j)
  have a := series_between_cuts c hc X hs (Nat.le_refl _) k (by constructive_linarith)
  have b := series_between_cuts c hc X hs (Nat.le_refl _) j (by constructive_linarith)
  exact Rat.le_trans a.1 b.2

/-- Past exp M's start the terms never grow. -/
theorem expTerm_le_past_start {M : Rat} (hM : 0 ≤ M) {K : Nat} (hK : expStart M ≤ K) :
    ∀ d, expTerm M (K + d) ≤ expTerm M K
  | 0 => Rat.le_refl
  | d + 1 => by
    have ih := expTerm_le_past_start hM hK d
    have := expTerm_half hM (show expStart M ≤ K + d by constructive_linarith)
    have := expTerm_nonneg hM (K + d + 1)
    rw [show K + (d + 1) = (K + d) + 1 by constructive_linarith]; grind

/-- For every ε > 0, far enough past exp M's start, twice the term is at most ε. -/
theorem expTerm_eventually_le {M : Rat} (hM : 0 ≤ M) (N0 : Nat) {ε : Rat} (hε : 0 < ε) :
    ∃ N, N0 ≤ N ∧ expStart M ≤ N ∧ 2 * expTerm M N ≤ ε := by
  let S := expStart M
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm M (j + S))
    (fun j => by
      have := expTerm_half hM (show S ≤ j + S by constructive_linarith)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by grind)
  have := expTerm_le_past_start hM (show S ≤ j + S by constructive_linarith) N0
  refine ⟨j + S + N0, by constructive_linarith, by constructive_linarith, ?_⟩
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
def trigOfNumber : Bracket Rat :=
  ofConsistentCuts (trigLo c X) (trigHi c X) (trig_cuts_never_cross c hc X) (trig_cuts_close c X)

/-- **The partial sums sit inside the bracket**: at any fraction s inside X's step-n bracket, the series to N
    terms, N at least n + start, sits inside the step-n bracket of trigOfNumber X. -/
theorem trigOfNumber_holds {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (trigOfNumber c hc X).Holds n (seriesAt c s N) :=
  ofConsistentCuts_holds _ _ _ _ (fun k hk => series_between_cuts c hc X hs hN k hk)

end TrigOfNumber

/-- **cos of a number** X. -/
def cosOfNumber (X : Bracket Rat) : Bracket Rat := trigOfNumber cw cw_cases X

/-- **sin of a number** X. -/
def sinOfNumber (X : Bracket Rat) : Bracket Rat := trigOfNumber sw sw_cases X

theorem cosOfNumber_holds (X : Bracket Rat) {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (cosOfNumber X).Holds n (rsum (cp s) N) :=
  trigOfNumber_holds cw cw_cases X hs hN

theorem sinOfNumber_holds (X : Bracket Rat) {n : Nat} {s : Rat} (hs : X.Holds n s) {N : Nat}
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
theorem cosOfNumber_congr {X Y : Bracket Rat} (h : X ≈ Y) : cosOfNumber X ≈ cosOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  let N := n + expStart (cutBound X) + expStart (cutBound Y)
  exact ⟨rsum (cp s) N, cosOfNumber_holds X hX (by omega), cosOfNumber_holds Y hY (by omega)⟩

/-- Equal numbers get equal sin. -/
theorem sinOfNumber_congr {X Y : Bracket Rat} (h : X ≈ Y) : sinOfNumber X ≈ sinOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  let N := n + expStart (cutBound X) + expStart (cutBound Y)
  exact ⟨rsum (sp s) N, sinOfNumber_holds X hX (by omega), sinOfNumber_holds Y hY (by omega)⟩

/-- **cos² + sin² = 1** for every number. -/
theorem cos_sq_add_sin_sq_of_number (X : Bracket Rat) :
    add (mul (cosOfNumber X) (cosOfNumber X)) (mul (sinOfNumber X) (sinOfNumber X)) ≈ ofRat (1 : Rat) := by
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
theorem cosOfNumber_add_equal (X Y : Bracket Rat) :
    cosOfNumber (add X Y) ≈
      add (mul (cosOfNumber X) (cosOfNumber Y)) (neg (mul (sinOfNumber X) (sinOfNumber Y))) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  let t := Y.lo n
  have hc : 0 ≤ size s + size t := Rat.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := cosOfNumber_holds (add X Y) (add_holds (holds_lo X n) (holds_lo Y n)) (N := M) (by constructive_linarith)
  have a := cosOfNumber_holds X (holds_lo X n) (N := M) (by constructive_linarith)
  have b := cosOfNumber_holds Y (holds_lo Y n) (N := M) (by constructive_linarith)
  have c := sinOfNumber_holds X (holds_lo X n) (N := M) (by constructive_linarith)
  have d := sinOfNumber_holds Y (holds_lo Y n) (N := M) (by constructive_linarith)
  have hpt : ∀ i j, cp s i * cp t j + (-1) * (sp s i * sp t j) = cw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).1]; grind
  have hg := combo_gap_le s t (-1) (cp s) (cp t) (sp s) (sp t) cw hpt cw_cases hMs
  have e : rsum (fun N => cw N * expTerm (s + t) N) M = rsum (cp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (neg_holds (mul_holds c d)), ?_, ?_⟩ <;> grind

/-- **sin (X + Y) = sin X · cos Y + cos X · sin Y** for numbers. -/
theorem sinOfNumber_add_equal (X Y : Bracket Rat) :
    sinOfNumber (add X Y) ≈
      add (mul (sinOfNumber X) (cosOfNumber Y)) (mul (cosOfNumber X) (sinOfNumber Y)) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  let t := Y.lo n
  have hc : 0 ≤ size s + size t := Rat.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := sinOfNumber_holds (add X Y) (add_holds (holds_lo X n) (holds_lo Y n)) (N := M) (by constructive_linarith)
  have a := sinOfNumber_holds X (holds_lo X n) (N := M) (by constructive_linarith)
  have b := cosOfNumber_holds Y (holds_lo Y n) (N := M) (by constructive_linarith)
  have c := cosOfNumber_holds X (holds_lo X n) (N := M) (by constructive_linarith)
  have d := sinOfNumber_holds Y (holds_lo Y n) (N := M) (by constructive_linarith)
  have hpt : ∀ i j, sp s i * cp t j + 1 * (cp s i * sp t j) = sw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).2]; grind
  have hg := combo_gap_le s t 1 (sp s) (cp t) (cp s) (sp t) sw hpt sw_cases hMs
  have e : rsum (fun N => sw N * expTerm (s + t) N) M = rsum (sp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (mul_holds c d), ?_, ?_⟩ <;> grind

end Moves.Limits.CosOfNumber
