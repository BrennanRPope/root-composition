/-
# cos and sin of a number (9.2.5.4.10)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_10__cos-of-a-number/

  The order set on Dec 13, 2026, to prove that π, built as a number, is where cos turns: cos (π/2) = 0, cos π = −1.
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

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-! The window bounds `mul_within` and `sign_within` and the term bounds `expTerm_le_of_le`, `expTerm_within` and
    `expTerm_succ_close` now live on the series-product page (9.2.5.4.4), where the integral of e^(−t) uses them too. -/

/-! ## The series: bounded, moving slowly, and settled past its start -/

/-- The first N terms of cos's series (c = cw) or sin's (c = sw) at s. -/
def seriesAt (c : Nat → α) (s : α) (N : Nat) : α := rsum (fun k => c k * expTerm s k) N

theorem seriesAt_succ (c : Nat → α) (s : α) (N : Nat) :
    seriesAt c s (N + 1) = seriesAt c s N + c N * expTerm s N := rfl

-- `expBound`, `expSum_le_expBound`, `expBound_nonneg`: the same definition and facts as `NumberCurves.expSumCeiling`,
-- `NumberCurves.expSum_le_ceiling` and `NumberCurves.expSumCeiling_nonneg` (page 9.2.5.4.16), kept there (one proof
-- per fact, Dec 18, 2026): every partial sum of exp M sits under the sum up to its start plus twice its start term.

/-- **The series moves slowly, term by term**: for s, t in [−M, M] within d, the sums of the first N + 1 terms of cos
    (or sin) at s and at t are within d times the first N terms of exp M. -/
theorem series_succ_close_of_points_close {c : Nat → α} (hc : ∀ n, -1 ≤ c n ∧ c n ≤ 1)
    {s t M d : α} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M) (hd : -d ≤ s - t ∧ s - t ≤ d) : ∀ N : Nat,
    -(d * expSum M N) ≤ seriesAt c s (N + 1) - seriesAt c t (N + 1) ∧
      seriesAt c s (N + 1) - seriesAt c t (N + 1) ≤ d * expSum M N := fun N =>
  within_of_start_within_of_steps_within (fun N => seriesAt c s (N + 1) - seriesAt c t (N + 1)) (fun N => d * expSum M N) N
    (by show -(d * 0) ≤ (0 + c 0 * 1) - (0 + c 0 * 1) ∧ (0 + c 0 * 1) - (0 + c 0 * 1) ≤ d * 0
        constructor <;> constructive_linarith)
    fun n _ => by
      have hterm := sign_within (hc (n + 1)) (expTerm_succ_close hs ht hd n)
      simp only [seriesAt_succ c _ (n + 1), expSum]
      constructor <;> constructive_linarith

/-- **The series moves slowly**: for s, t in [−M, M] within d, the partial sums of cos (or sin) are within
    d · `expSumCeiling M` (page 9.2.5.4.16). -/
theorem series_close_of_points_close {c : Nat → α} (hc : ∀ n, -1 ≤ c n ∧ c n ≤ 1)
    {s t M d : α} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M) (hd : -d ≤ s - t ∧ s - t ≤ d) (N : Nat) :
    -(d * NumberCurves.expSumCeiling M) ≤ seriesAt c s N - seriesAt c t N ∧
      seriesAt c s N - seriesAt c t N ≤ d * NumberCurves.expSumCeiling M := by
  have hM : 0 ≤ M := by constructive_linarith
  have hd0 : 0 ≤ d := by constructive_linarith
  have hB := NumberCurves.expSumCeiling_nonneg hM
  have hdB : 0 ≤ d * NumberCurves.expSumCeiling M := yield_product_keeps_sign_above_zero .weak hd0 hB
  cases N with
  | zero =>
    show -(d * NumberCurves.expSumCeiling M) ≤ (0 : α) - 0 ∧ (0 : α) - 0 ≤ d * NumberCurves.expSumCeiling M
    constructor <;> constructive_linarith
  | succ N =>
    have h1 := series_succ_close_of_points_close hc hs ht hd N
    have h2 : d * expSum M N ≤ d * NumberCurves.expSumCeiling M :=
      yield_product_monotone_in_one_input .weak .second (NumberCurves.expSum_le_ceiling hM N) hd0
    constructor <;> constructive_linarith

/-- **Past the start the series is settled**: once K is past exp M's start, the first K + j terms at s in [−M, M]
    are within 2 · Mᴷ/K! of the first K. -/
theorem series_settled {c : Nat → α} (hc : ∀ n, -1 ≤ c n ∧ c n ≤ 1) {s M : α}
    (hs : -M ≤ s ∧ s ≤ M) {K : Nat} (hK : expStart M ≤ K) (j : Nat) :
    -(2 * expTerm M K) ≤ seriesAt c s (K + j) - seriesAt c s K ∧
      seriesAt c s (K + j) - seriesAt c s K ≤ 2 * expTerm M K := by
  have hM : 0 ≤ M := by constructive_linarith
  have := within_of_start_within_of_steps_within (fun j => seriesAt c s (K + j) - seriesAt c s K)
    (fun j => 2 * expTerm M K - 2 * expTerm M (K + j)) j (by simp only [Nat.add_zero]; constructor <;> constructive_linarith)
    fun i _ => by
      have hterm := sign_within (hc (K + i)) (expTerm_within hs (K + i))
      have hh := expTerm_half hM (show expStart M ≤ K + i by constructive_linarith)
      simp only [← Nat.add_assoc, seriesAt_succ]
      constructor <;> constructive_linarith
  have := expTerm_nonneg hM (K + j)
  constructor <;> constructive_linarith

/-! The number from cuts that never cross (`runMax`, `runMin`, `ofConsistentCuts`) now lives on the equality page
    (9.2.5.4.3), where the integral of a number curve uses it too. -/

/-! ## cos and sin of a number -/

/-- A bound on the size of every cut of X: |lower cut at 0| + |upper cut at 0|. -/
def cutBound (X : Bracket α) : α := size (X.lo 0) + size (X.hi 0)

theorem cutBound_within (X : Bracket α) {n : Nat} {s : α} (hs : X.Holds n s) :
    -cutBound X ≤ s ∧ s ≤ cutBound X := by
  have a := X.lo_mono (Nat.zero_le n)
  have b := X.hi_anti (Nat.zero_le n)
  have := hs.1; have := hs.2
  unfold cutBound size
  constructor <;> split <;> split <;> constructive_linarith

section TrigOfNumber

variable (c : Nat → α) (hc : ∀ n, -1 ≤ c n ∧ c n ≤ 1) (X : Bracket α)

/-- Cut k from below: the series at X's lower cut, to k + start terms, less the rest and less `expSumCeiling` times the
    bracket's width. -/
def trigLo (k : Nat) : α :=
  seriesAt c (X.lo k) (k + expStart (cutBound X)) - 2 * expTerm (cutBound X) (k + expStart (cutBound X))
    - NumberCurves.expSumCeiling (cutBound X) * (X.hi k - X.lo k)

/-- Cut k from above: the same, plus. -/
def trigHi (k : Nat) : α :=
  seriesAt c (X.lo k) (k + expStart (cutBound X)) + 2 * expTerm (cutBound X) (k + expStart (cutBound X))
    + NumberCurves.expSumCeiling (cutBound X) * (X.hi k - X.lo k)

include hc in
/-- **The partial sums sit between the cuts**: at any fraction s inside X's step-n bracket, the series to N terms
    (N at least n + start) lies between the cuts of every step k ≤ n. -/
theorem series_between_cuts {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) (k : Nat) (hk : k ≤ n) :
    trigLo c X k ≤ seriesAt c s N ∧ seriesAt c s N ≤ trigHi c X k := by
  have hu := cutBound_within X (holds_lo X k)
  have hs' := cutBound_within X hs
  have h1 := X.lo_mono hk
  have h2 := X.hi_anti hk
  have hs1 := hs.1; have hs2 := hs.2
  have hd : -(X.hi k - X.lo k) ≤ X.lo k - s ∧ X.lo k - s ≤ X.hi k - X.lo k := by constructor <;> constructive_linarith
  have hclose := series_close_of_points_close hc hu hs' hd N
  have hset := series_settled hc hu (show expStart (cutBound X) ≤ k + expStart (cutBound X) by constructive_linarith)
    (N - (k + expStart (cutBound X)))
  rw [show k + expStart (cutBound X) + (N - (k + expStart (cutBound X))) = N by constructive_linarith] at hset
  unfold trigLo trigHi
  constructor <;> constructive_linarith

include hc in
theorem trig_cuts_never_cross (k j : Nat) : trigLo c X k ≤ trigHi c X j := by
  have hs := holds_lo X (k + j)
  have a := series_between_cuts c hc X hs (Nat.le_refl _) k (by constructive_linarith)
  have b := series_between_cuts c hc X hs (Nat.le_refl _) j (by constructive_linarith)
  exact OrderedFieldFacts.le_trans a.1 b.2

/-- Past exp M's start the terms never grow. -/
theorem expTerm_le_past_start {M : α} (hM : 0 ≤ M) {K : Nat} (hK : expStart M ≤ K) :
    ∀ d, expTerm M (K + d) ≤ expTerm M K := fun d =>
  le_of_start_le_of_steps_le (fun d => expTerm M (K + d)) (fun _ => expTerm M K) d OrderedFieldFacts.le_refl fun k _ => by
    have := expTerm_half hM (show expStart M ≤ K + k by constructive_linarith)
    have := expTerm_nonneg hM (K + k + 1)
    simp only [← Nat.add_assoc]; constructive_linarith

/-- For every ε > 0, far enough past exp M's start, twice the term is at most ε. -/
theorem expTerm_eventually_le {M : α} (hM : 0 ≤ M) (N0 : Nat) {ε : α} (hε : 0 < ε) :
    ∃ N, N0 ≤ N ∧ expStart M ≤ N ∧ 2 * expTerm M N ≤ ε := by
  let S := expStart M
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm M (j + S))
    (fun j => by
      have := expTerm_half hM (show S ≤ j + S by constructive_linarith)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by constructive_linarith)
  have := expTerm_le_past_start hM (show S ≤ j + S by constructive_linarith) N0
  refine ⟨j + S + N0, by constructive_linarith, by constructive_linarith, ?_⟩
  constructive_linarith

theorem trig_cuts_close (ε : α) (hε : 0 < ε) : ∃ k, trigHi c X k - trigLo c X k ≤ ε := by
  have hM : 0 ≤ cutBound X := OrderedFieldFacts.add_nonneg (size_nonneg _) (size_nonneg _)
  have hB := NumberCurves.expSumCeiling_nonneg hM
  have h01 := OrderedFieldFacts.zero_lt_one (α := α)
  obtain ⟨N, -, hN, hNε⟩ := expTerm_eventually_le hM 0 (show 0 < ε / 4 by constructive_linarith)
  have hpos : (0 : α) < 4 * (NumberCurves.expSumCeiling (cutBound X) + 1) := by constructive_linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ε * (4 * (NumberCurves.expSumCeiling (cutBound X) + 1))⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict hpos)
  have hδε : 4 * (NumberCurves.expSumCeiling (cutBound X) + 1) * δ = ε := by
    have h1 : (4 * (NumberCurves.expSumCeiling (cutBound X) + 1)) * (4 * (NumberCurves.expSumCeiling (cutBound X) + 1))⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hpos)
    have : 4 * (NumberCurves.expSumCeiling (cutBound X) + 1) * δ =
        ε * ((4 * (NumberCurves.expSumCeiling (cutBound X) + 1)) * (4 * (NumberCurves.expSumCeiling (cutBound X) + 1))⁻¹) := by
      rw [hδdef]; constructive_ring
    rw [this, h1]; constructive_ring
  obtain ⟨j, hj⟩ := X.narrows δ hδ
  obtain ⟨k, hk⟩ : ∃ k, k = N + j := ⟨_, rfl⟩
  have hw := X.gap_anti (show j ≤ k by constructive_linarith)
  have hw0 : 0 ≤ X.hi k - X.lo k := by have := X.lo_le_hi k; constructive_linarith
  have hE := expTerm_le_past_start hM hN (j + expStart (cutBound X))
  rw [show N + (j + expStart (cutBound X)) = k + expStart (cutBound X) by constructive_linarith] at hE
  have hm : NumberCurves.expSumCeiling (cutBound X) * (X.hi k - X.lo k) ≤ NumberCurves.expSumCeiling (cutBound X) * δ :=
    yield_product_monotone_in_one_input .weak .second (OrderedFieldFacts.le_trans hw hj) hB
  have hδ0 := yield_weak_bound_from_strict_bound hδ
  refine ⟨k, ?_⟩
  unfold trigLo trigHi
  constructive_linarith

/-- Σ cₙXⁿ/n! for a number X, with every coefficient cₙ between −1 and 1, from cuts that never cross: cos for c = cw, sin for c = sw,
    e^X for cₙ = 1, the area under e^(Xt) from 0 to 1 for cₙ = 1/(n + 1). -/
def trigOfNumber : Bracket α :=
  ofConsistentCuts (trigLo c X) (trigHi c X) (trig_cuts_never_cross c hc X) (trig_cuts_close c X)

/-- **The partial sums sit inside the bracket**: at any fraction s inside X's step-n bracket, the series to N
    terms, N at least n + start, sits inside the step-n bracket of trigOfNumber X. -/
theorem trigOfNumber_holds {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (trigOfNumber c hc X).Holds n (seriesAt c s N) :=
  ofConsistentCuts_holds _ _ _ _ (fun k hk => series_between_cuts c hc X hs hN k hk)

end TrigOfNumber

theorem neg_one_le_cw_and_le_one (n : Nat) : -1 ≤ (cw n : α) ∧ (cw n : α) ≤ 1 := neg_one_le_and_le_one_of_eq (cw_cases n)

theorem neg_one_le_sw_and_le_one (n : Nat) : -1 ≤ (sw n : α) ∧ (sw n : α) ≤ 1 := neg_one_le_and_le_one_of_eq (sw_cases n)

/-- **cos of a number** X. -/
def cosOfNumber (X : Bracket α) : Bracket α := trigOfNumber cw neg_one_le_cw_and_le_one X

/-- **sin of a number** X. -/
def sinOfNumber (X : Bracket α) : Bracket α := trigOfNumber sw neg_one_le_sw_and_le_one X

theorem cosOfNumber_holds (X : Bracket α) {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (cosOfNumber X).Holds n (rsum (cp s) N) :=
  trigOfNumber_holds cw neg_one_le_cw_and_le_one X hs hN

theorem sinOfNumber_holds (X : Bracket α) {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (sinOfNumber X).Holds n (rsum (sp s) N) :=
  trigOfNumber_holds sw neg_one_le_sw_and_le_one X hs hN

/-! ## What cos and sin of a number keep -/

/-- A fraction as a number gets the old cos: cosOfNumber (ofRat t) = cos t. -/
theorem cosOfNumber_ofRat_equal (t : α) : cosOfNumber (ofRat t) ≈ cos t := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨N0, h⟩ := cos_holds t n
  obtain ⟨N, hNdef⟩ : ∃ N, N = N0 + n + expStart (cutBound (ofRat t)) := ⟨_, rfl⟩
  exact ⟨rsum (cp t) N, cosOfNumber_holds _ (ofRat_holds t n) (by constructive_linarith), h N (by constructive_linarith)⟩

/-- A fraction as a number gets the old sin: sinOfNumber (ofRat t) = sin t. -/
theorem sinOfNumber_ofRat_equal (t : α) : sinOfNumber (ofRat t) ≈ sin t := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨N0, h⟩ := sin_holds t n
  obtain ⟨N, hNdef⟩ : ∃ N, N = N0 + n + expStart (cutBound (ofRat t)) := ⟨_, rfl⟩
  exact ⟨rsum (sp t) N, sinOfNumber_holds _ (ofRat_holds t n) (by constructive_linarith), h N (by constructive_linarith)⟩

/-- Equal numbers get equal cos. -/
theorem cosOfNumber_congr {X Y : Bracket α} (h : X ≈ Y) : cosOfNumber X ≈ cosOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  obtain ⟨N, hNdef⟩ : ∃ N, N = n + expStart (cutBound X) + expStart (cutBound Y) := ⟨_, rfl⟩
  exact ⟨rsum (cp s) N, cosOfNumber_holds X hX (by constructive_linarith), cosOfNumber_holds Y hY (by constructive_linarith)⟩

/-- Equal numbers get equal sin. -/
theorem sinOfNumber_congr {X Y : Bracket α} (h : X ≈ Y) : sinOfNumber X ≈ sinOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  obtain ⟨N, hNdef⟩ : ∃ N, N = n + expStart (cutBound X) + expStart (cutBound Y) := ⟨_, rfl⟩
  exact ⟨rsum (sp s) N, sinOfNumber_holds X hX (by constructive_linarith), sinOfNumber_holds Y hY (by constructive_linarith)⟩

/-- **cos² + sin² = 1** for every number. -/
theorem cos_sq_add_sin_sq_of_number (X : Bracket α) :
    add (mul (cosOfNumber X) (cosOfNumber X)) (mul (sinOfNumber X) (sinOfNumber X)) ≈ ofRat (1 : α) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨s, hsX⟩ : ∃ s, X.Holds n s := ⟨_, holds_lo X n⟩
  have hc : 0 ≤ size s + size s := OrderedFieldFacts.add_nonneg (size_nonneg s) (size_nonneg s)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc (n + expStart (cutBound X)) hε
  have hcos := cosOfNumber_holds X hsX hM0
  have hsin := sinOfNumber_holds X hsX hM0
  have hg := cos_sin_gap_le s hMs
  refine ⟨_, 1, add_holds (mul_holds hcos hcos) (mul_holds hsin hsin), ofRat_holds 1 n, ?_, ?_⟩ <;> constructive_linarith

/-- **cos (X + Y) = cos X · cos Y − sin X · sin Y** for numbers. -/
theorem cosOfNumber_add_equal (X Y : Bracket α) :
    cosOfNumber (add X Y) ≈
      add (mul (cosOfNumber X) (cosOfNumber Y)) (neg (mul (sinOfNumber X) (sinOfNumber Y))) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨s, hsX⟩ : ∃ s, X.Holds n s := ⟨_, holds_lo X n⟩
  obtain ⟨t, htY⟩ : ∃ t, Y.Holds n t := ⟨_, holds_lo Y n⟩
  have hc : 0 ≤ size s + size t := OrderedFieldFacts.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := cosOfNumber_holds (add X Y) (add_holds hsX htY) (N := M) (by constructive_linarith)
  have a := cosOfNumber_holds X hsX (N := M) (by constructive_linarith)
  have b := cosOfNumber_holds Y htY (N := M) (by constructive_linarith)
  have c := sinOfNumber_holds X hsX (N := M) (by constructive_linarith)
  have d := sinOfNumber_holds Y htY (N := M) (by constructive_linarith)
  have hpt : ∀ i j, cp s i * cp t j + (-1) * (sp s i * sp t j) = cw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).1]; constructive_linarith
  have hg := combo_gap_le s t (-1) (cp s) (cp t) (sp s) (sp t) cw hpt cw_cases hMs
  have e : rsum (fun N => cw N * expTerm (s + t) N) M = rsum (cp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (neg_holds (mul_holds c d)), ?_, ?_⟩ <;> constructive_linarith

/-- **sin (X + Y) = sin X · cos Y + cos X · sin Y** for numbers. -/
theorem sinOfNumber_add_equal (X Y : Bracket α) :
    sinOfNumber (add X Y) ≈
      add (mul (sinOfNumber X) (cosOfNumber Y)) (mul (cosOfNumber X) (sinOfNumber Y)) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨s, hsX⟩ : ∃ s, X.Holds n s := ⟨_, holds_lo X n⟩
  obtain ⟨t, htY⟩ : ∃ t, Y.Holds n t := ⟨_, holds_lo Y n⟩
  have hc : 0 ≤ size s + size t := OrderedFieldFacts.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := sinOfNumber_holds (add X Y) (add_holds hsX htY) (N := M) (by constructive_linarith)
  have a := sinOfNumber_holds X hsX (N := M) (by constructive_linarith)
  have b := cosOfNumber_holds Y htY (N := M) (by constructive_linarith)
  have c := cosOfNumber_holds X hsX (N := M) (by constructive_linarith)
  have d := sinOfNumber_holds Y htY (N := M) (by constructive_linarith)
  have hpt : ∀ i j, sp s i * cp t j + 1 * (cp s i * sp t j) = sw (i + j) * (expTerm s i * expTerm t j) := by
    intro i j; unfold cp sp; rw [(cw_sw_add i j).2]; constructive_linarith
  have hg := combo_gap_le s t 1 (sp s) (cp t) (cp s) (sp t) sw hpt sw_cases hMs
  have e : rsum (fun N => sw N * expTerm (s + t) N) M = rsum (sp (s + t)) M := rfl
  rw [e] at hg
  refine ⟨_, _, hst, add_holds (mul_holds a b) (mul_holds c d), ?_, ?_⟩ <;> constructive_linarith

end Generic

end Moves.Limits.CosOfNumber
