/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_5__Sin: sin, and cos² + sin² = 1 (tree 9.2.5.4.5)

  Brennan, Dec 12, 2026: "Build sin next".

  sin t is the alternating sum of the odd terms of exp t's series, t − t³/3! + t⁵/5! − …, built for t ≥ 0 by the
  alternating builder of page 9.2.5.4.1 and turned over for t < 0 (sin (−t) = −sin t).

  cos² t + sin² t = 1 by the series product of page 9.2.5.4.4. Write cos and sin as the even and odd parts of
  exp t's series, with sign patterns 1, 0, −1, 0, … and 0, 1, 0, −1, …. Squaring and adding, the pairs on the
  diagonal i + j = N carry one sign cw N · (−1)ⁱ, so the diagonal is cw N · tᴺ times Σ (−1)ⁱ/i! · 1/j!, which is
  the N-th term of exp (−1 + 1) = exp 0: 1 at N = 0 and 0 after. The corners are at most those for |t|, |t|, which
  shrink as on page 9.2.5.4.4.

  * `sin`, `sin_one_four_places`.
  * `Trig.diag_cos_sin`: the diagonals of cos² + sin² vanish past the first.
  * `Trig.cos_sin_gap_le`: (first M of cos)² + (first M of sin)² is within 2 · (2|t|)ᴹ/M! of 1.
  * `cos_sq_add_sin_sq_equal_one`, by **yield equal by close points at every step**.

  Known math: the sine series (Newton, 1669; Madhava earlier); sin² + cos² = 1 from the series by the Cauchy
  product, or from exp(it)·exp(−it) = 1. Mathlib: `Real.sin`, `Real.sin_sq_add_cos_sq`. Ours: the same on
  brackets of fractions in core Lean, with no complex numbers: the sign patterns stand in for powers of i.
  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits

open Bracket BracketComputableReals Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct

/-! ## sin -/

/-- The k-th size of sin t: t^(2k+1)/(2k+1)!, the odd terms of exp t's series. -/
def sinTerm (t : Rat) (k : Nat) : Rat := expTerm t (2 * k + 1)

/-- sin t for t ≥ 0: an alternating series whose first 2K sizes are added exactly, K = exp t's start. -/
def sinOfNonneg (t : Rat) (ht : 0 ≤ t) : Bracket Rat :=
  ofAlternatingFrom (sinTerm t) (expStart t) (fun i => show 0 ≤ sinTerm t (2 * expStart t + i) from expTerm_nonneg ht _)
    (fun i => by
      show expTerm t (2 * (2 * expStart t + (i + 1)) + 1) * 2 ≤ expTerm t (2 * (2 * expStart t + i) + 1)
      have h1 := expTerm_half ht (show expStart t ≤ 2 * (2 * expStart t + i) + 1 by constructive_linarith)
      have h2 := expTerm_half ht (show expStart t ≤ 2 * (2 * expStart t + i) + 1 + 1 by constructive_linarith)
      have h0 := expTerm_nonneg ht (2 * (2 * expStart t + i) + 1 + 1)
      rw [show 2 * (2 * expStart t + (i + 1)) + 1 = 2 * (2 * expStart t + i) + 1 + 1 + 1 by constructive_linarith]
      grind)

/-- **sin t** for every fraction t: sin (−t) = −sin t, so a negative t takes the bracket of −t, turned over. -/
def sin (t : Rat) : Bracket Rat :=
  if h : 0 ≤ t then sinOfNonneg t h else neg (sinOfNonneg (-t) (by grind))

/-- sin 1 to four places: 0.8414 ≤ sin 1 ≤ 0.8415 (sin 1 = 0.84147…). -/
theorem sin_one_four_places : ofRat (8414 / 10000 : Rat) ≤ sin 1 ∧ sin 1 ≤ ofRat (8415 / 10000 : Rat) := by
  have h1 : (0 : Rat) ≤ 1 := by decide
  simp only [sin, h1, ↓reduceDIte]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (8414 / 10000 : Rat) ≤ altSum (sinTerm 1) (2 * expStart (1 : Rat) + 2 * 3) := by decide +kernel
    have := (sinOfNonneg 1 h1).lo_le_hi_any 3 m
    have hl : (sinOfNonneg 1 h1).lo 3 = altSum (sinTerm 1) (2 * expStart (1 : Rat) + 2 * 3) := ofAlternatingFrom_lo _ _ _ _ 3
    rw [hl] at this
    exact Rat.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (sinTerm 1) (2 * expStart (1 : Rat) + (2 * 3 + 1)) ≤ (8415 / 10000 : Rat) := by decide +kernel
    have := (sinOfNonneg 1 h1).lo_le_hi_any m 3
    have hh : (sinOfNonneg 1 h1).hi 3 = altSum (sinTerm 1) (2 * expStart (1 : Rat) + (2 * 3 + 1)) :=
      ofAlternatingFrom_hi _ _ _ _ 3
    rw [hh] at this
    exact Rat.le_trans this hu

namespace Trig

/-! ## Signs that repeat: 1, −1, … and the cos and sin patterns 1, 0, −1, 0 and 0, 1, 0, −1 -/

/-- (−1)ⁿ. -/
def sg : Nat → Rat
  | 0 => 1
  | n + 1 => -sg n

/-- cos's pattern 1, 0, −1, 0, … (the real part of iⁿ). -/
def cw : Nat → Rat
  | 0 => 1
  | 1 => 0
  | n + 2 => -cw n

/-- sin's pattern 0, 1, 0, −1, … (the imaginary part of iⁿ). -/
def sw : Nat → Rat
  | 0 => 0
  | 1 => 1
  | n + 2 => -sw n

theorem cw_succ : ∀ j, cw (j + 1) = -sw j
  | 0 => by simp [cw, sw]
  | 1 => by simp [cw, sw]
  | j + 2 => by
    show -cw (j + 1) = -(-sw j)
    rw [cw_succ j]

theorem sw_succ : ∀ j, sw (j + 1) = cw j
  | 0 => by simp [cw, sw]
  | 1 => by simp [cw, sw]
  | j + 2 => by
    show -sw (j + 1) = -cw j
    rw [sw_succ j]

theorem sg_two (n : Nat) : sg (n + 2) = sg n := by simp [sg]

/-- The angle-difference pattern: cw i · cw j + sw i · sw j = cw (i + j) · (−1)ⁱ. -/
theorem cw_mul_add : ∀ i j, cw i * cw j + sw i * sw j = cw (i + j) * sg i
  | 0, j => by simp [cw, sw, sg] <;> grind
  | 1, j => by
    rw [show 1 + j = j + 1 by constructive_linarith, cw_succ j]; simp [cw, sw, sg] <;> grind
  | i + 2, j => by
    have ih := cw_mul_add i j
    rw [show i + 2 + j = (i + j) + 2 by constructive_linarith, sg_two]
    show -cw i * cw j + -sw i * sw j = -cw (i + j) * sg i
    grind

theorem cw_cases : ∀ n, cw n = 1 ∨ cw n = 0 ∨ cw n = -1
  | 0 => by simp [cw]
  | 1 => by simp [cw]
  | n + 2 => by
    show -cw n = 1 ∨ -cw n = 0 ∨ -cw n = -1
    rcases cw_cases n with h | h | h <;> rw [h] <;> decide +kernel

theorem sg_cases : ∀ n, sg n = 1 ∨ sg n = -1
  | 0 => by simp [sg]
  | n + 1 => by
    show -sg n = 1 ∨ -sg n = -1
    rcases sg_cases n with h | h <;> rw [h] <;> decide +kernel

theorem pow_eq_sg : ∀ n, ((-1 : Rat)) ^ n = sg n
  | 0 => by simp [sg]
  | n + 1 => by rw [view_as_power_with_one_factor_split_off, pow_eq_sg n]; simp [sg] <;> grind

theorem cw_even : ∀ k, cw (2 * k) = sg k
  | 0 => by simp [cw, sg]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by constructive_linarith]
    show -cw (2 * k) = -sg k
    rw [cw_even k]

theorem cw_odd (k : Nat) : cw (2 * k + 1) = 0 := by
  rw [cw_succ]
  induction k with
  | zero => simp [sw]
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by constructive_linarith]; show -(-sw (2 * k)) = 0; grind

theorem sw_odd (k : Nat) : sw (2 * k + 1) = sg k := by rw [sw_succ, cw_even]

theorem sw_even (k : Nat) : sw (2 * k) = 0 := by
  cases k with
  | zero => simp [sw]
  | succ k => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by constructive_linarith, sw_succ, cw_odd]

theorem sw_mul_sg : ∀ n, sw n * sg n = -sw n
  | 0 => by simp [sw, sg]
  | 1 => by simp [sw, sg]
  | n + 2 => by
    have ih := sw_mul_sg n
    rw [sg_two]; show -sw n * sg n = -(-sw n); grind

/-! ## Powers and the terms of exp -/

/-- tⁿ. -/
def pw (t : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => pw t n * t

theorem pw_add (t : Rat) (i : Nat) : ∀ j, pw t (i + j) = pw t i * pw t j
  | 0 => by simp [pw]
  | j + 1 => by
    rw [show i + (j + 1) = (i + j) + 1 by constructive_linarith]
    simp only [pw]; rw [pw_add t i j]; grind

theorem expTerm_eq_pw (t : Rat) : ∀ n, expTerm t n = pw t n * expTerm (1 : Rat) n
  | 0 => by simp [expTerm, pw]
  | n + 1 => by
    simp only [expTerm, pw]; rw [expTerm_eq_pw t n]; grind

theorem expTerm_neg_sg (y : Rat) : ∀ n, expTerm (-y) n = sg n * expTerm y n
  | 0 => by simp [expTerm, sg]
  | n + 1 => by
    simp only [expTerm, sg]; rw [expTerm_neg_sg y n]; grind

theorem expTerm_zero_succ (n : Nat) : expTerm (0 : Rat) (n + 1) = 0 := by
  simp only [expTerm]; grind

/-! ## cos and sin as the even and odd parts of exp t's series -/

/-- cos's n-th term: cw n · tⁿ/n! (zero for odd n). -/
def cp (t : Rat) (n : Nat) : Rat := cw n * expTerm t n

/-- sin's n-th term: sw n · tⁿ/n! (zero for even n). -/
def sp (t : Rat) (n : Nat) : Rat := sw n * expTerm t n

/-- Each pair of terms: cos's i-th times cos's j-th plus sin's i-th times sin's j-th is
    cw (i + j) · t^(i+j) · ((−1)ⁱ/i! · 1/j!). -/
theorem pair_eq (t : Rat) (i j : Nat) :
    cp t i * cp t j + sp t i * sp t j = (cw (i + j) * pw t (i + j)) * (expTerm (-1 : Rat) i * expTerm (1 : Rat) j) := by
  have h := cw_mul_add i j
  unfold cp sp
  rw [expTerm_eq_pw t i, expTerm_eq_pw t j, pw_add, expTerm_neg_sg]
  have e : cw i * (pw t i * expTerm (1 : Rat) i) * (cw j * (pw t j * expTerm (1 : Rat) j)) +
      sw i * (pw t i * expTerm (1 : Rat) i) * (sw j * (pw t j * expTerm (1 : Rat) j)) =
      (cw i * cw j + sw i * sw j) * (pw t i * pw t j * (expTerm (1 : Rat) i * expTerm (1 : Rat) j)) := by grind
  rw [e, h]; grind

/-- **The diagonals of cos² + sin² vanish past the first**: Σ over i + j = N of the pairs is 1 at N = 0 and 0 after,
    because Σ (−1)ⁱ/i! · 1/j! over i + j = N is the N-th term of exp (−1 + 1) = exp (0 : Rat) (the series product). -/
theorem diag_cos_sin (t : Rat) (N : Nat) :
    diag (cp t) (cp t) N + diag (sp t) (sp t) N = cw N * pw t N * expTerm (0 : Rat) N := by
  have hd := diag_exp (-1 : Rat) 1 N
  rw [show (-1 : Rat) + 1 = 0 by decide +kernel] at hd
  rw [← hd]
  unfold diag diagIn
  rw [← rsum_add, ← rsum_mul]
  apply rsum_congr; intro i _
  rw [← rsum_add, ← rsum_mul]
  apply rsum_congr; intro j _
  split
  · rename_i h; rw [pair_eq, h]
  · grind

theorem rsum_diag_cos_sin (t : Rat) (M : Nat) (hM : 1 ≤ M) :
    rsum (fun N => diag (cp t) (cp t) N + diag (sp t) (sp t) N) M = 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by constructive_linarith⟩
  rw [rsum_shift, rsum_congr (g := fun _ => 0) L (fun N _ => by rw [diag_cos_sin, expTerm_zero_succ]; grind),
    rsum_zero, diag_cos_sin]
  simp [cw, pw, expTerm] <;> grind

/-- **cos² + sin² for partial sums**: (first M terms of cos)² + (first M of sin)² = 1 + the corners. -/
theorem partial_cos_sq_add_sin_sq (t : Rat) (M : Nat) (hM : 1 ≤ M) :
    rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M =
      1 + (corner (cp t) (cp t) M + corner (sp t) (sp t) M) := by
  rw [square_eq_tri_add_corner, square_eq_tri_add_corner, ← rsum_diag_eq_tri, ← rsum_diag_eq_tri,
    ← rsum_diag_cos_sin t M hM, rsum_add]
  grind

/-- The two corners together lie within the corner for |t|, |t|, either side of 0. -/
theorem corners_bound (t : Rat) (M : Nat) :
    -corner (expTerm (size t)) (expTerm (size t)) M ≤ corner (cp t) (cp t) M + corner (sp t) (sp t) M ∧
      corner (cp t) (cp t) M + corner (sp t) (sp t) M ≤ corner (expTerm (size t)) (expTerm (size t)) M := by
  have pt : ∀ i j, -(if i + j < M then 0 else expTerm (size t) i * expTerm (size t) j) ≤
        (if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) ∧
      (if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) ≤
        (if i + j < M then 0 else expTerm (size t) i * expTerm (size t) j) := by
    intro i j
    split
    · constructor <;> grind
    · have e : cp t i * cp t j + sp t i * sp t j = (cw (i + j) * sg i) * (expTerm t i * expTerm t j) := by
        unfold cp sp; rw [← cw_mul_add]; grind
      rw [e]
      have hb := pm_mul_bound (expTerm_nonneg (size_nonneg t) i) (expTerm_nonneg (size_nonneg t) j)
        (expTerm_sign t i) (expTerm_sign t j)
      rcases cw_cases (i + j) with hc | hc | hc <;> rcases sg_cases i with hs | hs <;> rw [hc, hs] <;>
        constructor <;> grind
  have hn : ∀ (f : Nat → Rat) m, -rsum f m = rsum (fun k => -f k) m := by
    intro f m; have := rsum_mul (-1) f m
    rw [show (fun k => -1 * f k) = (fun k => -f k) by funext k; grind] at this
    rw [this]; grind
  have hsum : corner (cp t) (cp t) M + corner (sp t) (sp t) M =
      rsum (fun i => rsum (fun j => if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) M) M := by
    unfold corner; rw [← rsum_add]; apply rsum_congr; intro i _; rw [← rsum_add]; apply rsum_congr; intro j _
    split <;> grind
  rw [hsum]; unfold corner
  constructor
  · rw [hn]; apply rsum_le; intro i _; rw [hn]; apply rsum_le; intro j _; exact (pt i j).1
  · apply rsum_le; intro i _; apply rsum_le; intro j _; exact (pt i j).2

/-- **The corners shrink**: (first M of cos)² + (first M of sin)² is within 2 · (2|t|)ᴹ/M! of 1 once M is past
    the start. -/
theorem cos_sin_gap_le (t : Rat) {M : Nat} (hM : expStart (size t + size t) ≤ M) :
    -(2 * expTerm (size t + size t) M) ≤ rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M - 1 ∧
      rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M - 1 ≤ 2 * expTerm (size t + size t) M := by
  have h2 : 1 ≤ M := by have : 2 ≤ expStart (size t + size t) := by simp only [expStart]; constructive_linarith
                        constructive_linarith
  have hc := corner_le_tail (size_nonneg t) (size_nonneg t) M
  have ht := expSum_tail_le (Rat.add_nonneg (size_nonneg t) (size_nonneg t)) hM M
  rw [show M + M = 2 * M by constructive_linarith] at ht
  have hb := corners_bound t M
  have he := partial_cos_sq_add_sin_sq t M h2
  constructor <;> grind

/-! ## The partial sums sit inside the brackets -/

/-- Far enough along, every alternating sum lies inside the alternating bracket at step m. -/
theorem altSum_holds (a : Nat → Rat) (K : Nat) hpos hhalf (m k : Nat) (hk : 2 * K + 2 * m ≤ k) :
    (ofAlternatingFrom a K hpos hhalf).Holds m (altSum a k) := by
  let B := ofAlternatingFrom a K hpos hhalf
  obtain ⟨n, hn⟩ : ∃ n, k = 2 * K + 2 * n ∨ k = 2 * K + (2 * n + 1) := ⟨(k - 2 * K) / 2, by omega⟩
  have hmn : m ≤ n := by omega
  rcases hn with h | h
  · rw [h, ← ofAlternatingFrom_lo a K hpos hhalf n]
    exact ⟨B.lo_mono hmn, B.lo_le_hi_any n m⟩
  · rw [h, ← ofAlternatingFrom_hi a K hpos hhalf n]
    exact ⟨B.lo_le_hi_any m n, B.hi_anti hmn⟩

theorem altSum_succ (a : Nat → Rat) (N : Nat) : altSum a (N + 1) = altSum a N + sg N * a N := by
  rw [altSum_eq_rsum, altSum_eq_rsum]; simp only [rsum]; rw [pow_eq_sg]

theorem cosTerm_eq (t : Rat) : ∀ k, cosTerm t k = expTerm t (2 * k)
  | 0 => by simp [cosTerm, expTerm]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by constructive_linarith]
    simp only [cosTerm, expTerm]; rw [cosTerm_eq t k]
    have hk := Rat.natCast_nonneg (a := k)
    push_cast
    have e1 : ((2 * (k : Rat) + 1) * (2 * (k : Rat) + 2))⁻¹ = (2 * (k : Rat) + 1)⁻¹ * (2 * (k : Rat) + 2)⁻¹ :=
      by rw [Rat.inv_mul_rev]; grind
    rw [e1, show ((2 : Rat) * (k : Rat) + 1 + 1) = 2 * (k : Rat) + 2 by grind]
    grind

theorem rsum_cp_even (t : Rat) : ∀ m, rsum (cp t) (2 * m) = altSum (cosTerm t) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_cp_even t m, altSum_succ, cosTerm_eq]
    simp only [cp]; rw [cw_odd, cw_even]; grind

theorem rsum_cp (t : Rat) (N : Nat) : rsum (cp t) N = altSum (cosTerm t) ((N + 1) / 2) := by
  obtain ⟨q, h | h⟩ : ∃ q, N = 2 * q ∨ N = 2 * q + 1 := ⟨N / 2, by omega⟩
  · rw [h, rsum_cp_even, show (2 * q + 1) / 2 = q by constructive_linarith]
  · rw [h, show (2 * q + 1 + 1) / 2 = q + 1 by constructive_linarith, ← rsum_cp_even, show 2 * (q + 1) = 2 * q + 1 + 1 by constructive_linarith]
    simp only [rsum]; simp only [cp]; rw [cw_odd]; grind

theorem rsum_sp_even (t : Rat) : ∀ m, rsum (sp t) (2 * m) = altSum (sinTerm t) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_sp_even t m, altSum_succ]
    simp only [sp, sinTerm]; rw [sw_even, sw_odd]; grind

theorem rsum_sp (t : Rat) (N : Nat) : rsum (sp t) N = altSum (sinTerm t) (N / 2) := by
  obtain ⟨q, h | h⟩ : ∃ q, N = 2 * q ∨ N = 2 * q + 1 := ⟨N / 2, by omega⟩
  · rw [h, rsum_sp_even, show 2 * q / 2 = q by constructive_linarith]
  · rw [h, show (2 * q + 1) / 2 = q by constructive_linarith, ← rsum_sp_even]
    simp only [rsum]; simp only [sp]; rw [sw_even]; grind

theorem sp_neg (t : Rat) (n : Nat) : sp (-t) n = -sp t n := by
  unfold sp; rw [expTerm_neg_sg]
  have := sw_mul_sg n; grind

theorem rsum_sp_neg (t : Rat) (N : Nat) : rsum (sp t) N = -rsum (sp (-t)) N := by
  rw [rsum_congr N (fun n _ => sp_neg t n)]
  have := rsum_mul (-1) (sp t) N
  rw [show (fun k => -1 * sp t k) = (fun k => -sp t k) by funext k; grind] at this
  rw [this]; grind

theorem cos_holds (t : Rat) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (cos t).Holds m (rsum (cp t) N) :=
  ⟨2 * (2 * cosStart t + 2 * m), fun N hN => by
    rw [rsum_cp]; exact altSum_holds _ _ _ _ m _ (by constructive_linarith)⟩

theorem sin_holds (t : Rat) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (sin t).Holds m (rsum (sp t) N) := by
  by_cases ht : 0 ≤ t
  · refine ⟨2 * (2 * expStart t + 2 * m), fun N hN => ?_⟩
    simp only [sin, ht, ↓reduceDIte]
    rw [rsum_sp]; exact altSum_holds _ _ _ _ m _ (by constructive_linarith)
  · refine ⟨2 * (2 * expStart (-t) + 2 * m), fun N hN => ?_⟩
    simp only [sin, ht, ↓reduceDIte]
    rw [rsum_sp_neg]
    apply neg_holds
    rw [rsum_sp]; exact altSum_holds _ _ _ _ m _ (by constructive_linarith)

end Trig

open Trig in
/-- **cos² t + sin² t = 1**: at every step, (first M terms of cos)² + (first M of sin)² sits in the cuts and is within
    2 · (2|t|)ᴹ/M! of 1, by **yield equal by close points at every step**. -/
theorem cos_sq_add_sin_sq_equal_one (t : Rat) : (cos t : BracketComputableReal) * cos t + (sin t : BracketComputableReal) * sin t = 1 := by
  apply BracketComputableReal.sound
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hc : 0 ≤ size t + size t := Rat.add_nonneg (size_nonneg t) (size_nonneg t)
  let S := expStart (size t + size t)
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm (size t + size t) (j + S))
    (fun j => by
      have := expTerm_half hc (show S ≤ j + S by constructive_linarith)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by grind)
  obtain ⟨N1, h1⟩ := cos_holds t n
  obtain ⟨N2, h2⟩ := sin_holds t n
  let M := N1 + N2 + (j + S)
  have hdec : expTerm (size t + size t) M ≤ expTerm (size t + size t) (j + S) := by
    have : ∀ d, expTerm (size t + size t) (j + S + d) ≤ expTerm (size t + size t) (j + S) := by
      intro d; induction d with
      | zero => exact Rat.le_refl
      | succ d ih =>
        have := expTerm_half hc (show S ≤ j + S + d by constructive_linarith)
        have := expTerm_nonneg hc (j + S + d + 1)
        rw [show j + S + (d + 1) = (j + S + d) + 1 by constructive_linarith]; grind
    have := this (N1 + N2); rw [show j + S + (N1 + N2) = M by omega] at this; exact this
  have hg := cos_sin_gap_le t (show S ≤ M by omega)
  refine ⟨rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M, 1,
    add_holds (mul_holds (h1 M (by omega)) (h1 M (by omega))) (mul_holds (h2 M (by omega)) (h2 M (by omega))),
    ofRat_holds 1 n, ?_, ?_⟩ <;> grind

end Moves.Limits
