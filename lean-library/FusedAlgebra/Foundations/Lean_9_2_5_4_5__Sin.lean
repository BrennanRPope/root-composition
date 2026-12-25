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

open Bracket BracketConstructiveReals Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## sin -/

/-- The k-th size of sin t: t^(2k+1)/(2k+1)!, the odd terms of exp t's series. -/
def sinTerm (t : α) (k : Nat) : α := expTerm t (2 * k + 1)

/-- sin t for t ≥ 0: an alternating series whose first 2K sizes are added exactly, K = exp t's start. -/
def sinOfNonneg (t : α) (ht : 0 ≤ t) : Bracket α :=
  ofAlternatingFrom (sinTerm t) (expStart t) (fun i => show 0 ≤ sinTerm t (2 * expStart t + i) from expTerm_nonneg ht _)
    (fun i => by
      show expTerm t (2 * (2 * expStart t + (i + 1)) + 1) * 2 ≤ expTerm t (2 * (2 * expStart t + i) + 1)
      have h1 := expTerm_half ht (show expStart t ≤ 2 * (2 * expStart t + i) + 1 by constructive_linarith)
      have h2 := expTerm_half ht (show expStart t ≤ 2 * (2 * expStart t + i) + 1 + 1 by constructive_linarith)
      have h0 := expTerm_nonneg ht (2 * (2 * expStart t + i) + 1 + 1)
      rw [show 2 * (2 * expStart t + (i + 1)) + 1 = 2 * (2 * expStart t + i) + 1 + 1 + 1 by constructive_linarith]
      (first | constructive_ring | constructive_linarith))

/-- **sin t** for every fraction t: sin (−t) = −sin t, so a negative t takes the bracket of −t, turned over. -/
def sin (t : α) : Bracket α :=
  if h : 0 ≤ t then sinOfNonneg t h else neg (sinOfNonneg (-t) (by (first | constructive_ring | constructive_linarith)))

end Generic

/-- sin 1 to four places: 0.8414 ≤ sin 1 ≤ 0.8415 (sin 1 = 0.84147…). -/
theorem sin_one_four_places : ofRat (8414 / 10000 : Fraction) ≤ sin 1 ∧ sin 1 ≤ ofRat (8415 / 10000 : Fraction) := by
  have h1 : (0 : Fraction) ≤ 1 := by decide
  simp only [sin, h1, ↓reduceDIte]
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (8414 / 10000 : Fraction) ≤ altSum (sinTerm 1) (2 * expStart (1 : Fraction) + 2 * 3) := by decide +kernel
    have := (sinOfNonneg 1 h1).lo_le_hi_any 3 m
    have hl : (sinOfNonneg 1 h1).lo 3 = altSum (sinTerm 1) (2 * expStart (1 : Fraction) + 2 * 3) := ofAlternatingFrom_lo _ _ _ _ 3
    rw [hl] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (sinTerm 1) (2 * expStart (1 : Fraction) + (2 * 3 + 1)) ≤ (8415 / 10000 : Fraction) := by decide +kernel
    have := (sinOfNonneg 1 h1).lo_le_hi_any m 3
    have hh : (sinOfNonneg 1 h1).hi 3 = altSum (sinTerm 1) (2 * expStart (1 : Fraction) + (2 * 3 + 1)) :=
      ofAlternatingFrom_hi _ _ _ _ 3
    rw [hh] at this
    exact OrderedFieldFacts.le_trans this hu

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

namespace Trig

/-! ## Signs that repeat: 1, −1, … and the cos and sin patterns 1, 0, −1, 0 and 0, 1, 0, −1 -/

/-- (−1)ⁿ. -/
def sg : Nat → α
  | 0 => 1
  | n + 1 => -sg n

/-- cos's pattern 1, 0, −1, 0, … (the real part of iⁿ). -/
def cw : Nat → α
  | 0 => 1
  | 1 => 0
  | n + 2 => -cw n

/-- sin's pattern 0, 1, 0, −1, … (the imaginary part of iⁿ). -/
def sw : Nat → α
  | 0 => 0
  | 1 => 1
  | n + 2 => -sw n

theorem cw_succ : ∀ j, (cw (j + 1) : α) = -sw j
  | 0 => by simp only [cw, sw] <;> constructive_ring
  | 1 => by simp only [cw, sw] <;> constructive_ring
  | j + 2 => by
    show -cw (j + 1) = -(-sw j)
    rw [cw_succ j]

theorem sw_succ : ∀ j, (sw (j + 1) : α) = cw j
  | 0 => by simp only [cw, sw] <;> constructive_ring
  | 1 => by simp only [cw, sw] <;> constructive_ring
  | j + 2 => by
    show -sw (j + 1) = -cw j
    rw [sw_succ j]

theorem sg_two (n : Nat) : (sg (n + 2) : α) = sg n := by show -(-sg n) = sg n; constructive_ring

/-- The angle-difference pattern: cw i · cw j + sw i · sw j = cw (i + j) · (−1)ⁱ. -/
theorem cw_mul_add : ∀ i j, (cw i * cw j + sw i * sw j : α) = cw (i + j) * sg i
  | 0, j => by rw [Nat.zero_add]; simp only [cw, sw, sg] <;> constructive_ring
  | 1, j => by
    rw [show 1 + j = j + 1 by constructive_linarith, cw_succ j]; simp only [cw, sw, sg] <;> constructive_ring
  | i + 2, j => by
    have ih := cw_mul_add i j
    rw [show i + 2 + j = (i + j) + 2 by constructive_linarith, sg_two]
    show -cw i * cw j + -sw i * sw j = -cw (i + j) * sg i
    (first | constructive_ring | constructive_linarith)

theorem cw_cases : ∀ n, (cw n : α) = 1 ∨ (cw n : α) = 0 ∨ (cw n : α) = -1
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | n + 2 => by
    show -cw n = 1 ∨ -cw n = 0 ∨ -cw n = -1
    rcases cw_cases n with h | h | h
    · right; right; rw [h]
    · right; left; rw [h]; constructive_ring
    · left; rw [h]; constructive_ring

theorem sg_cases : ∀ n, (sg n : α) = 1 ∨ (sg n : α) = -1
  | 0 => Or.inl rfl
  | n + 1 => by
    show -sg n = 1 ∨ -sg n = -1
    rcases sg_cases n with h | h
    · right; rw [h]
    · left; rw [h]; constructive_ring

theorem pow_eq_sg : ∀ n, ((-1 : α)) ^ n = sg n
  | 0 => OrderedFieldFacts.pow_zero _
  | n + 1 => by rw [view_as_power_with_one_factor_split_off, pow_eq_sg n]; simp only [sg] <;> constructive_ring

theorem cw_even : ∀ k, (cw (2 * k) : α) = sg k
  | 0 => by simp only [cw, sg] <;> constructive_ring
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by constructive_linarith]
    show -cw (2 * k) = -sg k
    rw [cw_even k]

theorem cw_odd (k : Nat) : (cw (2 * k + 1) : α) = 0 := by
  rw [cw_succ]
  induction k with
  | zero => simp only [sw] <;> constructive_ring
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by constructive_linarith]; show -(-sw (2 * k)) = 0; (first | constructive_ring | constructive_linarith)

theorem sw_odd (k : Nat) : (sw (2 * k + 1) : α) = sg k := by rw [sw_succ, cw_even]

theorem sw_even (k : Nat) : (sw (2 * k) : α) = 0 := by
  cases k with
  | zero => simp only [sw] <;> constructive_ring
  | succ k => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by constructive_linarith, sw_succ, cw_odd]

theorem sw_mul_sg : ∀ n, (sw n * sg n : α) = -sw n
  | 0 => by simp only [sw, sg] <;> constructive_ring
  | 1 => by simp only [sw, sg] <;> constructive_ring
  | n + 2 => by
    have ih := sw_mul_sg n
    rw [sg_two]; show -sw n * sg n = -(-sw n); (first | constructive_ring | constructive_linarith)

/-! ## Powers and the terms of exp -/

/-- tⁿ. -/
def pw (t : α) : Nat → α
  | 0 => 1
  | n + 1 => pw t n * t

/-- The running power is the power. -/
theorem pw_eq_pow (t : α) (n : Nat) : pw t n = t ^ n := by
  rw [Moves.running_product_eq_prodL (pw t) _ rfl (fun _ => rfl) n, List.map_const', List.length_range, Moves.prodL_replicate]

theorem pw_add (t : α) (i : Nat) : ∀ j, pw t (i + j) = pw t i * pw t j := fun j => by
  rw [pw_eq_pow, pw_eq_pow, pw_eq_pow, OrderedFieldFacts.pow_add]

theorem expTerm_eq_pw (t : α) : ∀ n, expTerm t n = pw t n * expTerm (1 : α) n := fun n => by
  rw [pw_eq_pow, CommSemiring.mul_comm, ← expTerm_of_product, Semiring.one_mul]

theorem expTerm_neg_sg (y : α) : ∀ n, expTerm (-y) n = sg n * expTerm y n := fun n => by
  rw [expTerm_neg, Moves.running_product_eq_prodL sg (fun _ => -1) rfl (fun _ => by simp only [sg]; constructive_ring) n, List.map_const',
    List.length_range, Moves.prodL_replicate]

theorem expTerm_zero_succ (n : Nat) : expTerm (0 : α) (n + 1) = 0 := by
  simp only [expTerm]; (first | constructive_ring | constructive_linarith)

/-! ## cos and sin as the even and odd parts of exp t's series -/

/-- cos's n-th term: cw n · tⁿ/n! (zero for odd n). -/
def cp (t : α) (n : Nat) : α := cw n * expTerm t n

/-- sin's n-th term: sw n · tⁿ/n! (zero for even n). -/
def sp (t : α) (n : Nat) : α := sw n * expTerm t n

/-- Each pair of terms: cos's i-th times cos's j-th plus sin's i-th times sin's j-th is
    cw (i + j) · t^(i+j) · ((−1)ⁱ/i! · 1/j!). -/
theorem pair_eq (t : α) (i j : Nat) :
    cp t i * cp t j + sp t i * sp t j = (cw (i + j) * pw t (i + j)) * (expTerm (-1 : α) i * expTerm (1 : α) j) := by
  have h := cw_mul_add (α := α) i j
  unfold cp sp
  rw [expTerm_eq_pw t i, expTerm_eq_pw t j, pw_add, expTerm_neg_sg]
  have e : cw i * (pw t i * expTerm (1 : α) i) * (cw j * (pw t j * expTerm (1 : α) j)) +
      sw i * (pw t i * expTerm (1 : α) i) * (sw j * (pw t j * expTerm (1 : α) j)) =
      (cw i * cw j + sw i * sw j) * (pw t i * pw t j * (expTerm (1 : α) i * expTerm (1 : α) j)) := by (first | constructive_ring | constructive_linarith)
  rw [e, h]; (first | constructive_ring | constructive_linarith)

/-- **The diagonals of cos² + sin² vanish past the first**: Σ over i + j = N of the pairs is 1 at N = 0 and 0 after,
    because Σ (−1)ⁱ/i! · 1/j! over i + j = N is the N-th term of exp (−1 + 1) = exp (0 : α) (the series product). -/
theorem diag_cos_sin (t : α) (N : Nat) :
    diag (cp t) (cp t) N + diag (sp t) (sp t) N = cw N * pw t N * expTerm (0 : α) N := by
  have hd := diag_exp (-1 : α) 1 N
  rw [show (-1 : α) + 1 = 0 by constructive_ring] at hd
  rw [← hd]
  unfold diag diagIn
  rw [← rsum_add, ← rsum_mul]
  apply rsum_congr; intro i _
  rw [← rsum_add, ← rsum_mul]
  apply rsum_congr; intro j _
  split
  · rename_i h; rw [pair_eq, h]
  · (first | constructive_ring | constructive_linarith)

theorem rsum_diag_cos_sin (t : α) (M : Nat) (hM : 1 ≤ M) :
    rsum (fun N => diag (cp t) (cp t) N + diag (sp t) (sp t) N) M = 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by constructive_linarith⟩
  rw [rsum_shift, rsum_congr (g := fun _ => 0) L (fun N _ => by rw [diag_cos_sin, expTerm_zero_succ]; (first | constructive_ring | constructive_linarith)),
    rsum_zero, diag_cos_sin]
  simp only [cw, pw, expTerm] <;> constructive_ring

/-- **cos² + sin² for partial sums**: (first M terms of cos)² + (first M of sin)² = 1 + the corners. -/
theorem partial_cos_sq_add_sin_sq (t : α) (M : Nat) (hM : 1 ≤ M) :
    rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M =
      1 + (corner (cp t) (cp t) M + corner (sp t) (sp t) M) := by
  rw [square_eq_tri_add_corner, square_eq_tri_add_corner, ← rsum_diag_eq_tri, ← rsum_diag_eq_tri,
    ← rsum_diag_cos_sin t M hM, rsum_add]
  (first | constructive_ring | constructive_linarith)

/-- The two corners together lie within the corner for |t|, |t|, either side of 0. -/
theorem corners_bound (t : α) (M : Nat) :
    -corner (expTerm (size t)) (expTerm (size t)) M ≤ corner (cp t) (cp t) M + corner (sp t) (sp t) M ∧
      corner (cp t) (cp t) M + corner (sp t) (sp t) M ≤ corner (expTerm (size t)) (expTerm (size t)) M := by
  have pt : ∀ i j, -(if i + j < M then 0 else expTerm (size t) i * expTerm (size t) j) ≤
        (if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) ∧
      (if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) ≤
        (if i + j < M then 0 else expTerm (size t) i * expTerm (size t) j) := by
    intro i j
    split
    · constructor <;> (first | constructive_ring | constructive_linarith)
    · have e : cp t i * cp t j + sp t i * sp t j = (cw (i + j) * sg i) * (expTerm t i * expTerm t j) := by
        unfold cp sp; rw [← cw_mul_add]; (first | constructive_ring | constructive_linarith)
      rw [e]
      have hb := pm_mul_bound (expTerm_nonneg (size_nonneg t) i) (expTerm_nonneg (size_nonneg t) j)
        (expTerm_sign t i) (expTerm_sign t j)
      rcases cw_cases (α := α) (i + j) with hc | hc | hc <;> rcases sg_cases (α := α) i with hs | hs <;> rw [hc, hs] <;>
        constructor <;> (first | constructive_ring | constructive_linarith)
  have hn : ∀ (f : Nat → α) m, -rsum f m = rsum (fun k => -f k) m := by
    intro f m; have := rsum_mul (-1) f m
    rw [show (fun k => -1 * f k) = (fun k => -f k) by funext k; (first | constructive_ring | constructive_linarith)] at this
    rw [this]; (first | constructive_ring | constructive_linarith)
  have hsum : corner (cp t) (cp t) M + corner (sp t) (sp t) M =
      rsum (fun i => rsum (fun j => if i + j < M then 0 else cp t i * cp t j + sp t i * sp t j) M) M := by
    unfold corner; rw [← rsum_add]; apply rsum_congr; intro i _; rw [← rsum_add]; apply rsum_congr; intro j _
    split <;> (first | constructive_ring | constructive_linarith)
  rw [hsum]; unfold corner
  constructor
  · rw [hn]; apply rsum_le; intro i _; rw [hn]; apply rsum_le; intro j _; exact (pt i j).1
  · apply rsum_le; intro i _; apply rsum_le; intro j _; exact (pt i j).2

/-- **The corners shrink**: (first M of cos)² + (first M of sin)² is within 2 · (2|t|)ᴹ/M! of 1 once M is past
    the start. -/
theorem cos_sin_gap_le (t : α) {M : Nat} (hM : expStart (size t + size t) ≤ M) :
    -(2 * expTerm (size t + size t) M) ≤ rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M - 1 ∧
      rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M - 1 ≤ 2 * expTerm (size t + size t) M := by
  have h2 : 1 ≤ M := by have : 2 ≤ expStart (size t + size t) := by simp only [expStart]; constructive_linarith
                        constructive_linarith
  have hc := corner_le_tail (size_nonneg t) (size_nonneg t) M
  have ht := expSum_tail_le (OrderedFieldFacts.add_nonneg (size_nonneg t) (size_nonneg t)) hM M
  rw [show M + M = 2 * M by constructive_linarith] at ht
  have hb := corners_bound t M
  have he := partial_cos_sq_add_sin_sq t M h2
  constructor <;> (first | constructive_ring | constructive_linarith)

/-! ## The partial sums sit inside the brackets -/

theorem altSum_succ (a : Nat → α) (N : Nat) : altSum a (N + 1) = altSum a N + sg N * a N := by
  rw [altSum_eq_rsum, altSum_eq_rsum]; simp only [rsum]; rw [pow_eq_sg]

theorem cosTerm_eq (t : α) : ∀ k, cosTerm t k = expTerm t (2 * k)
  | 0 => by simp only [cosTerm, expTerm] <;> constructive_ring
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by constructive_linarith]
    simp only [cosTerm, expTerm]; rw [cosTerm_eq t k]
    have hk := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
    have c1 : ((2 * k : Nat) : α) = 2 * (k : α) := by
      rw [OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast 2]
    have c2 : ((2 * k + 1 : Nat) : α) = 2 * (k : α) + 1 := by
      rw [OrderedFieldFacts.natCast_add, c1, Semiring.natCast_one]
    rw [c2, c1]
    have e1 : ((2 * (k : α) + 1) * (2 * (k : α) + 2))⁻¹ = (2 * (k : α) + 1)⁻¹ * (2 * (k : α) + 2)⁻¹ :=
      by rw [OrderedFieldFacts.inv_mul_rev]; (first | constructive_ring | constructive_linarith)
    rw [e1, show ((2 : α) * (k : α) + 1 + 1) = 2 * (k : α) + 2 by (first | constructive_ring | constructive_linarith)]
    (first | constructive_ring | constructive_linarith)

theorem rsum_cp_even (t : α) : ∀ m, rsum (cp t) (2 * m) = altSum (cosTerm t) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_cp_even t m, altSum_succ, cosTerm_eq]
    simp only [cp]; rw [cw_odd, cw_even]; (first | constructive_ring | constructive_linarith)

theorem rsum_cp (t : α) (N : Nat) : rsum (cp t) N = altSum (cosTerm t) ((N + 1) / 2) := by
  obtain ⟨q, h | h⟩ := nat_even_or_odd N
  · rw [h, rsum_cp_even, show (2 * q + 1) / 2 = q by constructive_linarith]
  · rw [h, show (2 * q + 1 + 1) / 2 = q + 1 by constructive_linarith, ← rsum_cp_even, show 2 * (q + 1) = 2 * q + 1 + 1 by constructive_linarith]
    simp only [rsum]; simp only [cp]; rw [cw_odd]; (first | constructive_ring | constructive_linarith)

theorem rsum_sp_even (t : α) : ∀ m, rsum (sp t) (2 * m) = altSum (sinTerm t) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by constructive_linarith]
    simp only [rsum]; rw [rsum_sp_even t m, altSum_succ]
    simp only [sp, sinTerm]; rw [sw_even, sw_odd]; (first | constructive_ring | constructive_linarith)

theorem rsum_sp (t : α) (N : Nat) : rsum (sp t) N = altSum (sinTerm t) (N / 2) := by
  obtain ⟨q, h | h⟩ := nat_even_or_odd N
  · rw [h, rsum_sp_even, show 2 * q / 2 = q by constructive_linarith]
  · rw [h, show (2 * q + 1) / 2 = q by constructive_linarith, ← rsum_sp_even]
    simp only [rsum]; simp only [sp]; rw [sw_even]; (first | constructive_ring | constructive_linarith)

theorem sp_neg (t : α) (n : Nat) : sp (-t) n = -sp t n := by
  unfold sp; rw [expTerm_neg_sg]
  have := congrArg (fun z => z * expTerm t n) (sw_mul_sg (α := α) n)
  constructive_linarith

theorem rsum_sp_neg (t : α) (N : Nat) : rsum (sp t) N = -rsum (sp (-t)) N := by
  rw [rsum_congr N (fun n _ => sp_neg t n)]
  have := rsum_mul (-1) (sp t) N
  rw [show (fun k => -1 * sp t k) = (fun k => -sp t k) by funext k; (first | constructive_ring | constructive_linarith)] at this
  rw [this]; (first | constructive_ring | constructive_linarith)

theorem cos_holds (t : α) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (cos t).Holds m (rsum (cp t) N) :=
  ⟨2 * (2 * cosStart t + 2 * m), fun N hN => by
    rw [rsum_cp]; exact altSum_holds _ _ _ _ m _ (by constructive_linarith)⟩

theorem sin_holds (t : α) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (sin t).Holds m (rsum (sp t) N) := by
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
    2 · (2|t|)ᴹ/M! of 1, by **yield equal by close points at every step**. In any ordered field with whole numbers unbounded (our
    fractions of page 9.2.5.7 included). -/
theorem cos_sq_add_sin_sq_equal_one (t : α) :
    (cos t : BracketConstructiveReal α) * cos t + (sin t : BracketConstructiveReal α) * sin t = 1 := by
  apply BracketConstructiveReal.sound
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hc : 0 ≤ size t + size t := OrderedFieldFacts.add_nonneg (size_nonneg t) (size_nonneg t)
  obtain ⟨S, hS⟩ : ∃ S, S = expStart (size t + size t) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm (size t + size t) (j + S))
    (fun j => by
      have := expTerm_half hc (show expStart (size t + size t) ≤ j + S by rw [← hS]; exact Nat.le_add_left S j)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by constructive_linarith)
  obtain ⟨N1, h1⟩ := cos_holds t n
  obtain ⟨N2, h2⟩ := sin_holds t n
  obtain ⟨M, hM⟩ : ∃ M, M = N1 + N2 + (j + S) := ⟨_, rfl⟩
  have hdec : expTerm (size t + size t) M ≤ expTerm (size t + size t) (j + S) := by
    have : ∀ d, expTerm (size t + size t) (j + S + d) ≤ expTerm (size t + size t) (j + S) := by
      intro d; induction d with
      | zero => exact OrderedFieldFacts.le_refl
      | succ d ih =>
        have := expTerm_half hc (show expStart (size t + size t) ≤ j + S + d by
          rw [← hS]; exact Nat.le_trans (Nat.le_add_left S j) (Nat.le_add_right _ d))
        have := expTerm_nonneg hc (j + S + d + 1)
        rw [show j + S + (d + 1) = (j + S + d) + 1 by constructive_linarith]; constructive_linarith
    have := this (N1 + N2); rw [show j + S + (N1 + N2) = M by rw [hM]; constructive_linarith] at this; exact this
  have hg := cos_sin_gap_le t (show expStart (size t + size t) ≤ M by rw [← hS, hM]; constructive_linarith)
  have hN1 : N1 ≤ M := by rw [hM]; constructive_linarith
  have hN2 : N2 ≤ M := by rw [hM]; constructive_linarith
  refine ⟨rsum (cp t) M * rsum (cp t) M + rsum (sp t) M * rsum (sp t) M, 1,
    add_holds (mul_holds (h1 M hN1) (h1 M hN1)) (mul_holds (h2 M hN2) (h2 M hN2)),
    ofRat_holds 1 n, ?_, ?_⟩ <;> constructive_linarith

end Generic

end Moves.Limits
