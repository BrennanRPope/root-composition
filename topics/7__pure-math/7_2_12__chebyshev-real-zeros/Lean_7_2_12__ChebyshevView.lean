/-
  7.2.12  Chebyshev's real zeros, seen from the circle (Dec 8, 2026)
  ==================================================================

  STATUS: built against Mathlib v4.37.0-rc1 on Lean 4.37.0-rc1, no `sorry`,
  standard axioms only (lean-library-mathlib/Check.lean checks it in CI).

  The view. Put a point z on the slope line (z = 1 + a at dial k = 1, so that
  composing a with itself n times is z ↦ zⁿ) and look at it from the side:
  x = (z + z⁻¹)/2. Chebyshev's Tₙ is "compose n times" seen from the side:
      Tₙ((z + z⁻¹)/2) = (zⁿ + z⁻ⁿ)/2.
  Everything here follows from that one line.

  * Composition. Tₘ ∘ Tₙ = Tₘₙ, because (zⁿ)ᵐ = zᵐⁿ. Proved first over
    fractions (enough points z = 1, 2, 3, ...), then carried to every
    commutative ring.
  * Real zeros. Tₙ(x) = 0 means zⁿ + z⁻ⁿ = 0, i.e. z²ⁿ = −1. Every such z has
    length 1, so it sits on the unit circle, where z⁻¹ is z's mirror image and
    x = (z + z⁻¹)/2 is just z's shadow on the real line. So every zero of Tₙ,
    even looked for among all complex numbers, is real and strictly inside
    (−1, 1). No counting and no cosines are needed for that.
  * The same picture for any level c in [−1, 1]: every solution of Tₙ(x) = c
    is real and in [−1, 1].
  * Where they are and how many: Mathlib's `roots_T_real` (Yuval Filmus, 2025)
    lists the roots as cos((2j+1)π/(2n)), j < n, each once. In the view these
    are the shadows of the 2n points with z²ⁿ = −1, paired by the mirror.

  Known math throughout (Chebyshev 1854; the Joukowski reading is classical).
  What is ours: the reading through the operation, and these proofs.
  Mathlib has T_mul (composition, by induction) and roots_T_real (by cosines
  and degree count); it does not have the algebraic identity
  Cₙ(z + z⁻¹) = zⁿ + z⁻ⁿ, which is `C_eval_add` below.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Complex.Basic

open Polynomial

namespace ChebyshevView

/-! ## 1. The operation and its slope -/

section Operation

variable {R : Type*} [CommRing R]

/-- The operation on dial k: a ∘ₖ b = a + b + k·a·b. -/
def circ (k a b : R) : R := a + b + k * a * b

/-- a composed with itself n times (0, the identity, when n = 0). -/
def iter (k a : R) : ℕ → R
  | 0 => 0
  | n + 1 => circ k (iter k a n) a

/-- The slope multiplies: 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b). -/
theorem slope_circ (k a b : R) : 1 + k * circ k a b = (1 + k * a) * (1 + k * b) := by
  unfold circ; ring

/-- Composing n times raises the slope to the n-th power. -/
theorem slope_iter (k a : R) (n : ℕ) : 1 + k * iter k a n = (1 + k * a) ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, slope_circ, ih, pow_succ]

end Operation

/-! ## 2. The side view: zⁿ seen from the side is Chebyshev -/

section Bridge

/-- Mathlib's dilated Chebyshev polynomial `C` (with Cₙ(2x) = 2Tₙ(x)) seen through
Joukowski: if z·w = 1 then Cₙ(z + w) = zⁿ + wⁿ. Any commutative ring. -/
theorem C_eval_add {R : Type*} [CommRing R] (z w : R) (h : z * w = 1) (n : ℕ) :
    (Chebyshev.C R n).eval (z + w) = z ^ n + w ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Chebyshev.C_zero]; norm_num
    | 1, _ => simp [Chebyshev.C_one]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have e1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2, Chebyshev.C_add_two, e1]
      simp only [eval_sub, eval_mul, eval_X, h1, h0]
      linear_combination (w ^ n + z ^ n) * h

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- The bridge: Tₙ((z + z⁻¹)/2) = (zⁿ + z⁻ⁿ)/2 for every z ≠ 0. -/
theorem T_eval_half (z : K) (hz : z ≠ 0) (n : ℕ) :
    (Chebyshev.T K n).eval ((z + z⁻¹) / 2) = (z ^ n + z⁻¹ ^ n) / 2 := by
  have h := congrArg (eval ((z + z⁻¹) / 2)) (Chebyshev.C_comp_two_mul_X K (n : ℤ))
  simp only [eval_comp, eval_mul, eval_X, eval_ofNat] at h
  rw [show (2 : K) * ((z + z⁻¹) / 2) = z + z⁻¹ by field_simp,
    C_eval_add z z⁻¹ (mul_inv_cancel₀ hz)] at h
  rw [eq_div_iff (NeZero.ne 2)]
  linear_combination -h

/-- The same line in the operation's own terms, at dial k = 1: with slope z = 1 + a,
2·Tₙ((z + z⁻¹)/2) = zₙ + zₙ⁻¹, where zₙ = 1 + (a composed with itself n times). -/
theorem T_eval_operation (a : K) (ha : 1 + a ≠ 0) (n : ℕ) :
    2 * (Chebyshev.T K n).eval (((1 + a) + (1 + a)⁻¹) / 2)
      = (1 + iter 1 a n) + (1 + iter 1 a n)⁻¹ := by
  have hs : 1 + iter 1 a n = (1 + a) ^ n := by simpa using slope_iter (1 : K) a n
  rw [T_eval_half (1 + a) ha n, hs, inv_pow]
  field_simp

end Bridge

/-! ## 3. Composition: Tₘ ∘ Tₙ = Tₘₙ because (zⁿ)ᵐ = zᵐⁿ -/

section Composition

/-- At every side-view point, Tₘ ∘ Tₙ and Tₘₙ agree. -/
theorem T_comp_eval_half {K : Type*} [Field K] [NeZero (2 : K)] (z : K) (hz : z ≠ 0)
    (m n : ℕ) :
    ((Chebyshev.T K m).comp (Chebyshev.T K n)).eval ((z + z⁻¹) / 2)
      = (Chebyshev.T K (m * n : ℕ)).eval ((z + z⁻¹) / 2) := by
  rw [eval_comp, T_eval_half z hz n, inv_pow, T_eval_half (z ^ n) (pow_ne_zero n hz) m,
    T_eval_half z hz (m * n)]
  simp only [inv_pow, ← pow_mul, Nat.mul_comm n m]

/-- Over fractions: the side-view points of z = 1, 2, 3, ... are all different, so
two polynomials that agree on all of them are equal. -/
theorem T_comp_rat (m n : ℕ) :
    (Chebyshev.T ℚ m).comp (Chebyshev.T ℚ n) = Chebyshev.T ℚ (m * n : ℕ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have step : ∀ a : ℚ, 1 ≤ a → a + a⁻¹ < (a + 1) + (a + 1)⁻¹ := by
    intro a ha
    have h1 : 0 < (a + 1)⁻¹ := by positivity
    have h2 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    linarith
  have mono : StrictMono (fun j : ℕ => (((j : ℚ) + 1) + ((j : ℚ) + 1)⁻¹) / 2) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := step ((j : ℚ) + 1) (by have : (0 : ℚ) ≤ j := Nat.cast_nonneg j; linarith)
    push_cast
    linarith
  refine Set.infinite_of_injective_forall_mem mono.injective (fun j => ?_)
  exact T_comp_eval_half ((j : ℚ) + 1) (by positivity) m n

/-- Composition for every commutative ring, carried from fractions through ℤ. -/
theorem T_comp (R : Type*) [CommRing R] (m n : ℕ) :
    (Chebyshev.T R m).comp (Chebyshev.T R n) = Chebyshev.T R (m * n : ℕ) := by
  have hZ : (Chebyshev.T ℤ m).comp (Chebyshev.T ℤ n) = Chebyshev.T ℤ (m * n : ℕ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_comp, Chebyshev.map_T, Chebyshev.map_T, Chebyshev.map_T]
    exact T_comp_rat m n
  have := congrArg (Polynomial.map (Int.castRingHom R)) hZ
  rwa [Polynomial.map_comp, Chebyshev.map_T, Chebyshev.map_T, Chebyshev.map_T] at this

end Composition

/-! ## 4. Real zeros: the zeros sit on the circle, so their shadows are real -/

section RealZeros

open ComplexConjugate

/-- Every complex number has a square root (built from two real square roots). -/
theorem exists_mul_self (w : ℂ) : ∃ s : ℂ, s * s = w := by
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hp : 0 ≤ (‖w‖ + w.re) / 2 := by have := neg_abs_le w.re; linarith
  have hq : 0 ≤ (‖w‖ - w.re) / 2 := by have := le_abs_self w.re; linarith
  have hpq : Real.sqrt ((‖w‖ + w.re) / 2) * Real.sqrt ((‖w‖ - w.re) / 2) = |w.im| / 2 := by
    rw [← Real.sqrt_mul hp, show (‖w‖ + w.re) / 2 * ((‖w‖ - w.re) / 2) = (w.im / 2) ^ 2 by
      nlinarith [hn], Real.sqrt_sq_eq_abs, abs_div, abs_two]
  refine ⟨⟨Real.sqrt ((‖w‖ + w.re) / 2),
    if 0 ≤ w.im then Real.sqrt ((‖w‖ - w.re) / 2) else -Real.sqrt ((‖w‖ - w.re) / 2)⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    split_ifs <;> simp only [neg_mul_neg, Real.mul_self_sqrt hp, Real.mul_self_sqrt hq] <;> ring
  · simp only [Complex.mul_im]
    split_ifs with h
    · rw [mul_comm (Real.sqrt _) (Real.sqrt ((‖w‖ + w.re) / 2)), hpq, abs_of_nonneg h]; ring
    · rw [mul_neg, neg_mul, mul_comm (Real.sqrt _) (Real.sqrt ((‖w‖ + w.re) / 2)), hpq,
        abs_of_neg (not_le.mp h)]; ring

/-- Every complex number is a side view: x = (z + z⁻¹)/2 for some z ≠ 0. -/
theorem exists_side_view (x : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ x = (z + z⁻¹) / 2 := by
  obtain ⟨s, hs⟩ := exists_mul_self (x ^ 2 - 1)
  have h1 : (x + s) * (x - s) = 1 := by linear_combination -hs
  have hne : x + s ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨x + s, hne, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]; ring

/-- A zero of Tₙ is the side view of a point z with z²ⁿ = −1. -/
theorem pow_eq_neg_one_of_root (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (h : (Chebyshev.T ℂ n).eval ((z + z⁻¹) / 2) = 0) : z ^ (2 * n) = -1 := by
  rw [T_eval_half z hz n] at h
  have hsum : z ^ n + z⁻¹ ^ n = 0 := by linear_combination 2 * h
  have hzn : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  calc z ^ (2 * n) = z ^ n * (z ^ n + z⁻¹ ^ n) - z ^ n * z⁻¹ ^ n := by ring
    _ = -1 := by rw [hsum, hzn]; ring

/-- If z²ⁿ = −1 (n ≥ 1), z is on the unit circle. -/
theorem norm_eq_one_of_pow_eq_neg_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (h : z ^ (2 * n) = -1) :
    ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_neg, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp this

/-- On the unit circle the side view is the shadow: (z + z⁻¹)/2 = Re z. -/
theorem side_view_eq_re {z : ℂ} (h : ‖z‖ = 1) : (z + z⁻¹) / 2 = (z.re : ℂ) := by
  have hinv : z⁻¹ = conj z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
  rw [hinv, Complex.add_conj]; push_cast; ring

/-- **Every zero of Tₙ is real and strictly between −1 and 1** (n ≥ 1), even when
zeros are looked for among all complex numbers. -/
theorem roots_real_inside {n : ℕ} (hn : n ≠ 0) {x : ℂ} (hx : (Chebyshev.T ℂ n).eval x = 0) :
    x.im = 0 ∧ -1 < x.re ∧ x.re < 1 := by
  obtain ⟨z, hz, rfl⟩ := exists_side_view x
  have hp := pow_eq_neg_one_of_root n hz hx
  have h1 := norm_eq_one_of_pow_eq_neg_one hn hp
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [h1, Complex.normSq_apply] at this; nlinarith
  -- z.re = ±1 would force z = ±1, and then z²ⁿ = 1, not −1.
  have hlt : z.re ^ 2 < 1 := by
    by_contra hge
    have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
    have hre2 : z.re ^ 2 = 1 := by nlinarith
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have : z ^ (2 * n) = 1 := by
      rw [hzr, pow_mul, ← Complex.ofReal_pow, hre2]; simp
    rw [this] at hp
    norm_num at hp
  rw [side_view_eq_re h1]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩ <;> simp only [Complex.ofReal_re] <;> nlinarith

/-- The real polynomial: every root of Tₙ in ℂ is real and in (−1, 1). -/
theorem roots_real_inside' {n : ℕ} (hn : n ≠ 0) {x : ℂ}
    (hx : ((Chebyshev.T ℝ n).map (algebraMap ℝ ℂ)).eval x = 0) :
    x.im = 0 ∧ -1 < x.re ∧ x.re < 1 := by
  rw [Chebyshev.map_T] at hx
  exact roots_real_inside hn hx

/-- Where they are and how many (Mathlib, `roots_T_real`): the roots of Tₙ over ℝ are
cos((2j+1)π/(2n)) for j < n, each once. In the view: the shadows of the 2n points
z = e^{iπ(2j+1)/(2n)} with z²ⁿ = −1, the mirror pairing z with z⁻¹. -/
theorem roots_count (n : ℕ) :
    (Chebyshev.T ℝ n).roots.card = n ∧ (Chebyshev.T ℝ n).roots.Nodup := by
  rw [Chebyshev.roots_T_real]
  refine ⟨?_, Finset.nodup _⟩
  simp only [Finset.card_val]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  exact (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup n)

end RealZeros

/-! ## 5. Any level in the band: Tₙ(x) = c with −1 ≤ c ≤ 1 has only real solutions -/

section Levels

open ComplexConjugate

/-- If w + w⁻¹ = 2c with c real and −1 ≤ c ≤ 1, then w is on the unit circle. -/
theorem norm_eq_one_of_add_inv {w : ℂ} (hw : w ≠ 0) {c : ℝ} (hc : |c| ≤ 1)
    (h : w + w⁻¹ = 2 * (c : ℂ)) : ‖w‖ = 1 := by
  have hN : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero] at hre him
  suffices hN1 : Complex.normSq w = 1 by
    have h2 : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hN1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2
  have hNw : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by rw [Complex.normSq_apply]; ring
  -- imaginary part: w.im · (1 − 1/N) = 0
  have him' : w.im * (Complex.normSq w - 1) = 0 := by
    field_simp at him; linear_combination him
  rcases mul_eq_zero.mp him' with hi | hi
  · -- w is real: w.re + 1/w.re = 2c with |c| ≤ 1 forces w.re = ±1
    rw [hi] at hNw
    have hr0 : w.re ≠ 0 := by intro h0; rw [h0] at hNw; linarith
    have hre' : w.re ^ 2 + 1 = 2 * c * w.re := by
      rw [hNw] at hre; field_simp at hre
      have h3 : w.re * (w.re ^ 2 + 1 - 2 * c * w.re) = 0 := by linear_combination hre
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hr0
      · linear_combination h4
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc]
    have hsq : (w.re - c) ^ 2 = c ^ 2 - 1 := by linear_combination hre'
    have hc1 : c ^ 2 = 1 := by nlinarith [sq_nonneg (w.re - c)]
    have hrc : w.re = c := by nlinarith [sq_nonneg (w.re - c)]
    rw [hNw, hrc]; linarith
  · linarith

/-- **Every solution of Tₙ(x) = c, for −1 ≤ c ≤ 1, is real and in [−1, 1]** (n ≥ 1):
zⁿ lands on the circle, so z does too. -/
theorem level_roots_real {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : |c| ≤ 1) {x : ℂ}
    (hx : (Chebyshev.T ℂ n).eval x = c) : x.im = 0 ∧ -1 ≤ x.re ∧ x.re ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := exists_side_view x
  rw [T_eval_half z hz n, inv_pow] at hx
  have hw := norm_eq_one_of_add_inv (pow_ne_zero n hz) hc (by linear_combination 2 * hx)
  rw [norm_pow] at hw
  have h1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).mp hw
  have hre : |z.re| ≤ 1 := h1 ▸ Complex.abs_re_le_norm z
  rw [side_view_eq_re h1]
  exact ⟨Complex.ofReal_im _, (abs_le.mp hre).1, (abs_le.mp hre).2⟩

end Levels

end ChebyshevView
