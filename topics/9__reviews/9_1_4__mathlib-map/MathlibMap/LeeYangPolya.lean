import MathlibMap.LeeYangBand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lee–Yang base case from Pólya's 1918 theorem (page 9.1.4)

The Lee–Yang ℓp rule starts from a base case: for `1 ≤ p` and `0 ≤ a ≤ 1`, the transform
`fieldFn p a s = ∫₀¹ (1 - x^p)^a cos(s x) dx` has only real zeros.

Until now `Toolkit.polya` took that whole base case as an input. This file proves it from one
bare classical theorem, `PolyaSine` (Pólya 1918), which stays a **cited input**: it is not proved
here and Mathlib does not have it.

What is proved here, with no `sorry`:
* integration by parts: `s * fieldFn p a s = ∫₀¹ g(x) sin(s x) dx` with
  `g = a p x^(p-1) (1 - x^p)^(a-1)` (for `0 < a`);
* `g` is positive, integrable and nondecreasing on `(0, 1)` when `1 ≤ p` and `0 < a ≤ 1`;
* the case `a = 0` outright: `s * fieldFn p 0 s = sin s`;
* `holds_of_polyaSine`: Pólya's theorem gives the base case.

Label: partly derived. The application steps are proved; Pólya's theorem is cited.

Source: G. Pólya, "Über die Nullstellen gewisser ganzer Funktionen",
Math. Z. 2 (1918), 352–383.
-/

namespace MathlibMap.LeeYang

open intervalIntegral Set MeasureTheory

/-- **Cited input (Pólya 1918).** A positive, nondecreasing, integrable weight on `(0, 1)`
has a sine transform with only real zeros. Not proved here. -/
def PolyaSine : Prop :=
  ∀ g : ℝ → ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x) → MonotoneOn g (Ioo 0 1) →
    IntervalIntegrable g volume 0 1 →
    ∀ z : ℂ, (∫ x in (0 : ℝ)..1, (g x : ℂ) * Complex.sin (z * x)) = 0 → z.im = 0

/-- The weight `(1 - x^p)^a`. -/
noncomputable def wt (p a x : ℝ) : ℝ := (1 - x ^ p) ^ a

/-- Minus the derivative of the weight: `a (1 - x^p)^(a-1) · p x^(p-1)`. -/
noncomputable def gd (p a x : ℝ) : ℝ := a * (1 - x ^ p) ^ (a - 1) * (p * x ^ (p - 1))

lemma one_sub_rpow_pos {p x : ℝ} (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x ^ p := by
  have : x ^ p < 1 := Real.rpow_lt_one hx.1.le hx.2 (by linarith)
  linarith

lemma wt_hasDerivAt {p a x : ℝ} (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wt p a) (-gd p a x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ p) (-(p * x ^ (p - 1))) x := h1.const_sub 1
  have h3 := h2.rpow_const (p := a) (Or.inl (one_sub_rpow_pos hp hx).ne')
  have hf : wt p a = fun y : ℝ => (1 - y ^ p) ^ a := rfl
  rw [hf]
  convert h3 using 1
  simp only [gd]
  ring

lemma wt_continuous {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) : Continuous (wt p a) :=
  (continuous_const.sub (continuous_id.rpow_const fun _ => Or.inr (by linarith))).rpow_const
    fun _ => Or.inr ha

lemma wt_one {p a : ℝ} (ha : 0 < a) : wt p a 1 = 0 := by
  simp [wt, Real.zero_rpow ha.ne']

lemma gd_pos {p a x : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < gd p a x := by
  have h1 := Real.rpow_pos_of_pos (one_sub_rpow_pos hp hx) (a - 1)
  have h2 := Real.rpow_pos_of_pos hx.1 (p - 1)
  exact mul_pos (mul_pos ha h1) (mul_pos (by linarith) h2)

lemma gd_mono {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    MonotoneOn (gd p a) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hpx : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx.1.le hxy (by linarith)
  have hby := one_sub_rpow_pos hp hy
  have h1 : (1 - x ^ p) ^ (a - 1) ≤ (1 - y ^ p) ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hby (by linarith) (by linarith)
  have h2 : x ^ (p - 1) ≤ y ^ (p - 1) := Real.rpow_le_rpow hx.1.le hxy (by linarith)
  have h0' : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx.1.le _
  have h3 : (1 - x ^ p) ^ (a - 1) * (p * x ^ (p - 1)) ≤
      (1 - y ^ p) ^ (a - 1) * (p * y ^ (p - 1)) :=
    mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by linarith)) (mul_nonneg (by linarith) h0')
      (Real.rpow_nonneg hby.le _)
  calc gd p a x = a * ((1 - x ^ p) ^ (a - 1) * (p * x ^ (p - 1))) := by simp only [gd]; ring
    _ ≤ a * ((1 - y ^ p) ^ (a - 1) * (p * y ^ (p - 1))) := mul_le_mul_of_nonneg_left h3 ha0.le
    _ = gd p a y := by simp only [gd]; ring

lemma gd_integrableOn {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) :
    IntegrableOn (gd p a) (Ioc 0 1) := by
  have hc : ContinuousOn (fun x => -wt p a x) (Icc 0 1) :=
    (wt_continuous hp ha.le).neg.continuousOn
  refine integrableOn_deriv_of_nonneg (g' := gd p a) hc (fun x hx => ?_)
    (fun x hx => (gd_pos hp ha hx).le)
  have h := (wt_hasDerivAt (a := a) hp hx).neg
  rw [neg_neg] at h
  exact h

lemma gd_intervalIntegrable {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) :
    IntervalIntegrable (gd p a) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (gd_integrableOn hp ha)

lemma hasDerivAt_sin_mul (s : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.sin (s * y)) (Complex.cos (s * x) * s) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.sin (s * z)) (Complex.cos (s * x) * (s * 1)) (x : ℂ) :=
    HasDerivAt.comp (x : ℂ) (Complex.hasDerivAt_sin _) ((hasDerivAt_id (x : ℂ)).const_mul s)
  simpa using h.comp_ofReal

lemma continuous_sin_mul (s : ℂ) : Continuous fun y : ℝ => Complex.sin (s * y) :=
  Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)

lemma continuous_cos_mul (s : ℂ) : Continuous fun y : ℝ => Complex.cos (s * y) :=
  Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Integration by parts: `s · fieldFn p a s = ∫₀¹ g(x) sin(s x) dx` for `0 < a`. -/
theorem mul_fieldFn_eq {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (s : ℂ) :
    s * fieldFn p a s = ∫ x in (0 : ℝ)..1, (gd p a x : ℂ) * Complex.sin (s * x) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (wt p a y : ℂ) * Complex.sin (s * y))
        ((wt p a x : ℂ) * Complex.cos (s * x) * s - (gd p a x : ℂ) * Complex.sin (s * x)) x := by
    intro x hx
    have hw : HasDerivAt (fun y : ℝ => (wt p a y : ℂ)) ((-gd p a x : ℝ) : ℂ) x :=
      (wt_hasDerivAt hp hx).ofReal_comp
    convert hw.mul (hasDerivAt_sin_mul s x) using 1
    push_cast
    ring
  have hcont : ContinuousOn (fun y : ℝ => (wt p a y : ℂ) * Complex.sin (s * y)) (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp (wt_continuous hp ha.le)).mul
      (continuous_sin_mul s)).continuousOn
  have hi1 : IntervalIntegrable (fun x : ℝ => (wt p a x : ℂ) * Complex.cos (s * x) * s)
      volume 0 1 :=
    (((Complex.continuous_ofReal.comp (wt_continuous hp ha.le)).mul
      (continuous_cos_mul s)).mul continuous_const).intervalIntegrable 0 1
  have hgC : IntervalIntegrable (fun x : ℝ => (gd p a x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (gd_integrableOn hp ha).ofReal
  have hi2 : IntervalIntegrable (fun x : ℝ => (gd p a x : ℂ) * Complex.sin (s * x)) volume 0 1 :=
    hgC.mul_continuousOn (continuous_sin_mul s).continuousOn
  have hftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv (hi1.sub hi2)
  rw [integral_sub hi1 hi2, intervalIntegral.integral_mul_const] at hftc
  simp only [wt_one ha, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, mul_zero,
    Complex.sin_zero, sub_zero] at hftc
  have hfield : fieldFn p a s = ∫ x in (0 : ℝ)..1, (wt p a x : ℂ) * Complex.cos (s * x) := rfl
  rw [hfield, mul_comm]
  exact sub_eq_zero.1 hftc

/-- The case `a = 0`: `s · fieldFn p 0 s = sin s`. -/
theorem mul_fieldFn_zero (p : ℝ) (s : ℂ) : s * fieldFn p 0 s = Complex.sin s := by
  have hftc := integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.sin (s * y))
    (fun x _ => hasDerivAt_sin_mul s x)
    (((continuous_cos_mul s).mul continuous_const).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at hftc
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.sin_zero,
    sub_zero] at hftc
  have hfield : fieldFn p 0 s = ∫ x in (0 : ℝ)..1, Complex.cos (s * x) := by
    simp [fieldFn]
  rw [hfield, mul_comm, hftc]

/-- **Base case from Pólya 1918.** If Pólya's theorem holds, the Lee–Yang transform has only
real zeros for `1 ≤ p` and `0 ≤ a ≤ 1`. -/
theorem holds_of_polyaSine (hP : PolyaSine) {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : Holds p a := by
  intro s hs
  rcases ha0.eq_or_lt with rfl | ha
  · have h := mul_fieldFn_zero p s
    rw [hs, mul_zero] at h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h.symm
    rw [hk]
    simp
  · have h := mul_fieldFn_eq hp ha s
    rw [hs, mul_zero] at h
    exact hP (gd p a) (fun x hx => gd_pos hp ha hx) (gd_mono hp ha ha1)
      (gd_intervalIntegrable hp ha) s h.symm

end MathlibMap.LeeYang
