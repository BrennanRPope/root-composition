import MathlibMap.LeeYangPolya

/-!
# The holding half as one inequality: the Hermite–Biehler route (page 9.1.4)

Let `g = a p x^(p-1) (1 - x^p)^(a-1)` be minus the slope of the weight (`gd`), and
`F(z) = ∫₀¹ g(x) e^(i z x) dx` its Fourier transform (`slopeFT`). Integration by parts
(`mul_fieldFn_eq`) gives `z · G(z) = (F(z) - F(-z)) / (2i)`.

So if `F` is in the Hermite–Biehler class, `‖F(z)‖ < ‖F(-z)‖` whenever `Im z > 0`
(`HermiteBiehler p a`), then `G` has only real zeros: at a zero off the line `F(z) = F(-z)`,
which the strict inequality forbids in either half-plane.

This route needs no climb and no alternation certificates: the holding half at `(p, a)` is the one
statement `HermiteBiehler p a`. Numerically it holds for `a ≤ p` and fails for `a > p` at every `p`
tested, even `p` included (where `G` stays real for a different reason, Pólya 1927). It is not proved
here for any `a`; this file proves only the deduction, which is elementary.
-/

namespace MathlibMap.LeeYang

open intervalIntegral Set MeasureTheory

/-- Fourier transform of the weight's slope: `F(z) = ∫₀¹ g(x) e^(i z x) dx`. -/
noncomputable def slopeFT (p a : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (gd p a x : ℂ) * Complex.exp (Complex.I * z * x)

/-- The Hermite–Biehler inequality for `F` in the upper half-plane. Not proved here. -/
def HermiteBiehler (p a : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖slopeFT p a z‖ < ‖slopeFT p a (-z)‖

lemma continuous_exp_mul (z : ℂ) : Continuous fun y : ℝ => Complex.exp (Complex.I * z * y) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- `F(z) - F(-z) = 2i ∫₀¹ g(x) sin(z x) dx`. -/
theorem slopeFT_sub_neg {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (z : ℂ) :
    slopeFT p a z - slopeFT p a (-z) =
      2 * Complex.I * ∫ x in (0 : ℝ)..1, (gd p a x : ℂ) * Complex.sin (z * x) := by
  have hgC : IntervalIntegrable (fun x : ℝ => (gd p a x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (gd_integrableOn hp ha).ofReal
  have h1 := hgC.mul_continuousOn (continuous_exp_mul z).continuousOn
  have h2 := hgC.mul_continuousOn (continuous_exp_mul (-z)).continuousOn
  rw [slopeFT, slopeFT, ← integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [Complex.sin]
  have e1 : Complex.I * -z * (x : ℂ) = -(z * x) * Complex.I := by ring
  have e2 : Complex.I * z * (x : ℂ) = z * x * Complex.I := by ring
  rw [e1, e2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The Hermite–Biehler route.** If `F` is Hermite–Biehler, `G` has only real zeros. -/
theorem holds_of_hermiteBiehler {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hHB : HermiteBiehler p a) : Holds p a := by
  intro s hs
  have h := mul_fieldFn_eq hp ha s
  rw [hs, mul_zero] at h
  have heq : slopeFT p a s = slopeFT p a (-s) := by
    have := slopeFT_sub_neg hp ha s
    rw [← h, mul_zero] at this
    exact sub_eq_zero.1 this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have := hHB (-s) (by simpa using hneg)
    rw [neg_neg, heq] at this
    exact lt_irrefl _ this
  · have := hHB s hpos
    rw [heq] at this
    exact lt_irrefl _ this

/-- The holding half at roundness `p` from the Hermite–Biehler inequality alone. -/
theorem holds_band_of_hermiteBiehler {p : ℝ} (hp : 1 ≤ p)
    (hHB : ∀ a : ℝ, 0 < a → a ≤ p → HermiteBiehler p a) :
    ∀ a : ℝ, 0 ≤ a → a ≤ p → Holds p a := by
  intro a ha0 hap
  rcases ha0.eq_or_lt with rfl | ha
  · intro s hs
    have h := mul_fieldFn_zero p s
    rw [hs, mul_zero] at h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h.symm
    rw [hk]
    simp
  · exact holds_of_hermiteBiehler hp ha (hHB a ha hap)

end MathlibMap.LeeYang
