import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Lee–Yang, the Kummer model: no zeros off the real line, by a helix lift

The model weight is `t^(A-1) (1-t)^(B-1)` on `[0,1]` (`A = p`, `B = a` in the Lee–Yang problem),
and its transform `M₀(w) = ∫₀¹ t^(A-1) (1-t)^(B-1) e^(w t) dt` is Kummer's function up to a
constant. `mom_ne_zero` proves that `M₀` has no zeros in the open right half-plane when `B ≤ A`
(so `a ≤ p`, the edge `a = p` included), and none on the imaginary axis either when `B < A`.

The proof is one argument for the whole range. Walk out along the ray `r ↦ r w₀` and watch the
arrow `u(r) = M₀(r w₀)`. Its turning speed is `Im(ū u')/|u|²`. The energy
`E(r) = r^C e^(-r x₀) (Im(ū u') - (y₀/2)|u|²)` with `C = A + B` is zero at `r = 0`, and zero at
`r = 1` if `w₀` is a zero; but Kummer's equation makes its slope `y₀` times a positive amount,
so `y₀ = 0`, and on the real axis `M₀ > 0`. Lean checks every step from the definitions: the
derivative under the integral (`hasDerivAt_mom`), Kummer's three-term relation by integration
by parts (`kummer_rel`), the energy slope (`energy_alg`), and the sign at the start
(`mom_real_pos`).

Known vs new: Hille's ray method (1922) is classical and gives the same statement through the
Whittaker form (`κ = (a - p)/2 ≤ 0`); whether the statement itself is in print is unconfirmed. The
form here, an energy taken straight from the three-term relation with no differential equation
solved, is ours as far as we know (novelty unsure).

What this file does not prove: the step from "no zeros in the right half-plane" to "the cosine
transform has only real zeros" is the classical Hermite–Biehler / Phragmén–Lindelöf input, and the
step from this model to the real Lee–Yang weight is open.
-/

namespace MathlibMap.LeeYangWinding
open intervalIntegral Set MeasureTheory Complex

/-- The Laplace-type transform `∫₀¹ c(t) e^(w t) dt` of a real weight `c`. -/
noncomputable def lap (c : ℝ → ℝ) (w : ℂ) : ℂ := ∫ t in (0:ℝ)..1, (c t : ℂ) * cexp (w * t)

lemma hasDerivAt_lap {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 1) (w0 : ℂ) (r0 : ℝ) :
    HasDerivAt (fun r : ℝ => lap c (r * w0)) (w0 * lap (fun t => t * c t) (r0 * w0)) r0 := by
  set K := ‖w0‖ * Real.exp (‖w0‖ * (|r0| + 1))
  have hcC : IntervalIntegrable (fun t => (c t : ℂ)) volume 0 1 := ⟨hc.1.ofReal, hc.2.ofReal⟩
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (fun t : ℝ => (c t : ℂ) * cexp ((r:ℂ) * w0 * t))
      (volume.restrict (uIoc 0 1)) := fun r =>
    (hcC.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => cexp ((r:ℂ) * w0 * t)).continuousOn
      ).1.aestronglyMeasurable
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (a := 0) (b := 1) (x₀ := r0) (s := Metric.ball r0 1)
    (F := fun r t => (c t : ℂ) * cexp ((r:ℂ) * w0 * t))
    (F' := fun r t => (c t : ℂ) * (w0 * t * cexp ((r:ℂ) * w0 * t)))
    (bound := fun t => ‖(c t : ℂ)‖ * K)
    (Metric.ball_mem_nhds _ one_pos) (Filter.Eventually.of_forall hmeas)
    (hcC.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => cexp ((r0:ℂ) * w0 * t)).continuousOn)
    ((hcC.mul_continuousOn (by fun_prop : Continuous fun t : ℝ =>
      w0 * t * cexp ((r0:ℂ) * w0 * t)).continuousOn).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht r hr => by
      rw [uIoc_of_le zero_le_one] at ht
      have hr' : |r| ≤ |r0| + 1 := by
        have := Metric.mem_ball.1 hr; rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub r r0; linarith
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have h1 : ‖cexp ((r:ℂ) * w0 * t)‖ ≤ Real.exp (‖w0‖ * (|r0| + 1)) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.2
        calc ((r:ℂ) * w0 * t).re ≤ ‖(r:ℂ) * w0 * t‖ := Complex.re_le_norm _
          _ = |r| * ‖w0‖ * t := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos ht.1]
          _ ≤ ‖w0‖ * (|r0| + 1) := by
              have := mul_le_mul hr' ht.2 ht.1.le (by positivity)
              nlinarith [norm_nonneg w0]
      calc ‖w0‖ * t * ‖cexp ((r:ℂ) * w0 * t)‖ ≤ ‖w0‖ * 1 * Real.exp (‖w0‖ * (|r0| + 1)) := by
            gcongr; exact ht.2
        _ = K := by ring)
    (hcC.norm.mul_const K)
    (Filter.Eventually.of_forall fun t ht r hr => by
      have h := ((hasDerivAt_id (r:ℝ)).ofReal_comp.mul_const (w0 * t)).cexp
      have h2 := h.const_mul (c t : ℂ)
      convert h2 using 1
      · ext r; simp [mul_assoc]
      · simp [mul_comm, mul_left_comm, mul_assoc])
  have e1 : (fun r : ℝ => lap c (r * w0)) = fun r : ℝ => ∫ t in (0:ℝ)..1, (c t : ℂ) * cexp ((r:ℂ) * w0 * t) := by
    ext r; simp [lap, mul_assoc]
  rw [e1]
  convert key.2 using 1
  rw [lap, ← intervalIntegral.integral_const_mul]
  congr 1; ext t; push_cast; ring

/-- The Beta weight `t^(A-1) (1-t)^(B-1)` (Kummer's function is its transform). -/
noncomputable def kw (A B t : ℝ) : ℝ := t ^ (A - 1) * (1 - t) ^ (B - 1)

/-- Moments `M_j(w) = ∫₀¹ t^j kw(t) e^(w t) dt`. -/
noncomputable def mom (A B : ℝ) (j : ℕ) (w : ℂ) : ℂ := lap (fun t => t ^ j * kw A B t) w

lemma kw_intervalIntegrable {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) :
    IntervalIntegrable (kw A B) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (B - 1)) volume 0 1 := by
    have := (intervalIntegrable_rpow' (a := 0) (b := 1) (r := B - 1) (by linarith)).comp_sub_left 1
    simpa using this.symm
  exact h1.continuousOn_mul ((Real.continuous_rpow_const (by linarith)).continuousOn)

lemma momw_intervalIntegrable {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (j : ℕ) :
    IntervalIntegrable (fun t => t ^ j * kw A B t) volume 0 1 :=
  (kw_intervalIntegrable hA hB).continuousOn_mul (continuous_pow j).continuousOn

lemma hasDerivAt_mom {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (j : ℕ) (w0 : ℂ) (r0 : ℝ) :
    HasDerivAt (fun r : ℝ => mom A B j (r * w0)) (w0 * mom A B (j + 1) (r0 * w0)) r0 := by
  have h := hasDerivAt_lap (momw_intervalIntegrable hA hB j) w0 r0
  have e : (fun t : ℝ => t * (t ^ j * kw A B t)) = fun t => t ^ (j + 1) * kw A B t := by
    ext t; ring
  rw [e] at h; exact h

lemma integrable_mom_integrand {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (j : ℕ) (w : ℂ) :
    IntervalIntegrable (fun t : ℝ => ((t ^ j * kw A B t : ℝ) : ℂ) * cexp (w * t)) volume 0 1 := by
  have hC : IntervalIntegrable (fun t : ℝ => ((t ^ j * kw A B t : ℝ) : ℂ)) volume 0 1 :=
    ⟨(momw_intervalIntegrable hA hB j).1.ofReal, (momw_intervalIntegrable hA hB j).2.ofReal⟩
  exact hC.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => cexp (w * t)).continuousOn

/-- **Kummer's relation**, by one integration by parts: `w M₂ + (C - w) M₁ - A M₀ = 0`, `C = A + B`. -/
theorem kummer_rel {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (w : ℂ) :
    w * mom A B 2 w + (((A + B : ℝ) : ℂ) - w) * mom A B 1 w - A * mom A B 0 w = 0 := by
  set h : ℝ → ℂ := fun t => ((t ^ A * (1 - t) ^ B : ℝ) : ℂ) * cexp (w * t)
  set f : ℕ → ℝ → ℂ := fun j t => ((t ^ j * kw A B t : ℝ) : ℂ) * cexp (w * t) with hf
  set h' : ℝ → ℂ := fun t => (A : ℂ) * f 0 t - ((A + B : ℝ) : ℂ) * f 1 t + w * f 1 t - w * f 2 t
    with hh'
  have hcont : ContinuousOn h (Icc 0 1) := by
    have c1 : Continuous fun t : ℝ => t ^ A := Real.continuous_rpow_const (by linarith)
    have c2 : Continuous fun t : ℝ => (1 - t) ^ B :=
      (Real.continuous_rpow_const hB.le).comp (continuous_const.sub continuous_id)
    exact (Complex.continuous_ofReal.comp (c1.mul c2)).mul (by fun_prop) |>.continuousOn
  have hderiv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun x : ℝ => x ^ A) (A * t ^ (A - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ B) (-1 * B * (1 - t) ^ (B - 1)) t :=
      ((hasDerivAt_id t).const_sub 1).rpow_const (Or.inl ht1)
    have d3 := ((d1.mul d2).ofReal_comp).mul
      (((hasDerivAt_id (t:ℝ)).ofReal_comp.const_mul w).cexp)
    have eA : t ^ A = t * t ^ (A - 1) := by
      rw [Real.rpow_sub_one ht0]; field_simp
    have eB : (1 - t) ^ B = (1 - t) * (1 - t) ^ (B - 1) := by
      rw [Real.rpow_sub_one ht1]; field_simp
    convert d3 using 1
    · ext x; simp [h]
    · rw [hh']; simp only [hf, kw, Pi.mul_apply, id]; rw [eA, eB]; push_cast; ring
  have i : ∀ j, IntervalIntegrable (f j) volume 0 1 := fun j => integrable_mom_integrand hA hB j w
  have hint : IntervalIntegrable h' volume 0 1 :=
    ((((i 0).const_mul _).sub ((i 1).const_mul _)).add ((i 1).const_mul _)).sub ((i 2).const_mul _)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  have h0 : h 0 = 0 := by simp [h, Real.zero_rpow (by linarith : A ≠ 0)]
  have h1 : h 1 = 0 := by simp [h, Real.zero_rpow hB.ne']
  rw [h0, h1, sub_zero, hh'] at hftc
  rw [intervalIntegral.integral_sub (((((i 0).const_mul _).sub ((i 1).const_mul _)).add
      ((i 1).const_mul _))) ((i 2).const_mul _),
    intervalIntegral.integral_add ((((i 0).const_mul _).sub ((i 1).const_mul _)))
      ((i 1).const_mul _),
    intervalIntegral.integral_sub ((i 0).const_mul _) ((i 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have e : ∀ j, (∫ t in (0:ℝ)..1, f j t) = mom A B j w := fun j => rfl
  rw [e, e, e] at hftc
  linear_combination -hftc

/-- The algebra behind the turning identity: with Kummer's relation along the ray, the derivative
of the energy collapses to `y₀ e |u|² (x₀ r^C / 2 + (A - C/2) r^(C-1))`. Here `P = r^(C-1)`. -/
lemma energy_alg (C A r P e : ℝ) (w0 u v v' : ℂ)
    (hode : (r : ℂ) * v' = -((C : ℂ) - r * w0) * v + A * w0 * u) :
    (C * P - w0.re * r * P) * e * ((star u * v).im - w0.im / 2 * (star u * u).re)
      + r * P * e * ((star v * v + star u * v').im - w0.im / 2 * (star v * u + star u * v).re)
      = w0.im * e * Complex.normSq u * (w0.re / 2 * (r * P) + (A - C / 2) * P) := by
  obtain ⟨x0, y0⟩ := w0; obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v; obtain ⟨d1, d2⟩ := v'
  have hre := congrArg Complex.re hode
  have him := congrArg Complex.im hode
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] at hre him
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.normSq_apply]
  linear_combination (P * e * u1) * him - (P * e * u2) * hre

lemma mom_real_pos {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (x : ℝ) : 0 < (mom A B 0 (x : ℂ)).re := by
  have hI := integrable_mom_integrand hA hB 0 (x : ℂ)
  have e : (mom A B 0 (x : ℂ)).re = ∫ t in (0:ℝ)..1, kw A B t * Real.exp (x * t) := by
    simp only [mom, lap]
    have hr := intervalIntegral_re hI
    simp only [RCLike.re_to_complex] at hr
    rw [← hr]
    congr 1; ext t
    rw [show ((x : ℂ) * t) = ((x * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    simp [-Complex.ofReal_exp]
  rw [e]
  refine intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · exact (kw_intervalIntegrable hA hB).mul_continuousOn (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (x * t)).continuousOn
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.2]) _))
      (Real.exp_pos _)

lemma hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

lemma hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

/-- **The turning identity (helix lift along a ray).** Kummer's transform has no zeros in the open
right half-plane when `B ≤ A`, and none on the imaginary axis either when `B < A`.

Along the ray `r ↦ r w₀` put `u(r) = M₀(r w₀)`. The energy
`E(r) = r^C e^(-r x₀) (Im(ū u') - (y₀/2) |u|²)`, which is `|u|²` times the turning speed of the arrow
`u` less a fixed rate, vanishes at `r = 0` and at a zero `r = 1`, while its derivative is `y₀` times
a positive quantity. So no zero can sit off the real axis, and on the positive real axis `M₀ > 0`. -/
theorem mom_ne_zero {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (w0 : ℂ)
    (h : (0 < w0.re ∧ B ≤ A) ∨ (0 ≤ w0.re ∧ B < A)) : mom A B 0 w0 ≠ 0 := by
  intro hz
  have hx0 : 0 ≤ w0.re := by rcases h with h | h <;> linarith [h.1]
  have hBA : B ≤ A := by rcases h with h | h <;> linarith [h.2]
  by_cases hy : w0.im = 0
  · have hw : w0 = ((w0.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy])
    have := mom_real_pos hA hB w0.re
    rw [← hw, hz] at this; simp at this
  set C := A + B with hCdef
  have hC1 : 0 ≤ C - 1 := by linarith
  have hC0 : 0 ≤ C := by linarith
  set x0 := w0.re with hx0d
  set y0 := w0.im with hy0d
  set u : ℝ → ℂ := fun r => mom A B 0 (r * w0) with hudef
  set v : ℝ → ℂ := fun r => w0 * mom A B 1 (r * w0) with hvdef
  set v' : ℝ → ℂ := fun r => w0 * (w0 * mom A B 2 (r * w0)) with hv'def
  have hu : ∀ r, HasDerivAt u (v r) r := fun r => hasDerivAt_mom hA hB 0 w0 r
  have hv : ∀ r, HasDerivAt v (v' r) r := fun r => (hasDerivAt_mom hA hB 1 w0 r).const_mul w0
  have uc : Continuous u := continuous_iff_continuousAt.2 fun r => (hu r).continuousAt
  have vc : Continuous v := continuous_iff_continuousAt.2 fun r => (hv r).continuousAt
  have cC : Continuous fun r : ℝ => r ^ C := Real.continuous_rpow_const hC0
  have cC1 : Continuous fun r : ℝ => r ^ (C - 1) := Real.continuous_rpow_const hC1
  set E : ℝ → ℝ := fun r => (r ^ C * Real.exp (-(r * x0))) *
    ((star (u r) * v r).im - y0 / 2 * (star (u r) * u r).re) with hEdef
  set H : ℝ → ℝ := fun r => Real.exp (-(r * x0)) * Complex.normSq (u r) *
    (x0 / 2 * r ^ C + (A - C / 2) * r ^ (C - 1)) with hHdef
  have Hc : Continuous H := by
    simp only [hHdef]
    exact ((by fun_prop : Continuous fun r : ℝ => Real.exp (-(r * x0))).mul
      (Complex.continuous_normSq.comp uc)).mul
      ((continuous_const.mul cC).add (continuous_const.mul cC1))
  have Ec : ContinuousOn E (Icc 0 1) := by
    simp only [hEdef]
    refine Continuous.continuousOn ?_
    refine (cC.mul (by fun_prop)).mul ?_
    exact (Complex.continuous_im.comp ((continuous_star.comp uc).mul vc)).sub
      (continuous_const.mul (Complex.continuous_re.comp ((continuous_star.comp uc).mul uc)))
  have hE : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt E (y0 * H r) r := by
    intro r hr
    have hρ := (Real.hasDerivAt_rpow_const (p := C) (Or.inl hr.1.ne')).mul
      (((hasDerivAt_id r).mul_const x0).neg.exp)
    have hP := hasDerivAt_im' (((hu r).star).mul (hv r))
    have hN := hasDerivAt_re' (((hu r).star).mul (hu r))
    have hraw := hρ.mul (hP.sub (hN.const_mul (y0 / 2)))
    refine hraw.congr_deriv ?_
    have hode : (r : ℂ) * v' r = -((C : ℂ) - r * w0) * v r + A * w0 * u r := by
      have k := kummer_rel hA hB ((r : ℂ) * w0)
      simp only [hudef, hvdef, hv'def]
      rw [← hCdef] at k
      linear_combination w0 * k
    have key := energy_alg C A r (r ^ (C - 1)) (Real.exp (-(r * x0))) w0 (u r) (v r) (v' r) hode
    have hrC : r ^ C = r * r ^ (C - 1) := by
      rw [Real.rpow_sub_one hr.1.ne', mul_div_assoc', mul_comm r, mul_div_assoc,
        div_self hr.1.ne', mul_one]
    rw [← hx0d, ← hy0d] at key
    simp only [hHdef, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, id]
    rw [hrC]
    linear_combination key
  have hint : IntervalIntegrable (fun r => y0 * H r) volume 0 1 :=
    (continuous_const.mul Hc).intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one Ec hE hint
  have hE1 : E 1 = 0 := by simp [hEdef, hudef, hz]
  have hE0 : E 0 = 0 := by simp [hEdef, Real.zero_rpow (by linarith : C ≠ 0)]
  rw [hE1, hE0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hI0 : (∫ r in (0:ℝ)..1, H r) = 0 := by
    rcases mul_eq_zero.1 hftc with h1 | h1
    · exact absurd h1 hy
    · exact h1
  -- the integral of H is positive
  have hHnn : ∀ r, 0 ≤ r → 0 ≤ H r := fun r hr => by
    simp only [hHdef]
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) ?_
    have : 0 ≤ A - C / 2 := by simp only [hCdef]; linarith
    exact add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hr _))
      (mul_nonneg this (Real.rpow_nonneg hr _))
  have hHpos : ∀ r, 0 < r → u r ≠ 0 → 0 < H r := fun r hr hur => by
    simp only [hHdef]
    refine mul_pos (mul_pos (Real.exp_pos _) (Complex.normSq_pos.2 hur)) ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 ≤ A - C / 2 := by simp only [hCdef]; linarith
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.rpow_pos_of_pos hr _))
        (mul_nonneg this (Real.rpow_pos_of_pos hr _).le)
    · have : 0 < A - C / 2 := by simp only [hCdef]; linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hr _).le)
        (mul_pos this (Real.rpow_pos_of_pos hr _))
  have hu0 : u 0 ≠ 0 := by
    have := mom_real_pos hA hB 0
    intro h0; simp only [hudef, Complex.ofReal_zero, zero_mul] at h0; push_cast at this
    rw [h0] at this; simp at this
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.1 uc.continuousAt (‖u 0‖) (norm_pos_iff.2 hu0)
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have h1 : 0 < ∫ r in (0:ℝ)..d, H r := by
    refine intervalIntegral_pos_of_pos_on (Hc.intervalIntegrable 0 d) (fun r hr => ?_) hd0
    refine hHpos r hr.1 (fun hur => ?_)
    have hrδ : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      linarith [hr.2, min_le_left (δ / 2) 1]
    have := hδu hrδ
    rw [hur, dist_eq_norm, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have h2 : 0 ≤ ∫ r in d..1, H r :=
    intervalIntegral.integral_nonneg hd1 (fun r hr => hHnn r (by linarith [hr.1]))
  rw [← intervalIntegral.integral_add_adjacent_intervals (Hc.intervalIntegrable 0 d)
    (Hc.intervalIntegrable d 1)] at hI0
  linarith

end MathlibMap.LeeYangWinding
