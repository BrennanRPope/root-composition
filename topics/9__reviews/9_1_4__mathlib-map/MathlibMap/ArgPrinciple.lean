import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The argument principle and Rouché's theorem on a circle, from Mathlib's parts (page 9.1.4)

Mathlib (v4.37.0-rc1) has no argument principle and no Rouché theorem by name, but it has every
part. This file puts them together.

* `argument_principle`: if `f` is analytic on a closed disc and has no zero on its edge, the circle
  integral of `f'/f` is `2πi` times the number of zeros inside, counted with multiplicity (the sum
  of Mathlib's `divisor`).
* `rouche_slit`: if `f/g` stays off the negative real axis on the edge, `f` and `g` have the same
  number of zeros inside. `rouche` is the leash case `‖f - g‖ < ‖g‖`, which keeps `f/g` within 1 of 1.
* `no_zero_of_rouche_slit`, `no_zero_of_rouche`: if moreover `g` has no zero in the disc, neither
  has `f`.

How the argument principle goes, in plain words. Mathlib's `extract_zeros_poles` writes `f` as
`∏ (z - u)^(n u) · g` on the disc, with `g` analytic and never zero there. The log-derivative turns
the product into a sum: `f'/f = ∑ n u /(z - u) + g'/g`. Each `1/(z - u)` goes once around the circle
(`2πi`), and `g'/g` is analytic on the whole disc, so it contributes nothing (Cauchy). Rouché follows
because on the edge `f = g · (f/g)` with `f/g` off the negative real axis, so `log (f/g)`
is a function on the circle and `(f/g)'/(f/g)`, its derivative, integrates to zero.

Read in the theory's words, the integral of `f'/f` is the helix lift: it adds up the turning of the
arrow `f(z)` as `z` goes once around (its real part, the stretch, comes back to where it started).
The core-library twin is `Lean_9_2_5_2__RoucheZeros.lean`: `argument_principle` there counts the
turns of a polynomial with listed roots on a sampled loop; this file needs no listed roots and no
samples, which is the gap Round 7 of the proof-move showcase left open for Lee–Yang.

Assumptions: analytic on a neighbourhood of the closed disc (`AnalyticOnNhd`), radius positive,
no zero on the edge (implied by the strict inequality in Rouché, or by `f/g` in the slit plane).
The slit form (Dec 11) is what the Lee–Yang comparisons need: the earlier half-turn tests ask
exactly that the ratio of the real transform to a zero-free model never points along the negative
real axis.

Known vs new: all these statements (the slit form is a standard variant of Rouché's theorem) are textbook complex analysis (Cauchy 1831 for the argument
principle, Rouché 1862). The proof is assembled from Mathlib's `extract_zeros_poles` (Kebekus),
`logDeriv_finprod_zpow_eventuallyEq`, `circleIntegral.integral_sub_inv_of_mem_ball` and Cauchy's
theorem; nothing here is new mathematics. As far as we know Mathlib v4.37.0-rc1 has neither theorem.
-/

namespace MathlibMap.ArgPrinciple

open Complex Metric Set Filter Function Real Topology MeromorphicOn

/-- A function analytic and nonzero at a point has finite order there. -/
lemma ord_ne_top_of_ne_zero {h : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ h x) (hx : h x ≠ 0) :
    meromorphicOrderAt h x ≠ ⊤ :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero ha.meromorphicAt).2
    (nhdsWithin_le_nhds (ha.continuousAt.eventually_ne hx))

/-- The factor `z - u` has finite order everywhere. -/
lemma ord_sub_ne_top (u x : ℂ) : meromorphicOrderAt (· - u) x ≠ ⊤ := by
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (by fun_prop : AnalyticAt ℂ (· - u) x).meromorphicAt).2 ?_
  by_cases hxu : x = u
  · subst hxu
    exact eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.mpr hz
  · exact nhdsWithin_le_nhds ((by fun_prop : Continuous fun z : ℂ => z - u).continuousAt.eventually_ne
      (sub_ne_zero.mpr hxu))

/-- A function analytic on a closed disc and nonzero on its edge has finite order at every point. -/
lemma ord_ne_top_on_disc {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hs : ∀ z ∈ sphere c R, f z ≠ 0) :
    ∀ u ∈ closedBall c R, meromorphicOrderAt f u ≠ ⊤ := by
  have hz₀ : c + R ∈ sphere c R := by simp [mem_sphere_iff_norm, abs_of_pos hR]
  intro u hu
  exact hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c R).isPreconnected (sphere_subset_closedBall hz₀) hu
    (ord_ne_top_of_ne_zero (hf _ (sphere_subset_closedBall hz₀)) (hs _ hz₀))

/-- The circle integral of a finite sum of functions continuous on the circle. -/
lemma circleIntegral_finset_sum {ι : Type*} {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (s : Finset ι)
    (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, ContinuousOn (F i) (sphere c R)) :
    (∮ z in C(c, R), ∑ i ∈ s, F i z) = ∑ i ∈ s, ∮ z in C(c, R), F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ((h a (Finset.mem_insert_self a s)).circleIntegrable hR)
      ((continuousOn_finsetSum s fun i hi => h i (Finset.mem_insert_of_mem hi)).circleIntegrable hR),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- **The argument principle.** If `f` is analytic on the closed disc and has no zero on its edge,
the circle integral of `f'/f` is `2πi` times the number of zeros inside, with multiplicity. -/
theorem argument_principle {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hs : ∀ z ∈ sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), logDeriv f z) =
      2 * π * I * ∑ᶠ u, (divisor f (closedBall c R) u : ℂ) := by
  set U := closedBall c R with hUdef
  set D := divisor f U with hDdef
  have hmf : MeromorphicOn f U := hf.meromorphicOn
  have hord := ord_ne_top_on_disc hR hf hs
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  obtain ⟨g, hg, hg0, hfg⟩ := hmf.extract_zeros_poles (fun u => hord u u.2) hfin
  set φ := factorizedRational (D : ℂ → ℤ) with hφdef
  have hmφ : MeromorphicOn φ U := (FactorizedRational.meromorphicNFOn (D : ℂ → ℤ) U).meromorphicOn
  have hmg : MeromorphicOn g U := hg.meromorphicOn
  have hgord : ∀ x ∈ U, meromorphicOrderAt g x ≠ ⊤ := fun x hx =>
    ord_ne_top_of_ne_zero (hg x hx) (hg0 ⟨x, hx⟩)
  have hφord : ∀ x ∈ U, meromorphicOrderAt φ x ≠ ⊤ := fun x _ =>
    FactorizedRational.meromorphicOrderAt_ne_top _
  -- `f = φ g` off a discrete set, and so are their logarithmic derivatives
  have hfg' : f =ᶠ[codiscreteWithin U] φ * g := by
    filter_upwards [hfg] with z hz
    simpa [Pi.smul_apply, smul_eq_mul] using hz
  have hder := hmf.deriv_eventuallyEq_codiscreteWithin (hmφ.mul hmg) hfg'
  have h1 : logDeriv f =ᶠ[codiscreteWithin U] logDeriv (φ * g) := by
    filter_upwards [hfg', hder] with z h₁ h₂
    rw [logDeriv_apply, logDeriv_apply, h₂, h₁]
  have h2 := hmφ.logDeriv_mul_eventuallyEq hmg hφord hgord
  have h3 : logDeriv φ =ᶠ[codiscreteWithin U] fun z => ∑ᶠ u, D u • logDeriv (· - u) z :=
    MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq (F := fun u => (· - u)) (d := (D : ℂ → ℤ))
      hfin (fun u x _ => (by fun_prop : AnalyticAt ℂ (· - u) x).meromorphicAt)
      (fun u x _ => ord_sub_ne_top u x)
  have hsum : ∀ z, (∑ᶠ u, D u • logDeriv (· - u) z) =
      ∑ u ∈ hfin.toFinset, (D u : ℂ) * (z - u)⁻¹ := by
    intro z
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ ?_]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [zsmul_eq_mul, logDeriv_apply]
      simp
    · intro u hu
      simp only [Finite.coe_toFinset, mem_support] at hu ⊢
      contrapose! hu
      simp [hu]
  have hU : logDeriv f =ᶠ[codiscreteWithin U]
      fun z => ∑ u ∈ hfin.toFinset, (D u : ℂ) * (z - u)⁻¹ + logDeriv g z := by
    filter_upwards [h1, h2, h3] with z e1 e2 e3
    rw [e1, e2, Pi.add_apply, e3, hsum]
  have hS : logDeriv f =ᶠ[codiscreteWithin (sphere c |R|)]
      fun z => ∑ u ∈ hfin.toFinset, (D u : ℂ) * (z - u)⁻¹ + logDeriv g z :=
    codiscreteWithin_mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall) hU
  rw [circleIntegral.circleIntegral_congr_codiscreteWithin hS hR.ne']
  -- every zero is strictly inside
  have hball : ∀ u ∈ hfin.toFinset, u ∈ ball c R := by
    intro u hu
    rw [Finite.mem_toFinset] at hu
    have huU : u ∈ U := D.supportWithinDomain hu
    have hfu : f u = 0 := by
      by_contra hne
      apply hu
      rw [hDdef, hf.divisor_apply huU, (hf u huU).analyticOrderAt_eq_zero.mpr hne]
      simp
    rcases (mem_closedBall.mp huU).lt_or_eq with h | h
    · exact mem_ball.mpr h
    · exact absurd hfu (hs u (mem_sphere.mpr h))
  have hcont : ∀ u ∈ hfin.toFinset,
      ContinuousOn (fun z => (D u : ℂ) * (z - u)⁻¹) (sphere c R) := by
    intro u hu
    refine continuousOn_const.mul
      ((by fun_prop : Continuous fun z : ℂ => z - u).continuousOn.inv₀ fun z hz heq => ?_)
    rw [sub_eq_zero] at heq
    subst heq
    exact absurd (mem_sphere.mp hz) (ne_of_lt (mem_ball.mp (hball _ hu)))
  have hgl : ∀ z ∈ U, AnalyticAt ℂ (logDeriv g) z := fun z hz =>
    (hg z hz).deriv.div (hg z hz) (hg0 ⟨z, hz⟩)
  have hgcont : ContinuousOn (logDeriv g) (sphere c R) := fun z hz =>
    (hgl z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hg_int : (∮ z in C(c, R), logDeriv g z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
      (fun z hz => (hgl z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hgl z (ball_subset_closedBall hz.1)).differentiableAt)
  rw [circleIntegral.integral_add
      ((continuousOn_finsetSum _ hcont).circleIntegrable hR.le) (hgcont.circleIntegrable hR.le),
    hg_int, add_zero, circleIntegral_finset_sum hR.le _ _ hcont]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hs' := circleIntegral.integral_smul (D u : ℂ) (fun z => (z - u)⁻¹) c R
    simp only [smul_eq_mul] at hs'
    rw [hs', circleIntegral.integral_sub_inv_of_mem_ball (hball u hu)]
    ring
  · intro u hu
    simp only [Finite.coe_toFinset, mem_support] at hu ⊢
    exact_mod_cast hu

/-- On the edge, `‖f - g‖ < ‖g‖` keeps both `f` and `g` away from zero. -/
lemma ne_zero_of_lt {a b : ℂ} (h : ‖a - b‖ < ‖b‖) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    rw [zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [norm_zero] at h
    exact (norm_nonneg _).not_gt h

/-- The leash `‖a - b‖ < ‖b‖` puts `a/b` in the disc of radius 1 about 1, inside the slit plane. -/
lemma slit_of_lt {a b : ℂ} (h : ‖a - b‖ < ‖b‖) : a / b ∈ slitPlane := by
  have hb : b ≠ 0 := (ne_zero_of_lt h).2
  have h1 : ‖a / b - 1‖ < 1 := by
    have : a / b - 1 = (a - b) / b := by rw [sub_div, div_self hb]
    rw [this, norm_div, div_lt_one (norm_pos_iff.mpr hb)]
    exact h
  simpa using mem_slitPlane_of_norm_lt_one h1

/-- **Rouché's theorem, slit form.** If `g` has no zero on the edge and `f/g` stays off the negative
real axis there (`f/g ∈ slitPlane`), `f` and `g` have the same number of zeros inside. The ratio then
has a logarithm on the edge, so it winds zero times. -/
theorem rouche_slit {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hg0 : ∀ z ∈ sphere c R, g z ≠ 0) (hslit : ∀ z ∈ sphere c R, f z / g z ∈ slitPlane) :
    ∑ᶠ u, (divisor f (closedBall c R) u : ℂ) = ∑ᶠ u, (divisor g (closedBall c R) u : ℂ) := by
  have hf0 : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz h =>
    slitPlane_ne_zero (hslit z hz) (by rw [h, zero_div])
  set q : ℂ → ℂ := fun z => f z / g z with hq
  have hqz : ∀ z, q z = f z / g z := fun z => rfl
  have hqA : ∀ z ∈ sphere c R, AnalyticAt ℂ q z := fun z hz =>
    (hf z (sphere_subset_closedBall hz)).div (hg z (sphere_subset_closedBall hz)) (hg0 z hz)
  have hq0 : ∀ z ∈ sphere c R, q z ≠ 0 := fun z hz => div_ne_zero (hf0 z hz) (hg0 z hz)
  -- on the edge `f/g` stays off the negative real axis, so it has a logarithm there
  have hqslit : ∀ z ∈ sphere c R, q z ∈ slitPlane := hslit
  -- on the edge, `f'/f = g'/g + q'/q`
  have hsplit : EqOn (logDeriv f) (fun z => logDeriv g z + logDeriv q z) (sphere c R) := by
    intro z hz
    have hgz := hg z (sphere_subset_closedBall hz)
    have hev : f =ᶠ[𝓝 z] g * q := by
      filter_upwards [hgz.continuousAt.eventually_ne (hg0 z hz)] with x hx
      rw [Pi.mul_apply, hqz, mul_div_cancel₀ _ hx]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_mul z (hg0 z hz) (hq0 z hz) hgz.differentiableAt (hqA z hz).differentiableAt]
  have hgl : ContinuousOn (logDeriv g) (sphere c R) := fun z hz =>
    ((hg z (sphere_subset_closedBall hz)).deriv.div (hg z (sphere_subset_closedBall hz))
      (hg0 z hz)).continuousAt.continuousWithinAt
  have hql : ContinuousOn (logDeriv q) (sphere c R) := fun z hz =>
    ((hqA z hz).deriv.div (hqA z hz) (hq0 z hz)).continuousAt.continuousWithinAt
  have hq_int : (∮ z in C(c, R), logDeriv q z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le fun z hz =>
      ((hqA z hz).differentiableAt.hasDerivAt.clog (hqslit z hz)).hasDerivWithinAt
  have hint : (∮ z in C(c, R), logDeriv f z) = ∮ z in C(c, R), logDeriv g z := by
    rw [circleIntegral.integral_congr hR.le hsplit,
      circleIntegral.integral_add (hgl.circleIntegrable hR.le) (hql.circleIntegrable hR.le),
      hq_int, add_zero]
  rw [argument_principle hR hf hf0, argument_principle hR hg hg0] at hint
  exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]) hint

/-- **Rouché's theorem.** If `‖f - g‖ < ‖g‖` on the circle, then `f/g` sits in the disc of radius 1
about 1 there, which is inside the slit plane, so `rouche_slit` applies. -/
theorem rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hlt : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    ∑ᶠ u, (divisor f (closedBall c R) u : ℂ) = ∑ᶠ u, (divisor g (closedBall c R) u : ℂ) := by
  exact rouche_slit hR hf hg (fun z hz => (ne_zero_of_lt (hlt z hz)).2)
    fun z hz => slit_of_lt (hlt z hz)

/-- **No zeros, borrowed (slit form).** If `g` has no zero in the closed disc and `f/g` stays off the
negative real axis on its edge, then `f` has no zero in the closed disc either. -/
theorem no_zero_of_rouche_slit {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hg0 : ∀ z ∈ closedBall c R, g z ≠ 0)
    (hslit : ∀ z ∈ sphere c R, f z / g z ∈ slitPlane) :
    ∀ z ∈ closedBall c R, f z ≠ 0 := by
  set U := closedBall c R with hUdef
  have hDg : ∀ u, divisor g U u = 0 := by
    intro u
    by_cases hu : u ∈ U
    · rw [hg.divisor_apply hu, (hg u hu).analyticOrderAt_eq_zero.mpr (hg0 u hu)]
      simp
    · exact (divisor g U).apply_eq_zero_of_notMem hu
  have hsum := rouche_slit hR hf hg (fun z hz => hg0 z (sphere_subset_closedBall hz)) hslit
  rw [← hUdef] at hsum
  simp only [hDg, Int.cast_zero, finsum_zero] at hsum
  have hfin := (divisor f U).finiteSupport (isCompact_closedBall c R)
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun u hu => by
      simp only [Finite.coe_toFinset, mem_support] at hu ⊢
      exact_mod_cast hu)] at hsum
  have hsumZ : ∑ u ∈ hfin.toFinset, divisor f U u = 0 := by exact_mod_cast hsum
  have hnn : ∀ u, 0 ≤ divisor f U u := fun u => hf.divisor_nonneg u
  have hD0 : ∀ u, divisor f U u = 0 := by
    intro u
    by_cases hu : u ∈ hfin.toFinset
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsumZ u hu
    · simpa [Finite.mem_toFinset] using hu
  have hf0 : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz h =>
    slitPlane_ne_zero (hslit z hz) (by rw [h, zero_div])
  intro z hz hfz
  have hm : meromorphicOrderAt f z ≠ ⊤ := ord_ne_top_on_disc hR hf hf0 z hz
  have h0 : (meromorphicOrderAt f z).untop₀ = 0 := by
    rw [← hf.meromorphicOn.divisor_apply hz]
    exact hD0 z
  have hmz : meromorphicOrderAt f z = 0 := by
    lift meromorphicOrderAt f z to ℤ using hm with m hm'
    rw [WithTop.untop₀_coe] at h0
    rw [h0]
    rfl
  exact ((hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hmz) hfz

/-- **No zeros, borrowed (leash form).** If `g` has no zero in the closed disc and `‖f - g‖ < ‖g‖`
on its edge, then `f` has no zero in the closed disc either. -/
theorem no_zero_of_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hg0 : ∀ z ∈ closedBall c R, g z ≠ 0)
    (hlt : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    ∀ z ∈ closedBall c R, f z ≠ 0 :=
  no_zero_of_rouche_slit hR hf hg hg0 fun z hz => slit_of_lt (hlt z hz)

end MathlibMap.ArgPrinciple
