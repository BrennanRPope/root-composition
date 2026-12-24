import FusedAlgebra.Foundations.Lean_9_2_5_4_22__GammaStep

/-!
# Γ(kp/kq) = Γ(p/q): Gamma depends only on the fraction (page 9.2.5.4.23)

Brennan, Dec 13, 2026 ("Prove it next", "Start it"): the same fraction written two ways, such as 2/4 and 1/2, gives
the same Γ. Picture: put u = v^k. The curve v^(kp−1) e^(−v^(kq)) out to Y has 1/k of the area of u^(p−1) e^(−u^q)
out to Y^k, so (kq) · ∫₀^∞ v^(kp−1) e^(−v^(kq)) dv = q · ∫₀^∞ u^(p−1) e^(−u^q) du. Here it is checked term by term on
the e^(−t) series: each term's antiderivative v^(kN)/(kN) is (1/k) · u^N/N at u = v^k. One argument for every
fraction and every k. Core Lean only, no `sorry`.
-/

namespace Moves.Limits.GammaSameFraction

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule
open Moves.Limits.ToInfinity Moves.Limits.GammaFractions Moves.Limits.GammaStep CircleOp.E CircleOp.Cube Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## Two areas whose antiderivatives rise alike -/

/-- **yield area equal scaled area by scaled antiderivative rises** (candidate): two number curves whose antiderivatives rise by
    r times as much, curve by curve, have areas r times apart.
    Interface: takes number curves c on [a, b] and d on [a', b'], a factor r ≥ 0, antiderivatives F k of c's curves
    and G k of d's curves, with G k b' − G k a' = r · (F k b − F k a) for every k; returns area d ≈ r · area c.
    Plain words: If, at every step, the rise of d's antiderivative is r times the rise of c's, then d's area is r
    times c's. This is how a substitution u = g(v) is checked when both antiderivatives are known.
    Formal: (∀ k, CloseAntiderivative (F k) (c.approx k) a b) → (∀ k, CloseAntiderivative (G k) (d.approx k) a' b') →
    (∀ k, G k b' − G k a' = r (F k b − F k a)) → d.area ≈ r · c.area. Familiar name: change of variables in an
    integral, ∫ f(g(v)) g'(v) dv = ∫ f(u) du, when both antiderivatives are in hand; Mathlib has
    `intervalIntegral.integral_comp_mul_deriv`.
    Was: yield area equal scaled area by matching rises (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_area_equal_scaled_area_by_scaled_antiderivative_rises {a b a' b' : α} (c : NumberCurve a b)
    (d : NumberCurve a' b') (hab : a ≤ b) (hab' : a' ≤ b') (r : α) (hr : 0 ≤ r) (F G : Nat → α → α)
    (hF : ∀ k, CloseAntiderivative (F k) (c.approx k) a b) (hG : ∀ k, CloseAntiderivative (G k) (d.approx k) a' b')
    (hFG : ∀ k, G k b' - G k a' = r * (F k b - F k a)) :
    d.area hab' ≈ scale r (c.area hab) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨k1, hk1⟩ := halving_to_zero (fun j => errBar a' b' d.slope j + r * errBar a b c.slope j)
    (fun j => by
      show (errBar a' b' d.slope (j + 1) + r * errBar a b c.slope (j + 1)) * 2 ≤
        errBar a' b' d.slope j + r * errBar a b c.slope j
      rw [← errBar_half a b c.slope j, ← errBar_half a' b' d.slope j]
      constructive_linarith) ε hε
  obtain ⟨M, hM, hFk⟩ := hF (n + k1)
  obtain ⟨M', hM', hGk⟩ := hG (n + k1)
  have eF := yield_area_equal_by_antiderivative_of_fraction_curve hab c.slope_nonneg (c.approx_slope (n + k1)) (F (n + k1)) hM hFk
  have eG := yield_area_equal_by_antiderivative_of_fraction_curve hab' d.slope_nonneg (d.approx_slope (n + k1)) (G (n + k1)) hM' hGk
  have qF := (equal_ofRat_iff _ _).mp eF (n + k1)
  have qG := (equal_ofRat_iff _ _).mp eG (n + k1)
  simp only [Holds, areaUnder] at qF qG
  have aF : errBar a b c.slope (n + k1) ≤ errBar a b c.slope k1 :=
    antitone_of_step (fun j => errBar a b c.slope j)
      (fun j => by have := errBar_half a b c.slope j; have := errBar_nonneg hab c.slope_nonneg (j + 1); constructive_linarith)
      (by constructive_linarith)
  have aG : errBar a' b' d.slope (n + k1) ≤ errBar a' b' d.slope k1 :=
    antitone_of_step (fun j => errBar a' b' d.slope j)
      (fun j => by have := errBar_half a' b' d.slope j; have := errBar_nonneg hab' d.slope_nonneg (j + 1); constructive_linarith)
      (by constructive_linarith)
  have m1 := yield_product_monotone_in_one_input .weak .second (show F (n + k1) b - F (n + k1) a -
    leftSum (c.approx (n + k1)) a b (n + k1) ≤ errBar a b c.slope k1 by constructive_linarith) hr
  simp only [Strictness.bound, ProductInput.withFactor] at m1
  have m2 := yield_product_monotone_in_one_input .weak .second (show leftSum (c.approx (n + k1)) a b (n + k1) -
    (F (n + k1) b - F (n + k1) a) ≤ errBar a b c.slope k1 by constructive_linarith) hr
  simp only [ProductInput.withFactor, Strictness.bound] at m1 m2
  have e := hFG (n + k1)
  refine ⟨leftSum (d.approx (n + k1)) a' b' (n + k1), r * leftSum (c.approx (n + k1)) a b (n + k1),
    d.area_holds hab' (by constructive_linarith), scale_holds r (c.area_holds hab (by constructive_linarith)), ?_, ?_⟩ <;> constructive_linarith

/-! ## The series term by term -/

theorem pow_mul_exp (u : α) (q : Nat) : ∀ L : Nat, (u ^ q) ^ L = u ^ (q * L)
  | 0 => by rw [OrderedFieldFacts.pow_zero, Nat.mul_zero, OrderedFieldFacts.pow_zero]
  | L + 1 => by rw [OrderedFieldFacts.pow_succ, pow_mul_exp u q L, Nat.mul_succ, OrderedFieldFacts.pow_add]

theorem expTerm_mul (c x : α) : ∀ L : Nat, expTerm (c * x) L = expTerm c L * x ^ L
  | 0 => by simp only [expTerm, OrderedFieldFacts.pow_zero]; constructive_linarith
  | L + 1 => by
    simp only [expTerm]
    rw [expTerm_mul c x L, OrderedFieldFacts.pow_succ]
    constructive_linarith

theorem close_same_rise {F G f : α → α} {a b : α} (h : CloseAntiderivative F f a b)
    (hFG : ∀ t, F t = G t) : CloseAntiderivative G f a b := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨M, hM, fun x y hx hxy hy => by rw [← hFG x, ← hFG y]; exact h x y hx hxy hy⟩

theorem close_scale_any {F f : α → α} {a b : α} (c : α) (hF : CloseAntiderivative F f a b) :
    CloseAntiderivative (fun t => c * F t) (fun t => c * f t) a b := by
  by_cases hc : 0 ≤ c
  · exact close_scale c hc hF
  · have h := close_neg (close_scale (-c) (by constructive_linarith) hF)
    exact close_congr (F := fun t => c * F t) (f := fun t => -(-c * f t))
      (by obtain ⟨M, hM, h⟩ := h; exact ⟨M, hM, fun x y hx hxy hy => by
        have := h x y hx hxy hy; dsimp only at this ⊢; constructor <;> constructive_linarith⟩)
      (fun t _ _ => by show -(-c * f t) = c * f t; constructive_ring)

/-- The antiderivative of u^n · (first L terms of e^(−u^q)), q = Q + 1, term by term:
    Σ_{i < L} (−1)^i/i! · u^(n + q i + 1)/(n + q i + 1). -/
def seriesPrim (n Q : Nat) : Nat → α → α
  | 0, _ => 0
  | L + 1, u => seriesPrim n Q L u +
      expTerm (-1 : α) L * (u ^ (n + (Q + 1) * L + 1) * (((n + (Q + 1) * L : Nat) : α) + 1)⁻¹)

/-- `seriesPrim` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem seriesPrim_eq_aggregate (n Q L : Nat) (u : α) : seriesPrim n Q L u = (CircleOp.chain 0 ((List.range L).map fun i =>
    expTerm (-1 : α) i * (u ^ (n + (Q + 1) * i + 1) * (((n + (Q + 1) * i : Nat) : α) + 1)⁻¹))).aggregate :=
  Moves.running_sum_eq_aggregate (fun L => seriesPrim n Q L u) _ rfl (fun _ => rfl) L

theorem seriesPrim_close {X : α} (hX : 0 ≤ X) (n Q : Nat) :
    ∀ L, CloseAntiderivative (seriesPrim n Q L) (fun u => u ^ n * expSum (-(u ^ (Q + 1))) L) 0 X
  | 0 => ⟨0, OrderedFieldFacts.le_refl, fun x y _ _ _ => by simp only [seriesPrim, expSum]; constructor <;> constructive_linarith⟩
  | L + 1 => by
    have hN : (0 : α) < ((n + (Q + 1) * L : Nat) : α) + 1 := by
      have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n + (Q + 1) * L); constructive_linarith
    have hw := inv_nonneg_of_pos hN
    have one : (((n + (Q + 1) * L : Nat) : α) + 1)⁻¹ * (((n + (Q + 1) * L : Nat) : α) + 1) = 1 :=
      OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hN)
    have term := close_scale_any (expTerm (-1 : α) L)
      (close_scale (((n + (Q + 1) * L : Nat) : α) + 1)⁻¹ hw (close_pow hX (n + (Q + 1) * L)))
    refine close_same_rise (close_congr (close_add (seriesPrim_close hX n Q L) term) (fun u _ _ => ?_))
      (fun t => by simp only [seriesPrim]; constructive_linarith)
    show u ^ n * expSum (-(u ^ (Q + 1))) L + expTerm (-1 : α) L * ((((n + (Q + 1) * L : Nat) : α) + 1)⁻¹ *
        ((((n + (Q + 1) * L : Nat) : α) + 1) * u ^ (n + (Q + 1) * L))) =
      u ^ n * (expSum (-(u ^ (Q + 1))) L + expTerm (-(u ^ (Q + 1))) L)
    rw [show -(u ^ (Q + 1)) = -1 * u ^ (Q + 1) by constructive_linarith, expTerm_mul, pow_mul_exp, OrderedFieldFacts.pow_add u n ((Q + 1) * L)]
    generalize ((((n + (Q + 1) * L : Nat) : α) + 1)⁻¹) = w at one ⊢
    exact ConstructiveRing.eq_of_sub_eq_mul_sub (expTerm (-1 : α) L * (u ^ n * u ^ ((Q + 1) * L))) one
      (by constructive_ring)

theorem seriesPrim_zero (n Q : Nat) : ∀ L, seriesPrim (α := α) n Q L 0 = 0
  | 0 => rfl
  | L + 1 => by
    simp only [seriesPrim]
    rw [seriesPrim_zero n Q L]; simp only [OrderedFieldFacts.pow_succ, OrderedFieldFacts.mul_zero]; constructive_ring

/-- At u = v^k, k = K + 1, the series antiderivative for p/q is k times the one for kp/kq. -/
theorem seriesPrim_scaled (n Q K : Nat) (v : α) :
    ∀ L, seriesPrim ((K + 1) * n + K) ((K + 1) * Q + K) L v =
      (((K : α) + 1))⁻¹ * seriesPrim n Q L (v ^ (K + 1))
  | 0 => by simp only [seriesPrim]; constructive_linarith
  | L + 1 => by
    simp only [seriesPrim]
    rw [seriesPrim_scaled n Q K v L]
    have eN : (K + 1) * n + K + ((K + 1) * Q + K + 1) * L + 1 = (K + 1) * (n + (Q + 1) * L + 1) := by constructive_ring
    rw [eN, ← pow_mul_exp]
    have eC : (((K + 1) * n + K + ((K + 1) * Q + K + 1) * L : Nat) : α) + 1 =
        ((K : α) + 1) * (((n + (Q + 1) * L : Nat) : α) + 1) := by
      simp only [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul, Semiring.natCast_one]
      constructive_ring
    rw [eC, OrderedFieldFacts.inv_mul_rev]
    constructive_ring

/-! ## Out to any end -/

theorem fracCurve_approx (n Q : Nat) (X : α) (hX : 0 ≤ X) (k : Nat) :
    (fracCurve n Q X hX).approx k = fun u => u ^ n * expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k) := rfl

theorem pow_of_scaled_exponent (Y : α) (Q K : Nat) :
    Y ^ ((K + 1) * Q + K + 1) = (Y ^ (K + 1)) ^ (Q + 1) := by
  rw [pow_mul_exp]; congr 1

/-- **Out to any end Y**: with k = K + 1, the area of v^(kp−1) e^(−v^(kq)) out to Y is (1/k) times the area of
    u^(p−1) e^(−u^q) out to Y^k (p = n + 1, q = Q + 1). -/
theorem area_at_scaled_fraction (n Q K : Nat) (Y : α) (hY : 0 ≤ Y) :
    (fracCurve ((K + 1) * n + K) ((K + 1) * Q + K) Y hY).area hY ≈
      scale ((K : α) + 1)⁻¹ ((fracCurve n Q (Y ^ (K + 1)) (X_pow_nonneg hY (K + 1))).area
        (X_pow_nonneg hY (K + 1))) := by
  have hZ := X_pow_nonneg hY (K + 1)
  have hk : (0 : α) < (K : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := K); constructive_linarith
  refine yield_area_equal_scaled_area_by_scaled_antiderivative_rises _ _ hZ hY _ (inv_nonneg_of_pos hk)
    (fun k => seriesPrim n Q (expStart ((Y ^ (K + 1)) ^ (Q + 1)) + k))
    (fun k => seriesPrim ((K + 1) * n + K) ((K + 1) * Q + K) (expStart (Y ^ ((K + 1) * Q + K + 1)) + k))
    (fun k => by rw [fracCurve_approx]; exact seriesPrim_close hZ n Q _)
    (fun k => by rw [fracCurve_approx]; exact seriesPrim_close hY _ _ _) (fun k => ?_)
  show seriesPrim _ _ _ Y - seriesPrim _ _ _ 0 = _
  rw [seriesPrim_zero, seriesPrim_zero, seriesPrim_scaled, pow_of_scaled_exponent]
  constructive_linarith

/-! ## Out to infinity -/

theorem area_equal_of_ends_equal (n Q : Nat) {X X' : α} (h : X = X') (hX : 0 ≤ X) (hX' : 0 ≤ X') :
    (fracCurve n Q X hX).area hX ≈ (fracCurve n Q X' hX').area hX' := by
  subst h; exact equal_refl _

/-- The whole-number end m with 1 + m = (1 + j)^k, k = K + 1. -/
def scaledEnd (K j : Nat) : Nat := (j + 1) ^ (K + 1) - 1

theorem scaledEnd_cast (K j : Nat) : 1 + ((scaledEnd K j : Nat) : α) = (1 + (j : α)) ^ (K + 1) := by
  have hp : 0 < (j + 1) ^ (K + 1) := Nat.pow_pos (by constructive_linarith)
  have e : scaledEnd K j + 1 = (j + 1) ^ (K + 1) := by unfold scaledEnd; constructive_linarith
  have h := congrArg (fun m : Nat => (m : α)) e
  simp only [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_pow] at h
  have one : ((1 : Nat) : α) = 1 := Semiring.natCast_one
  rw [one] at h
  rw [show 1 + (j : α) = (j : α) + 1 by constructive_ring]
  constructive_linarith

theorem le_scaledEnd (K j : Nat) : j ≤ scaledEnd K j := by
  have := Nat.le_self_pow (n := K + 1) (by constructive_linarith) (j + 1)
  unfold scaledEnd; constructive_linarith

theorem fracArea_at_scaled_fraction (n Q K j : Nat) :
    fracArea ((K + 1) * n + K) ((K + 1) * Q + K) j ≈ scale ((K : α) + 1)⁻¹ (fracArea n Q (scaledEnd K j)) := by
  have hk : (0 : α) < (K : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := K); constructive_linarith
  refine equal_trans (area_at_scaled_fraction n Q K (1 + (j : α)) (natEnd_nonneg j))
    (scale_congr_of_nonneg (inv_nonneg_of_pos hk) ?_)
  exact area_equal_of_ends_equal n Q (scaledEnd_cast K j).symm _ _

/-- **Γ(kp/kq) = Γ(p/q)**: Gamma at a fraction depends only on the fraction, not on how it is written. With
    p = n + 1, q = Q + 1 and k = K + 1, the fraction kp/kq is ((K + 1)n + K + 1)/((K + 1)Q + K + 1). -/
theorem gamma_at_fraction_depends_only_on_fraction (n Q K : Nat) :
    gammaAtFraction (α := α) ((K + 1) * n + K) ((K + 1) * Q + K) ≈ gammaAtFraction n Q := by
  have hk : (0 : α) < (K : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := K); constructive_linarith
  have hw := inv_nonneg_of_pos hk
  have one : ((K : α) + 1) * ((K : α) + 1)⁻¹ = 1 :=
    OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hk)
  have hw1 : ((K : α) + 1)⁻¹ ≤ 1 := by
    have := OrderedFieldFacts.inv_le_inv_of_le (p := 1) (q := (K : α) + 1) (by constructive_linarith) (by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := K); constructive_linarith)
    have e : (1 : α)⁻¹ = 1 := OrderedFieldFacts.inv_one
    constructive_linarith
  have Z := yield_area_to_infinity_equal_by_shrinking_bound (fracOutward ((K + 1) * n + K) ((K + 1) * Q + K))
    (scale ((K : α) + 1)⁻¹ (fracOutward n Q).toInfinity)
    (fun j => ((K : α) + 1)⁻¹ * (fracOutward n Q).tail (scaledEnd K j))
    (fun ε hε => by
      obtain ⟨j, hj⟩ := overOnePlus_small (gammaConst ((K + 1) * n + K) + ((K : α) + 1)⁻¹ * gammaConst n) ε hε
      refine ⟨j, ?_⟩
      show 2 * overOnePlus (gammaConst ((K + 1) * n + K)) j +
          ((K : α) + 1)⁻¹ * (2 * overOnePlus (gammaConst n) (scaledEnd K j)) ≤ ε
      have sh := overOnePlus_shrinks (gammaConst_nonneg (α := α) n) j (scaledEnd K j) (le_scaledEnd K j)
      have ms := yield_product_monotone_in_one_input .weak .second sh hw
      simp only [ProductInput.withFactor, Strictness.bound] at ms
      simp only [overOnePlus] at hj ms ⊢
      constructive_linarith)
    (fun j => by
      have E := fracArea_at_scaled_fraction (α := α) n Q K j
      have near0 := yield_area_to_end_within_tail_bound_of_area_to_infinity (fracOutward (α := α) n Q) (scaledEnd K j)
      constructor
      · refine le_of_equal_le (equal_symm E) (equal_refl _) ?_
        intro m
        show (scale ((K : α) + 1)⁻¹ (fracArea n Q (scaledEnd K j))).lo m ≤
          (scale ((K : α) + 1)⁻¹ (fracOutward n Q).toInfinity).hi m +
            ((K : α) + 1)⁻¹ * (fracOutward n Q).tail (scaledEnd K j)
        rw [scale_lo hw, scale_hi hw]
        have a : (fracArea n Q (scaledEnd K j)).lo m ≤
            (fracOutward n Q).toInfinity.hi m + (fracOutward n Q).tail (scaledEnd K j) := near0.1 m
        have ma := yield_product_monotone_in_one_input .weak .second a hw
        simp only [ProductInput.withFactor, Strictness.bound] at ma
        constructive_linarith
      · refine le_of_equal_le (equal_refl _) (add_congr (equal_symm E) (equal_refl _)) ?_
        intro m
        show (scale ((K : α) + 1)⁻¹ (fracOutward n Q).toInfinity).lo m ≤
          (scale ((K : α) + 1)⁻¹ (fracArea n Q (scaledEnd K j))).hi m +
            ((K : α) + 1)⁻¹ * (fracOutward n Q).tail (scaledEnd K j)
        rw [scale_lo hw, scale_hi hw]
        have a : (fracOutward n Q).toInfinity.lo m ≤
            (fracArea n Q (scaledEnd K j)).hi m + (fracOutward n Q).tail (scaledEnd K j) := near0.2 m
        have ma := yield_product_monotone_in_one_input .weak .second a hw
        simp only [ProductInput.withFactor, Strictness.bound] at ma
        constructive_linarith)
  have hq : (0 : α) ≤ (((K + 1) * Q + K : Nat) : α) + 1 := by
    have := OrderedFieldFacts.natCast_nonneg (α := α) (a := (K + 1) * Q + K); constructive_linarith
  unfold gammaAtFraction
  refine equal_trans (scale_congr_of_nonneg hq Z) (equal_trans (scale_scale _ _ _) ?_)
  have eq : (((K + 1) * Q + K : Nat) : α) + 1 = ((K : α) + 1) * ((Q : α) + 1) := by
    simp only [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul]
    have one' : ((1 : Nat) : α) = 1 := Semiring.natCast_one
    rw [one']; constructive_ring
  have e2 : ((((K + 1) * Q + K : Nat) : α) + 1) * ((K : α) + 1)⁻¹ = (Q : α) + 1 := by
    rw [eq]; exact ConstructiveRing.eq_of_sub_eq_mul_sub ((Q : α) + 1) one (by constructive_ring)
  rw [e2]
  exact equal_refl _

/-- Check: **Γ(2/4) = Γ(1/2)**, the case p = 1, q = 2, k = 2. -/
theorem gamma_two_quarters_equal_gamma_half : gammaAtFraction (α := α) 1 3 ≈ gammaAtFraction 0 1 :=
  gamma_at_fraction_depends_only_on_fraction 0 1 1


end Generic

end Moves.Limits.GammaSameFraction
