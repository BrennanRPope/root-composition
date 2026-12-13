import FusedAlgebra.Foundations.Lean_9_2_5_4_21__GammaAtFractions

/-!
# Γ(s + 1) = s · Γ(s) at every fraction (page 9.2.5.4.22)

Step 4 of the road to Γ at fractions (Brennan, Dec 13, 2026: "Yes let's go!"). With s = p/q, p = n + 1, q = Q + 1,
by parts out to X:

  ∫₀^X u^(p+q−1) e^(−u^q) du = (p/q) ∫₀^X u^(p−1) e^(−u^q) du − (1/q) X^p e^(−X^q),

because −(1/q) u^p e^(−u^q) rises like the difference of the two curves. The end term shrinks like 1/X, so out to
infinity Γ(s + 1) = s · Γ(s). One argument for every fraction, no case split. Core Lean only, no `sorry`.
-/

namespace Moves.Limits.GammaStep

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule
open Moves.Limits.ToInfinity Moves.Limits.GammaFractions CircleOp.E CircleOp.Cube Moves

/-! ## Bracket helpers -/

/-- x ≤ y once, at every step, some point of x sits at or under some point of y. -/
theorem le_of_points {x y : Bracket} (h : ∀ n, ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p ≤ q) : x ≤ y := by
  intro n
  obtain ⟨p, q, hp, hq, hpq⟩ := h n
  have := hp.1; have := hq.2; grind

/-- x ≤ y once x ≤ y + ε for every ε above 0. -/
theorem le_of_le_add_small {x y : Bracket} (h : ∀ ε : Rat, 0 < ε → x ≤ add y (ofRat ε)) : x ≤ y := by
  intro n
  apply Classical.byContradiction
  intro hn
  have h2 := h ((x.lo n - y.hi n) * (1 / 2)) (by grind) n
  simp only [add, ofRat] at h2
  grind

theorem scale_lo {c : Rat} (hc : 0 ≤ c) (x : Bracket) (n : Nat) : (scale c x).lo n = c * x.lo n := by
  unfold scale; simp only [dite_eq_left hc]; rfl

theorem scale_hi {c : Rat} (hc : 0 ≤ c) (x : Bracket) (n : Nat) : (scale c x).hi n = c * x.hi n := by
  unfold scale; simp only [dite_eq_left hc]; rfl

/-- Scaling by −r is the negative of scaling by r. -/
theorem scale_neg_equal_neg_scale (r : Rat) (x : Bracket) : scale (-r) x ≈ neg (scale r x) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨-r * x.lo n, scale_holds (-r) (holds_lo x n), by
      rw [show -r * x.lo n = -(r * x.lo n) by grind]; exact neg_holds (scale_holds r (holds_lo x n))⟩

/-- Scaling twice is scaling by the product. -/
theorem scale_scale (a b : Rat) (x : Bracket) : scale a (scale b x) ≈ scale (a * b) x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨a * (b * x.lo n), scale_holds a (scale_holds b (holds_lo x n)), by
      rw [show a * (b * x.lo n) = a * b * x.lo n by grind]; exact scale_holds (a * b) (holds_lo x n)⟩

/-! ## Out to infinity -/

/-- The area out to infinity is within tail j of the area out to the j-th end. -/
theorem area_near_toInfinity (A : OutwardAreas) (j : Nat) :
    A.area j ≤ add A.toInfinity (ofRat (A.tail j)) ∧ A.toInfinity ≤ add (A.area j) (ofRat (A.tail j)) := by
  constructor
  · intro n
    show (A.area j).lo n ≤ runMin A.cutHi n + A.tail j
    have := le_runMin A.cutHi (p := (A.area j).lo n - A.tail j) n (fun i _ => by
      simp only [OutwardAreas.cutHi]; exact A.pair_cuts_never_cross j n _ _)
    grind
  · intro n
    show runMax A.cutLo n ≤ (A.area j).hi n + A.tail j
    exact runMax_le A.cutLo n (fun i _ => by
      simp only [OutwardAreas.cutLo]; exact A.pair_cuts_never_cross _ _ j n)

/-- **yield area to infinity equal by shrinking bound** (candidate): if a number Y is within b j of the area out to
    the j-th end, and the tail and b j together get as small as you like, then the area out to infinity is Y.
    Interface: takes outward areas A, a number Y and bounds b : ℕ → ℚ with, for every ε > 0, some j where
    tail j + b j ≤ ε, and area j within b j of Y for every j; returns A.toInfinity ≈ Y.
    Plain words: The areas out to farther and farther ends close in on Y, so the whole area is Y. Unlike `yield
    area to infinity equal by tail bound`, the gap to Y need not be the tail itself: any gap that shrinks will do.
    Formal: for A : OutwardAreas, Y : Bracket, b : ℕ → ℚ, (∀ ε > 0, ∃ j, A.tail j + b j ≤ ε) →
    (∀ j, A.area j ≤ Y + b j ∧ Y ≤ A.area j + b j) → A.toInfinity ≈ Y. Familiar name: the improper integral is the
    limit of the integrals out to X; Mathlib states such limits with `Filter.Tendsto` and
    `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`. -/
theorem yield_area_to_infinity_equal_by_shrinking_bound (A : OutwardAreas) (Y : Bracket) (b : Nat → Rat)
    (hsmall : ∀ ε : Rat, 0 < ε → ∃ j, A.tail j + b j ≤ ε)
    (hY : ∀ j, A.area j ≤ add Y (ofRat (b j)) ∧ Y ≤ add (A.area j) (ofRat (b j))) :
    A.toInfinity ≈ Y := by
  constructor
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    refine le_trans (area_near_toInfinity A j).2 (le_trans (add_le_add (hY j).1 (le_refl _)) ?_)
    intro n
    show Y.lo n + b j + A.tail j ≤ Y.hi n + ε
    have := Y.lo_le_hi n; grind
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    refine le_trans (hY j).2 (le_trans (add_le_add (area_near_toInfinity A j).1 (le_refl _)) ?_)
    intro n
    show A.toInfinity.lo n + A.tail j + b j ≤ A.toInfinity.hi n + ε
    have := A.toInfinity.lo_le_hi n; grind

/-! ## By parts out to X -/

theorem pow_split (u : Rat) (m : Nat) : ∀ Q : Nat, u ^ (m + Q) = u ^ m * u ^ Q
  | 0 => by rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | Q + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, pow_split u m Q, Rat.mul_assoc]

theorem boundedBy_scale {p : Rat → Rat} {a b B c : Rat} (hc : 0 ≤ c) (h : BoundedBy p a b B) :
    BoundedBy (fun t => c * p t) a b (c * B) := fun t ha hb => by
  have h1 := h t ha hb
  have m1 := yield_product_monotone_in_one_input .weak .second h1.2 hc
  have m2 := yield_product_monotone_in_one_input .weak .second h1.1 hc
  simp only [ProductInput.withFactor] at m1 m2
  constructor <;> grind

/-- 1/q, q = Q + 1. -/
def overQ (Q : Nat) : Rat := ((Q : Rat) + 1)⁻¹

theorem overQ_nonneg (Q : Nat) : 0 ≤ overQ Q :=
  inv_nonneg_of_pos (by have := Rat.natCast_nonneg (a := Q); grind)

theorem overQ_le_one (Q : Nat) : overQ Q ≤ 1 := by
  have h := inv_le_inv_of_le (p := 1) (q := (Q : Rat) + 1) (by grind)
    (by have := Rat.natCast_nonneg (a := Q); grind)
  simp only [overQ]
  have e : (1 : Rat)⁻¹ = 1 := by decide +kernel
  grind

theorem overQ_times_q (Q : Nat) : overQ Q * ((Q : Rat) + 1) = 1 := by
  have h := yield_equal_one_from_product_with_inverse .second ((Q : Rat) + 1)
    (by have := Rat.natCast_nonneg (a := Q); grind)
  simp only [ProductInput.inverseProductIsOne] at h
  simp only [overQ]; grind

/-- s = p/q = (n + 1)/(Q + 1). -/
def frac (n Q : Nat) : Rat := ((n : Rat) + 1) * overQ Q

theorem frac_nonneg (n Q : Nat) : 0 ≤ frac n Q :=
  yield_product_keeps_sign_above_zero .weak (by have := Rat.natCast_nonneg (a := n); grind) (overQ_nonneg Q)

/-- The curve u^(p+q−1) e^(−u^q) less s times u^(p−1) e^(−u^q), on [0, X]. -/
def stepCurve (n Q : Nat) (X : Rat) (hX : 0 ≤ X) : NumberCurve 0 X :=
  (fracCurve (n + Q + 1) Q X hX).add (((fracCurve n Q X hX).shift).scale (-frac n Q))

/-- −(1/q) u^p · (partial sum of e^(−t) at t = u^q) rises like curve k of `stepCurve`. -/
theorem stepCurve_close (n Q : Nat) (X : Rat) (hX : 0 ≤ X) (k : Nat) :
    CloseAntiderivative (fun u => overQ Q * u ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k (u ^ (Q + 1)))
      ((stepCurve n Q X hX).approx k) 0 X := by
  have hXq := X_pow_nonneg hX (Q + 1)
  have hc := overQ_nonneg Q
  have hn : (0 : Rat) ≤ (n : Rat) + 1 := by have := Rat.natCast_nonneg (a := n); grind
  have hE : CloseAntiderivative (expNegAntiderivative (X ^ (Q + 1)) k)
      ((expNegCurve (X ^ (Q + 1)) hXq).approx k) 0 (X ^ (Q + 1)) := expNegAntiderivative_close _ hXq k
  have hG := yield_close_antiderivative_along_rising_curve hE (close_pow hX Q) (pow_rises X (Q + 1))
    (pow_mapsInto (Q + 1)) (slope_pow (Q + 1)) (expSum_neg_boundedBy hXq _) (powSlope_nonneg hX (Q + 1))
    (negSumBound_nonneg hXq)
  have hF := close_scale (overQ Q) hc (close_pow hX n)
  have hBF : BoundedBy (fun u => overQ Q * u ^ (n + 1)) 0 X (overQ Q * X ^ (n + 1)) :=
    boundedBy_scale hc (pow_boundedBy (n + 1))
  have hBf : BoundedBy (fun u => overQ Q * (((n : Rat) + 1) * u ^ n)) 0 X (overQ Q * (((n : Rat) + 1) * X ^ n)) :=
    boundedBy_scale hc (powRate_boundedBy n hX)
  have hBG : BoundedBy (fun u => expNegAntiderivative (X ^ (Q + 1)) k (u ^ (Q + 1))) 0 X
      (negSumBound (X ^ (Q + 1))) := fun u hu huX => by
    have h := expSum_neg_boundedBy hXq (expStart (X ^ (Q + 1)) + k + 1) (u ^ (Q + 1))
      (pow_between hu huX (Q + 1)).1 (pow_between hu huX (Q + 1)).2
    simp only [expNegAntiderivative]
    constructor <;> grind
  have hSE : SlopeBound (expNegAntiderivative (X ^ (Q + 1)) k) 0 (X ^ (Q + 1)) (expSumCeiling (X ^ (Q + 1))) :=
    fun x y hx hxy hy => by
      have h := expSum_neg_slope hXq (expStart (X ^ (Q + 1)) + k + 1) x y hx hxy hy
      simp only [expNegAntiderivative]
      constructor <;> grind
  have hL := slopeBound_comp hSE (slope_pow (Q + 1)) (pow_rises X (Q + 1)) (pow_mapsInto (Q + 1))
    (expSumCeiling_nonneg hXq)
  have prod := yield_close_antiderivative_of_product hF hG hBF hBf hBG hL
    (yield_product_keeps_sign_above_zero .weak hc (X_pow_nonneg hX (n + 1)))
    (yield_product_keeps_sign_above_zero .weak hc
      (yield_product_keeps_sign_above_zero .weak hn (X_pow_nonneg hX n)))
    (negSumBound_nonneg hXq)
    (yield_product_keeps_sign_above_zero .weak (expSumCeiling_nonneg hXq) (powSlope_nonneg hX (Q + 1)))
  refine close_congr prod (fun u _ _ => ?_)
  show overQ Q * (((n : Rat) + 1) * u ^ n) * (-expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k + 1)) +
      overQ Q * u ^ (n + 1) * (expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k) * (((Q : Rat) + 1) * u ^ Q)) =
    u ^ (n + Q + 1) * expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k) +
      -frac n Q * (u ^ n * expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k + 1))
  rw [show n + Q + 1 = (n + 1) + Q by omega, pow_split u (n + 1) Q]
  have e := overQ_times_q Q
  simp only [frac]
  generalize expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k + 1) = B
  generalize expSum (-(u ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k) = A
  generalize overQ Q = c at e ⊢
  grind

/-- **By parts out to X**: ∫₀^X u^(p+q−1) e^(−u^q) du − s ∫₀^X u^(p−1) e^(−u^q) du = −(1/q) X^p e^(−X^q), with
    p = n + 1, q = Q + 1, s = p/q. -/
theorem area_by_parts_at_fraction (n Q : Nat) (X : Rat) (hX : 0 ≤ X) :
    add ((fracCurve (n + Q + 1) Q X hX).area hX) (neg (scale (frac n Q) ((fracCurve n Q X hX).area hX))) ≈
      scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1))))) := by
  have hD : (stepCurve n Q X hX).area hX ≈ scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1))))) := by
    refine yield_area_of_number_curve_equal_by_antiderivatives (stepCurve n Q X hX) hX
      (fun k u => overQ Q * u ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k (u ^ (Q + 1)))
      (fun k => stepCurve_close n Q X hX k) _ ?_
    intro m
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-(X ^ (Q + 1))) m
    refine ⟨N0, fun k hk => ?_⟩
    have h := scale_holds (overQ Q * X ^ (n + 1))
      (neg_holds (hN0 (expStart (X ^ (Q + 1)) + k + 1) (by omega)))
    have z : (0 : Rat) ^ (n + 1) = 0 := by rw [Rat.pow_succ, Rat.mul_zero]
    have eq : overQ Q * X ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k (X ^ (Q + 1)) -
        overQ Q * (0 : Rat) ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k ((0 : Rat) ^ (Q + 1)) =
        overQ Q * X ^ (n + 1) * -expSum (-(X ^ (Q + 1))) (expStart (X ^ (Q + 1)) + k + 1) := by
      rw [z]; simp only [expNegAntiderivative]; grind
    show (scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1)))))).Holds m
      (overQ Q * X ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k (X ^ (Q + 1)) -
        overQ Q * (0 : Rat) ^ (n + 1) * expNegAntiderivative (X ^ (Q + 1)) k ((0 : Rat) ^ (Q + 1)))
    rw [eq]; exact h
  have hS := yield_equal_area_of_sum_of_number_curves_and_sum_of_areas (fracCurve (n + Q + 1) Q X hX)
    (((fracCurve n Q X hX).shift).scale (-frac n Q)) hX
  have hR : (((fracCurve n Q X hX).shift).scale (-frac n Q)).area hX ≈
      neg (scale (frac n Q) ((fracCurve n Q X hX).area hX)) :=
    equal_trans (yield_equal_area_of_scaled_number_curve_and_scaled_area _ _ hX)
      (equal_trans (scale_neg_equal_neg_scale _ _)
        (neg_congr (scale_congr_of_nonneg (frac_nonneg n Q) (area_shift _ hX))))
  exact equal_trans (equal_symm (equal_trans hS (add_congr (equal_refl _) hR))) hD

/-! ## The end term shrinks -/

/-- The end term (1/q) X^p e^(−X^q) of the by-parts step, signed. -/
def endTerm (n Q : Nat) (X : Rat) : Bracket := scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1)))))

theorem endTerm_le_zero (n Q : Nat) {X : Rat} (hX : 0 ≤ X) : endTerm n Q X ≤ ofRat 0 := by
  have he := yield_product_keeps_sign_above_zero .weak (overQ_nonneg Q) (X_pow_nonneg hX (n + 1))
  intro m
  have z := (exp_neg_between_zero_and_two_over _ (X_pow_nonneg hX (Q + 1))).1 m
  have p := yield_product_keeps_sign_above_zero .weak he z
  show (scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1)))))).lo m ≤ 0
  rw [scale_lo he]
  show overQ Q * X ^ (n + 1) * -(exp (-(X ^ (Q + 1)))).hi m ≤ 0
  have z' : (0 : Rat) ≤ (exp (-(X ^ (Q + 1)))).hi m := z
  grind

/-- Past X = 1 + j the end term is at least −2 (n + 2)!/(1 + j). -/
theorem endTerm_ge (n Q j : Nat) :
    ofRat (-overOnePlus (2 * (fact (n + 1 + 1) : Rat)) j) ≤ endTerm n Q (1 + (j : Rat)) := by
  have hX := natEnd_nonneg j
  have hX1 : (1 : Rat) ≤ 1 + (j : Rat) := by have := Rat.natCast_nonneg (a := j); grind
  have hc := overQ_nonneg Q
  have he := yield_product_keeps_sign_above_zero .weak hc (X_pow_nonneg hX (n + 1))
  have hXq := X_pow_nonneg hX (Q + 1)
  intro m
  obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-((1 + (j : Rat)) ^ (Q + 1))) m
  obtain ⟨K, hK⟩ := expSum_neg_times_power_eventually ((1 + (j : Rat)) ^ (Q + 1)) hXq (n + 1)
  have hold := hN0 (max N0 K) (Nat.le_max_left _ _)
  have sb := hK (max N0 K) (Nat.le_max_right _ _)
  generalize expSum (-((1 + (j : Rat)) ^ (Q + 1))) (max N0 K) = S at hold sb
  generalize hXdef : 1 + (j : Rat) = X at *
  show -overOnePlus (2 * (fact (n + 1 + 1) : Rat)) j ≤ (scale (overQ Q * X ^ (n + 1)) (neg (exp (-(X ^ (Q + 1)))))).hi m
  rw [scale_hi he]
  show -overOnePlus (2 * (fact (n + 1 + 1) : Rat)) j ≤ overQ Q * X ^ (n + 1) * -(exp (-(X ^ (Q + 1)))).lo m
  -- e · E.lo ≤ e · S ≤ X^(n+1) S ≤ 2 (n+2)!/X
  have m1 := yield_product_monotone_in_one_input .weak .second hold.1 he
  simp only [ProductInput.withFactor] at m1
  have hP := yield_product_keeps_sign_above_zero .weak (X_pow_nonneg hX (n + 1)) sb.1
  have m2 := yield_product_monotone_in_one_input .weak .first (overQ_le_one Q) hP
  simp only [ProductInput.withFactor] at m2
  have pw := (pow_between hX (le_pow_succ hX1 Q) (n + 1 + 1)).2
  have m3 := yield_product_monotone_in_one_input .weak .first pw sb.1
  simp only [ProductInput.withFactor] at m3
  have ps : X ^ (n + 1 + 1) = X ^ (n + 1) * X := Rat.pow_succ X (n + 1)
  have hinv := inv_nonneg_of_pos (show (0 : Rat) < X by grind)
  have hXS : X ^ (n + 1) * S * X = X ^ (n + 1 + 1) * S := by rw [ps]; grind
  have m4 := yield_product_monotone_in_one_input .weak .first
    (show X ^ (n + 1) * S * X ≤ 2 * (fact (n + 1 + 1) : Rat) by rw [hXS]; grind) hinv
  simp only [ProductInput.withFactor] at m4
  have one : X * X⁻¹ = 1 := by
    have h := yield_equal_one_from_product_with_inverse .second X (by grind)
    simp only [ProductInput.inverseProductIsOne] at h; exact h
  have e3 : X ^ (n + 1) * S * X * X⁻¹ = X ^ (n + 1) * S := by
    rw [Rat.mul_assoc (X ^ (n + 1) * S), one, Rat.mul_one]
  simp only [overOnePlus]
  rw [hXdef]
  grind

/-! ## Γ(s + 1) = s · Γ(s) -/

/-- How far the area out to 1 + j of u^(p+q−1) e^(−u^q) can sit from s times the area out to infinity of
    u^(p−1) e^(−u^q). -/
def stepBound (n Q j : Nat) : Rat :=
  frac n Q * (2 * overOnePlus (gammaConst n) j) + overOnePlus (2 * (fact (n + 1 + 1) : Rat)) j

theorem fracArea_step_within (n Q j : Nat) :
    fracArea (n + Q + 1) Q j ≤ add (scale (frac n Q) (fracOutward n Q).toInfinity) (ofRat (stepBound n Q j)) ∧
      scale (frac n Q) (fracOutward n Q).toInfinity ≤ add (fracArea (n + Q + 1) Q j) (ofRat (stepBound n Q j)) := by
  have hX := natEnd_nonneg j
  have hr := frac_nonneg n Q
  have I : add (fracArea (n + Q + 1) Q j) (neg (scale (frac n Q) (fracArea n Q j))) ≈ endTerm n Q (1 + (j : Rat)) :=
    area_by_parts_at_fraction n Q (1 + (j : Rat)) hX
  have hW := right_equal_sub_of_add_equal (equal_trans (add_comm _ _) I) (equal_refl _)
  have near0 := area_near_toInfinity (fracOutward n Q) j
  have Y1 := endTerm_le_zero n Q hX
  have Y2 := endTerm_ge n Q j
  constructor
  · refine le_of_equal_le (equal_symm hW) (equal_refl _) ?_
    intro m
    show (endTerm n Q (1 + (j : Rat))).lo m + -(-(scale (frac n Q) (fracArea n Q j)).lo m) ≤
      (scale (frac n Q) (fracOutward n Q).toInfinity).hi m + stepBound n Q j
    rw [scale_lo hr, scale_hi hr]
    have y1 : (endTerm n Q (1 + (j : Rat))).lo m ≤ 0 := Y1 m
    have a : (fracArea n Q j).lo m ≤ (fracOutward n Q).toInfinity.hi m + 2 * overOnePlus (gammaConst n) j :=
      near0.1 m
    have ma := yield_product_monotone_in_one_input .weak .second a hr
    simp only [ProductInput.withFactor] at ma
    have := overOnePlus_nonneg (show (0 : Rat) ≤ 2 * (fact (n + 1 + 1) : Rat) by
      have := fact_pos (n + 1 + 1); grind) j
    simp only [stepBound]
    grind
  · refine le_of_equal_le (equal_refl _) (add_congr (equal_symm hW) (equal_refl _)) ?_
    intro m
    show (scale (frac n Q) (fracOutward n Q).toInfinity).lo m ≤
      (endTerm n Q (1 + (j : Rat))).hi m + -(-(scale (frac n Q) (fracArea n Q j)).hi m) + stepBound n Q j
    rw [scale_lo hr, scale_hi hr]
    have y2 : -overOnePlus (2 * (fact (n + 1 + 1) : Rat)) j ≤ (endTerm n Q (1 + (j : Rat))).hi m := Y2 m
    have a : (fracOutward n Q).toInfinity.lo m ≤ (fracArea n Q j).hi m + 2 * overOnePlus (gammaConst n) j :=
      near0.2 m
    have ma := yield_product_monotone_in_one_input .weak .second a hr
    simp only [ProductInput.withFactor] at ma
    simp only [stepBound]
    grind

/-- The tail and the step bound together get as small as you like. -/
theorem stepBound_small (n Q : Nat) :
    ∀ ε : Rat, 0 < ε → ∃ j, (fracOutward (n + Q + 1) Q).tail j + stepBound n Q j ≤ ε := fun ε hε => by
  obtain ⟨j, hj⟩ := overOnePlus_small (gammaConst (n + Q + 1) + frac n Q * gammaConst n +
    (fact (n + 1 + 1) : Rat)) ε hε
  refine ⟨j, ?_⟩
  show 2 * overOnePlus (gammaConst (n + Q + 1)) j + stepBound n Q j ≤ ε
  simp only [stepBound, overOnePlus] at hj ⊢
  grind

/-- **Γ(s + 1) = s · Γ(s) at every fraction** s = (n + 1)/(Q + 1): the area out to infinity of u^(p+q−1) e^(−u^q)
    is s times that of u^(p−1) e^(−u^q), by parts, with the end term shrinking like 1/X. -/
theorem gamma_at_fraction_plus_one_equal_fraction_times_gamma (n Q : Nat) :
    gammaAtFraction (n + Q + 1) Q ≈ scale (frac n Q) (gammaAtFraction n Q) := by
  have Z := yield_area_to_infinity_equal_by_shrinking_bound (fracOutward (n + Q + 1) Q)
    (scale (frac n Q) (fracOutward n Q).toInfinity) (stepBound n Q)
    (stepBound_small n Q)
    (fun j => fracArea_step_within n Q j)
  have hq : (0 : Rat) ≤ (Q : Rat) + 1 := by have := Rat.natCast_nonneg (a := Q); grind
  unfold gammaAtFraction
  refine equal_trans (scale_congr_of_nonneg hq Z) (equal_trans (scale_scale _ _ _) ?_)
  rw [Rat.mul_comm]
  exact equal_symm (scale_scale _ _ _)

/-- Check: Γ(3/2) = (1/2) · Γ(1/2), the case p = 1, q = 2. -/
theorem gamma_three_halves_equal_half_gamma_half :
    gammaAtFraction 2 1 ≈ scale (frac 0 1) (gammaAtFraction 0 1) :=
  gamma_at_fraction_plus_one_equal_fraction_times_gamma 0 1

end Moves.Limits.GammaStep
