import FusedAlgebra.Foundations.Lean_9_2_5_4_20__ChainRule

/-!
# Γ at fractions, out to infinity (page 9.2.5.4.21)

Step 3 of the road to Γ at fractions (Brennan, Dec 13, 2026: "Yes let's go!"). With t = u^q,
Γ(p/q) = q · ∫₀^∞ u^(p−1) e^(−u^q) du. Here p = n + 1 and q = Q + 1, so only whole powers appear and there is no
blow-up at 0. The areas out to 1, 2, 3, … settle because past u = 1 the curve u^n e^(−u^q) sits between 0 and
u^n e^(−u), whose far pieces shrink like 1/X (page 9.2.5.4.18). Check: at q = 1 the number is n!, the whole-number Γ.
Core Lean only, no `sorry`.
-/

namespace Moves.Limits.GammaFractions

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule
open Moves.Limits.ToInfinity CircleOp.E CircleOp.Cube Moves

/-! ## Bracket helpers -/

/-- A number curve's value at t is Y once every later curve's height there sits inside Y's brackets. -/
theorem value_equal_of_holds {a b : Rat} (c : NumberCurve a b) (t : Rat) (ht : a ≤ t ∧ t ≤ b) (Y : Bracket Rat)
    (h : ∀ n, ∃ N0, ∀ m, N0 ≤ m → Y.Holds n (c.approx m t)) : c.value t ht ≈ Y := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨N0, hN0⟩ := h n
  refine ⟨c.approx (n + N0) t, c.approx (n + N0) t, c.value_holds t ht (m := n + N0) (by constructive_linarith),
    hN0 _ (by constructive_linarith), ?_, ?_⟩ <;> grind

theorem scale_le_scale_of_nonneg {c : Rat} (hc : 0 ≤ c) {x y : Bracket Rat} (h : x ≤ y) : scale c x ≤ scale c y := by
  intro n
  have m := yield_product_monotone_in_one_input .weak .second (h n) hc
  simp only [ProductInput.withFactor] at m
  unfold scale
  simp only [dite_eq_left hc]
  exact m

theorem scale_congr_of_nonneg {c : Rat} (hc : 0 ≤ c) {x y : Bracket Rat} (h : x ≈ y) : scale c x ≈ scale c y :=
  ⟨scale_le_scale_of_nonneg hc h.1, scale_le_scale_of_nonneg hc h.2⟩

theorem zero_le_scale_zero {c : Rat} (hc : 0 ≤ c) : ofRat (0 : Rat) ≤ scale c (ofRat (0 : Rat)) := by
  intro n
  unfold scale
  simp only [dite_eq_left hc]
  show (0 : Rat) ≤ c * 0
  grind

theorem scale_one_equal (x : Bracket Rat) : scale 1 x ≈ x := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  refine ⟨1 * x.lo n, x.lo n, scale_holds 1 (holds_lo x n), holds_lo x n, ?_, ?_⟩ <;> grind

theorem ofRat_le_ofRat {p q : Rat} (h : p ≤ q) : ofRat p ≤ ofRat q := fun _ => h

theorem le_add_of_zero_le {x y : Bracket Rat} (hy : ofRat (0 : Rat) ≤ y) : x ≤ add x y := by
  intro n
  have := x.lo_le_hi n
  have := hy n
  show x.lo n ≤ x.hi n + y.hi n
  have h0 : (0 : Rat) ≤ y.hi n := this
  grind

theorem add_ofRat_le {x : Bracket Rat} {p c : Rat} (h : x ≤ ofRat p) : add x (ofRat c) ≤ ofRat (p + c) := by
  intro n
  have := h n
  show x.lo n + c ≤ p + c
  have h1 : x.lo n ≤ p := this
  grind

theorem ofRat_le_add {y : Bracket Rat} {p c : Rat} (h : ofRat p ≤ y) : ofRat (p + c) ≤ add y (ofRat c) := by
  intro n
  have := h n
  show p + c ≤ y.hi n + c
  have h1 : p ≤ y.hi n := this
  grind

theorem sub_le_ofRat {x y : Bracket Rat} {p q : Rat} (hx : x ≤ ofRat p) (hy : ofRat q ≤ y) : sub x y ≤ ofRat (p - q) := by
  intro n
  have h1 : x.lo n ≤ p := hx n
  have h2 : q ≤ y.hi n := hy n
  show x.lo n + -y.hi n ≤ p - q
  grind

/-- **e^(−y) ≤ e^(−x) for 0 ≤ x ≤ y**: e^(−x) = e^(−y) · e^(y−x), and e^(y−x) ≥ 1 + (y − x) ≥ 1. -/
theorem exp_neg_antitone {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : exp (-y) ≤ exp (-x) := by
  have e := BracketConstructiveReals.BracketConstructiveReal.exact (exp_add_equal_mul (-y) (y - x))
  rw [show -y + (y - x) = -x by grind] at e
  refine le_trans ?_ e.2
  apply le_of_points_with_slack
  intro n ε hε
  have hp : (0 : Rat) ≤ (exp (-y)).hi n := (exp_neg_between_zero_and_two_over y (by grind)).1 n
  have hr : 1 + (y - x) ≤ (exp (y - x)).hi n := one_add_le_exp (y - x) (by grind) n
  have hr1 : (0 : Rat) ≤ (exp (y - x)).hi n - 1 := by grind
  have pr := yield_product_keeps_sign_above_zero .weak hp hr1
  refine ⟨(exp (-y)).hi n, (exp (-y)).hi n * (exp (y - x)).hi n, ⟨(exp (-y)).lo_le_hi n, Rat.le_refl⟩,
    mul_holds ⟨(exp (-y)).lo_le_hi n, Rat.le_refl⟩ ⟨(exp (y - x)).lo_le_hi n, Rat.le_refl⟩, ?_⟩
  grind

/-! ## Powers past 1 -/

theorem one_le_pow {u : Rat} (hu : 1 ≤ u) : ∀ n : Nat, 1 ≤ u ^ n
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
    have ih := one_le_pow hu n
    have m := yield_product_monotone_in_one_input .weak .first ih (show (0 : Rat) ≤ u by grind)
    simp only [ProductInput.withFactor] at m
    rw [Rat.pow_succ]; grind

theorem le_pow_succ {u : Rat} (hu : 1 ≤ u) (Q : Nat) : u ≤ u ^ (Q + 1) := by
  have m := yield_product_monotone_in_one_input .weak .first (one_le_pow hu Q) (show (0 : Rat) ≤ u by grind)
  simp only [ProductInput.withFactor] at m
  rw [Rat.pow_succ]; grind

/-! ## The curves and their heights -/

/-- A number curve times a fraction curve has the product of the heights. -/
theorem timesFraction_value_equal {a b : Rat} (c : NumberCurve a b) (p : Rat → Rat) {Lp Bp Bc : Rat}
    {hLp : 0 ≤ Lp} {hBp : 0 ≤ Bp} {hBc : 0 ≤ Bc} {hp : SlopeBound p a b Lp} {hpB : BoundedBy p a b Bp}
    {hcB : ∀ k, BoundedBy (c.approx k) a b Bc} (t : Rat) (ht : a ≤ t ∧ t ≤ b) :
    (timesFraction c p Lp Bp Bc hLp hBp hBc hp hpB hcB).value t ht ≈ scale (p t) (c.value t ht) :=
  value_equal_of_holds _ t ht _ (fun n => ⟨n, fun _ hm => scale_holds (p t) (c.value_holds t ht hm)⟩)

/-- **u^n e^(−u^q) on [0, X]**, q = Q + 1, as a number curve. -/
def fracCurve (n Q : Nat) (X : Rat) (hX : 0 ≤ X) : NumberCurve 0 X :=
  timesFraction (expNegPowCurve Q X hX) (fun u => u ^ n) (powSlope X n) (X ^ n) (negSumBound (X ^ (Q + 1)))
    (powSlope_nonneg hX n) (X_pow_nonneg hX n) (negSumBound_nonneg (X_pow_nonneg hX (Q + 1))) (slope_pow n)
    (pow_boundedBy n)
    (fun _ u hu huX => expSum_neg_boundedBy (X_pow_nonneg hX (Q + 1)) _ (u ^ (Q + 1))
      (pow_between hu huX (Q + 1)).1 (pow_between hu huX (Q + 1)).2)

theorem fracCurve_value (n Q : Nat) (X : Rat) (hX : 0 ≤ X) (u : Rat) (hu : 0 ≤ u ∧ u ≤ X) :
    (fracCurve n Q X hX).value u hu ≈ scale (u ^ n) (exp (-(u ^ (Q + 1)))) :=
  equal_trans (timesFraction_value_equal _ _ u hu)
    (scale_congr_of_nonneg (pow_between hu.1 hu.2 n).1 (expNegPowCurve_value_equal_exp Q X hX u hu))

theorem gammaCurve_value (n : Nat) (X : Rat) (hX : 0 ≤ X) (u : Rat) (hu : 0 ≤ u ∧ u ≤ X) :
    (gammaCurve n X hX).value u hu ≈ scale (u ^ n) (exp (-u)) :=
  equal_trans (timesFraction_value_equal _ _ u hu)
    (scale_congr_of_nonneg (pow_between hu.1 hu.2 n).1 (expNegCurve_value_equal_exp X hX u hu))

/-- The flat curve at 0. -/
def zeroCurve (a b : Rat) : NumberCurve a b where
  approx _ _ := 0
  slope := 0
  slope_nonneg := Rat.le_refl
  approx_slope _ := fun _ _ _ _ _ => by constructor <;> grind
  gap _ := 0
  gap_half _ := by grind
  close _ _ _ _ _ _ := by constructor <;> grind

theorem zeroCurve_area (a b : Rat) (hab : a ≤ b) : (zeroCurve a b).area hab ≈ ofRat (0 : Rat) :=
  yield_area_equal_by_antiderivative (zeroCurve a b) hab (fun _ _ => 0)
    (fun _ => ⟨0, Rat.le_refl, fun _ _ _ _ _ => by
      show (0 : Rat) - 0 - 0 * _ ≤ 0 * _ * _ ∧ -(0 * _ * _) ≤ (0 : Rat) - 0 - 0 * _
      constructor <;> grind⟩)
    _ (fun n => ⟨0, fun _ _ => by show (0 : Rat) ≤ 0 - 0 ∧ (0 : Rat) - 0 ≤ 0; constructor <;> grind⟩)

theorem zeroCurve_value (a b t : Rat) (ht : a ≤ t ∧ t ≤ b) : (zeroCurve a b).value t ht ≈ ofRat (0 : Rat) :=
  value_equal_of_holds _ t ht _ (fun n => ⟨0, fun _ _ => ofRat_holds 0 n⟩)

/-! ## The areas out to 1, 2, 3, … settle -/

theorem natEnd_nonneg (j : Nat) : (0 : Rat) ≤ 1 + (j : Rat) := by have := Rat.natCast_nonneg (a := j); grind

theorem natEnd_le {j m : Nat} (h : j ≤ m) : 1 + (j : Rat) ≤ 1 + (m : Rat) := by
  have := Rat.natCast_le_natCast.mpr h; grind

/-- The area out to 1 + j. -/
def fracArea (n Q j : Nat) : Bracket Rat := (fracCurve n Q (1 + (j : Rat)) (natEnd_nonneg j)).area (natEnd_nonneg j)

/-- The piece of u^n e^(−u) between 1 + j and 1 + m is at most 2 D/(1 + j), D = `gammaConst n`. -/
theorem gammaPiece_le (n : Nat) {j m : Nat} (h : j ≤ m) :
    ((gammaCurve n (1 + (m : Rat)) (natEnd_nonneg m)).restrict (1 + (j : Rat)) (1 + (m : Rat))
      (natEnd_nonneg j) Rat.le_refl).area (natEnd_le h) ≤ ofRat (2 * overOnePlus (gammaConst n) j) := by
  have hj := natEnd_nonneg j
  have hm := natEnd_nonneg m
  have hjm := natEnd_le h
  have sp := yield_equal_area_and_sum_of_areas_split_at_point
    (gammaCurve n (1 + (m : Rat)) hm) hj hjm
  have hL : ((gammaCurve n (1 + (m : Rat)) hm).restrict 0 (1 + (j : Rat)) Rat.le_refl hjm).area hj ≈
      (gammaCurve n (1 + (j : Rat)) hj).area hj :=
    area_equal_of_values_equal _ _ hj (fun t ht => equal_trans (gammaCurve_value n _ hm t ⟨ht.1, by grind⟩)
      (equal_symm (gammaCurve_value n _ hj t ht)))
  have piece := right_equal_sub_of_add_equal (equal_symm sp) hL
  have Sm := area_under_power_times_exp_neg n (1 + (m : Rat)) hm
  have Sj := area_under_power_times_exp_neg n (1 + (j : Rat)) hj
  have Em := (gammaEnd_small n (1 + (m : Rat)) (by grind)).1
  have Ej := (gammaEnd_small n (1 + (j : Rat)) (by grind)).2
  have up : (gammaCurve n (1 + (m : Rat)) hm).area hm ≤
      ofRat (gammaConst n * (1 + (m : Rat))⁻¹ + (fact n : Rat)) := le_trans Sm.1 (add_ofRat_le Em)
  have lo : ofRat (-(gammaConst n * (1 + (j : Rat))⁻¹) + (fact n : Rat)) ≤ (gammaCurve n (1 + (j : Rat)) hj).area hj :=
    le_trans (ofRat_le_add Ej) Sj.2
  have sh := overOnePlus_shrinks (gammaConst_nonneg n) j m h
  simp only [overOnePlus] at sh
  refine le_trans piece.1 (le_trans (sub_le_ofRat up lo) (ofRat_le_ofRat ?_))
  simp only [overOnePlus]
  grind

/-- The piece of u^n e^(−u^q) between 1 + j and 1 + m lies between 0 and 2 D/(1 + j). -/
theorem fracPiece_between (n Q : Nat) {j m : Nat} (h : j ≤ m) :
    ofRat (0 : Rat) ≤ ((fracCurve n Q (1 + (m : Rat)) (natEnd_nonneg m)).restrict (1 + (j : Rat)) (1 + (m : Rat))
      (natEnd_nonneg j) Rat.le_refl).area (natEnd_le h) ∧
    ((fracCurve n Q (1 + (m : Rat)) (natEnd_nonneg m)).restrict (1 + (j : Rat)) (1 + (m : Rat))
      (natEnd_nonneg j) Rat.le_refl).area (natEnd_le h) ≤ ofRat (2 * overOnePlus (gammaConst n) j) := by
  have hj := natEnd_nonneg j
  have hm := natEnd_nonneg m
  constructor
  · refine le_trans (zeroCurve_area _ _ (natEnd_le h)).2
      (yield_area_monotone_in_curve _ _ (natEnd_le h) (fun t ht => ?_))
    have h0 : 0 ≤ t := by grind
    refine le_of_equal_le (equal_symm (zeroCurve_value _ _ t ht))
      (equal_symm (fracCurve_value n Q _ hm t ⟨h0, ht.2⟩)) ?_
    exact le_trans (zero_le_scale_zero (pow_between h0 ht.2 n).1)
      (scale_le_scale_of_nonneg (pow_between h0 ht.2 n).1
        (exp_neg_between_zero_and_two_over _ (pow_between h0 ht.2 (Q + 1)).1).1)
  · refine le_trans (yield_area_monotone_in_curve _
      ((gammaCurve n (1 + (m : Rat)) hm).restrict (1 + (j : Rat)) (1 + (m : Rat)) hj Rat.le_refl)
      (natEnd_le h) (fun t ht => ?_)) (gammaPiece_le n h)
    have h0 : 0 ≤ t := by grind
    have h1 : 1 ≤ t := by have := Rat.natCast_nonneg (a := j); grind
    refine le_of_equal_le (equal_symm (fracCurve_value n Q _ hm t ⟨h0, ht.2⟩))
      (equal_symm (gammaCurve_value n _ hm t ⟨h0, ht.2⟩)) ?_
    exact scale_le_scale_of_nonneg (pow_between h0 ht.2 n).1 (exp_neg_antitone h0 (le_pow_succ h1 Q))

theorem fracArea_settle (n Q : Nat) (j m : Nat) (h : j ≤ m) :
    fracArea n Q j ≤ add (fracArea n Q m) (ofRat (2 * overOnePlus (gammaConst n) j)) ∧
      fracArea n Q m ≤ add (fracArea n Q j) (ofRat (2 * overOnePlus (gammaConst n) j)) := by
  have hj := natEnd_nonneg j
  have hm := natEnd_nonneg m
  have hjm := natEnd_le h
  have sp := yield_equal_area_and_sum_of_areas_split_at_point
    (fracCurve n Q (1 + (m : Rat)) hm) hj hjm
  have hL : ((fracCurve n Q (1 + (m : Rat)) hm).restrict 0 (1 + (j : Rat)) Rat.le_refl hjm).area hj ≈
      fracArea n Q j :=
    area_equal_of_values_equal _ _ hj (fun t ht => equal_trans (fracCurve_value n Q _ hm t ⟨ht.1, by grind⟩)
      (equal_symm (fracCurve_value n Q _ hj t ht)))
  have T := fracPiece_between n Q h
  have t0 : ofRat (0 : Rat) ≤ ofRat (2 * overOnePlus (gammaConst n) j) :=
    ofRat_le_ofRat (by have := overOnePlus_nonneg (gammaConst_nonneg n) j; grind)
  constructor
  · -- A_j ≈ L ≤ L + T ≈ A_m ≤ A_m + tail
    refine le_trans hL.2 (le_trans (le_add_of_zero_le T.1) (le_trans sp.2 (le_add_of_zero_le t0)))
  · exact le_trans sp.1 (add_le_add hL.1 T.2)

/-- The areas out to 1, 2, 3, … of u^n e^(−u^q). -/
def fracOutward (n Q : Nat) : OutwardAreas where
  area := fracArea n Q
  tail j := 2 * overOnePlus (gammaConst n) j
  tail_nonneg j := by have := overOnePlus_nonneg (gammaConst_nonneg n) j; grind
  tail_small := overOnePlus_small (gammaConst n)
  settle := fracArea_settle n Q

/-- **Γ((n + 1)/(Q + 1))** = (Q + 1) · ∫₀^∞ u^n e^(−u^(Q+1)) du, as a number. -/
def gammaAtFraction (n Q : Nat) : Bracket Rat := scale ((Q : Rat) + 1) (fracOutward n Q).toInfinity

/-! ## Check: q = 1 gives the whole-number Γ -/

/-- **At q = 1, Γ((n + 1)/1) = n!**: the areas match the whole-number ones out to every 1 + j, so the number out
    to infinity is n!, as on page 9.2.5.4.18. -/
theorem gamma_at_fraction_over_one_equal_factorial (n : Nat) : gammaAtFraction n 0 ≈ ofRat (fact n : Rat) := by
  unfold gammaAtFraction
  rw [show ((0 : Nat) : Rat) + 1 = 1 by grind]
  refine equal_trans (scale_one_equal _) ?_
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have hj := natEnd_nonneg j
  have same : fracArea n 0 j ≈ gammaArea n j :=
    area_equal_of_values_equal _ _ hj (fun t ht => equal_trans (fracCurve_value n 0 _ hj t ht) (by
      have e : t ^ (0 + 1) = t := by rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      rw [e]; exact equal_symm (gammaCurve_value n _ hj t ht)))
  have h := gammaArea_near_factorial n j
  have h0 := overOnePlus_nonneg (gammaConst_nonneg n) j
  have tw : ofRat (overOnePlus (gammaConst n) j) ≤ ofRat (2 * overOnePlus (gammaConst n) j) :=
    ofRat_le_ofRat (by grind)
  constructor
  · exact le_trans same.1 (le_trans h.1 (add_le_add (le_refl _) tw))
  · exact le_trans h.2 (add_le_add same.2 tw)

end Moves.Limits.GammaFractions
