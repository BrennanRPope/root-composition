import FusedAlgebra.Foundations.Lean_9_2_5_4_43__StirlingConstant
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution

/-!
# Rung 4 through Wallis: sine powers over a quarter turn (page 9.2.5.4.45)

Brennan, Dec 15, 2026: "maybe we should go on uh, through Wallis now" and "let's try both and see which one we like
best at the end". This is the Wallis route to Stirling's constant; the Gamma route is page 9.2.5.4.44.

The picture. Walk the quarter circle by the slope s of the half-angle ray, s from 0 to 1. The point on the circle is
(cos θ, sin θ) = ((1 − s²)/(1 + s²), 2s/(1 + s²)), a fraction for every fraction s (the rational parametrization of
the circle), and the angle grows at the rate 2/(1 + s²), twice the angle rate of page 9.2.5.4.35. So the area under
sinᵐ θ over the quarter turn is the area under (2s/(1 + s²))ᵐ · 2/(1 + s²) for s from 0 to 1: a fraction curve, with
no square root, no sine as a number and no real numbers.

Three facts about these areas Iₘ give Wallis' squeeze:
- I₀ = π/2 (twice the angle area to 1, page 9.2.5.4.36) and I₁ = 1;
- the reduction (m + 2)·I_{m+2} = (m + 1)·Iₘ, from the area under the rate of sin^{m+1}·cos (it starts and ends at 0);
- I_{m+1} ≤ Iₘ, because sin ≤ 1.

Known math: Wallis' integrals and product (Wallis 1656), the reduction by parts, the tangent half-angle substitution.
Mathlib: `Real.Wallis.W`, `Real.tendsto_prod_pi_div_two`, `integral_sin_pow`. Ours: on fractions in core Lean, with
the circle walked by fractions; no `sorry`.
-/

namespace Moves.Limits.WallisSinePowers

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.Gamma Moves.Limits.AngleArea Moves.Limits.AreaBySubstitution Moves.Limits.PiNumber
open Moves.Limits.StirlingConstant Moves.Limits.ChainRule Moves.Limits.GammaSameFraction Moves.Limits.GammaFractions
open Moves.Limits.StirlingRemainder Moves.Limits.ExpOfLog Moves.Limits.GammaOfNumber Moves.Limits.PowerOfNumber
open Moves.Limits.ToInfinity CircleOp.E CircleOp.Cube Moves

/-! ## The quarter circle walked by fractions -/

theorem one_add_sq_pos (s : Rat) : 0 < 1 + s * s := by
  have := Moves.Limits.LogAll.sq_nonneg' s; grind

/-- The angle rate times 1 + s² is 1. -/
theorem angleRate_mul (s : Rat) : angleRate s * (1 + s * s) = 1 := by
  unfold angleRate; exact Rat.inv_mul_cancel _ (by have := one_add_sq_pos s; grind)

theorem angleRate_pos (s : Rat) : 0 < angleRate s := by
  unfold angleRate; exact Rat.inv_pos.mpr (one_add_sq_pos s)

/-- **The rate of the angle along the half-angle slope**, 2/(1 + s²) (the angle doubles the half-angle). -/
def halfAngleRate (s : Rat) : Rat := 2 * angleRate s

/-- **The sine read from the half-angle slope**, 2s/(1 + s²). -/
def halfAngleSine (s : Rat) : Rat := s * halfAngleRate s

/-- **The cosine read from the half-angle slope**, (1 − s²)/(1 + s²) = 2/(1 + s²) − 1. -/
def halfAngleCosine (s : Rat) : Rat := halfAngleRate s - 1

/-- On [0, 1]: 1/2 ≤ 1/(1 + s²) ≤ 1. -/
theorem angleRate_between {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 / 2 ≤ angleRate s ∧ angleRate s ≤ 1 := by
  have e := angleRate_mul s
  have p := angleRate_pos s
  have q := Moves.Limits.LogAll.sq_nonneg' s
  have ss : s * s ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first h1 h0
    simp only [ProductInput.withFactor] at this; grind
  have m1 := yield_product_keeps_sign_above_zero .weak (Rat.le_of_lt p) q
  have m2 := yield_product_monotone_in_one_input .weak .second ss (Rat.le_of_lt p)
  simp only [ProductInput.withFactor] at m2
  constructor <;> grind

/-- The circle: cos² + sin² = 1, read from the half-angle slope. -/
theorem halfAngle_circle (s : Rat) :
    halfAngleCosine s * halfAngleCosine s + halfAngleSine s * halfAngleSine s = 1 := by
  unfold halfAngleCosine halfAngleSine halfAngleRate
  have e := angleRate_mul s
  generalize angleRate s = a at e ⊢
  have : (2 * a - 1) * (2 * a - 1) + s * (2 * a) * (s * (2 * a)) = 4 * a * (a * (1 + s * s)) - 4 * a + 1 := by grind
  rw [this, e]; grind

/-- On [0, 1] the sine, the cosine and the rate stay in range: 0 ≤ sin ≤ 1, 0 ≤ cos ≤ 1, 1 ≤ rate ≤ 2. -/
theorem halfAngle_ranges {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (0 ≤ halfAngleSine s ∧ halfAngleSine s ≤ 1) ∧ (0 ≤ halfAngleCosine s ∧ halfAngleCosine s ≤ 1) ∧
    (1 ≤ halfAngleRate s ∧ halfAngleRate s ≤ 2) := by
  obtain ⟨l, u⟩ := angleRate_between h0 h1
  have e := angleRate_mul s
  unfold halfAngleSine halfAngleCosine halfAngleRate
  generalize angleRate s = a at l u e ⊢
  have d := Moves.Limits.LogAll.sq_nonneg' (1 - s)
  have ad := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ a by grind) d
  have sa := yield_product_keeps_sign_above_zero .weak h0 (show (0 : Rat) ≤ 2 * a by grind)
  have k : s * (2 * a) = 1 - a * ((1 - s) * (1 - s)) := by
    have : a * ((1 - s) * (1 - s)) = a * (1 + s * s) - 2 * (s * a) := by grind
    rw [this, e]; grind
  refine ⟨⟨sa, ?_⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  rw [k]; grind

/-! ## How fast they move -/

/-- The angle rates at two points: 1/(1 + y²) − 1/(1 + x²) = −(y − x)(x + y)/((1 + x²)(1 + y²)). -/
theorem angleRate_sub (x y : Rat) :
    angleRate y - angleRate x = -(angleRate x * angleRate y * ((y - x) * (x + y))) := by
  have ex := angleRate_mul x
  have ey := angleRate_mul y
  generalize angleRate x = a at ex ⊢
  generalize angleRate y = b at ey ⊢
  have : -(a * b * ((y - x) * (x + y))) = b * (a * (1 + x * x)) - a * (b * (1 + y * y)) := by grind
  rw [this, ex, ey]; grind

/-- The sine at two points: y/(1 + y²) − x/(1 + x²) = (y − x)(1 − xy)/((1 + x²)(1 + y²)). -/
theorem sineHalf_sub (x y : Rat) :
    y * angleRate y - x * angleRate x = angleRate x * angleRate y * ((y - x) * (1 - x * y)) := by
  have ex := angleRate_mul x
  have ey := angleRate_mul y
  generalize angleRate x = a at ex ⊢
  generalize angleRate y = b at ey ⊢
  have : a * b * ((y - x) * (1 - x * y)) = y * b * (a * (1 + x * x)) - x * a * (b * (1 + y * y)) := by grind
  rw [this, ex, ey]; grind

theorem rates_product_between {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ angleRate x * angleRate y ∧ angleRate x * angleRate y ≤ 1 := by
  obtain ⟨lx, ux⟩ := angleRate_between hx (by grind)
  obtain ⟨ly, uy⟩ := angleRate_between (by grind) hy
  have m := yield_product_monotone_in_one_input .weak .first uy (show (0 : Rat) ≤ angleRate x by grind)
  simp only [ProductInput.withFactor] at m
  exact ⟨yield_product_keeps_sign_above_zero .weak (by grind) (by grind), by grind⟩

/-- 0 ≤ c ≤ 1 and |v| ≤ V give |c v| ≤ V. -/
theorem unit_mul_within {c v V : Rat} (hc : 0 ≤ c ∧ c ≤ 1) (hv : -V ≤ v ∧ v ≤ V) : -V ≤ c * v ∧ c * v ≤ V := by
  have := mul_within (U := 1) (u := c) ⟨by grind, hc.2⟩ hv
  constructor <;> grind

/-- The rate moves by at most 4 per unit of s on [0, 1]. -/
theorem halfAngleRate_slope : SlopeBound halfAngleRate 0 1 4 := by
  intro x y hx hxy hy
  have e := angleRate_sub x y
  have c := rates_product_between hx hxy hy
  have w := unit_mul_within c (v := (y - x) * (x + y)) (V := 2 * (y - x)) (by
    have m1 := yield_product_monotone_in_one_input .weak .first (show x + y ≤ 2 by grind) (show (0 : Rat) ≤ y - x by grind)
    have m0 := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ y - x by grind) (show (0 : Rat) ≤ x + y by grind)
    simp only [ProductInput.withFactor] at m1; constructor <;> grind)
  unfold halfAngleRate; constructor <;> grind

/-- The sine moves by at most 2 per unit of s on [0, 1], and never falls. -/
theorem halfAngleSine_slope : SlopeBound halfAngleSine 0 1 2 := by
  intro x y hx hxy hy
  have e := sineHalf_sub x y
  have c := rates_product_between hx hxy hy
  have xy1 : x * y ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first hy hx
    have := yield_product_monotone_in_one_input .weak .second (show x ≤ 1 by grind) (show (0 : Rat) ≤ 1 by decide)
    simp only [ProductInput.withFactor] at *; grind
  have xy0 := yield_product_keeps_sign_above_zero .weak hx (show (0 : Rat) ≤ y by grind)
  have w := unit_mul_within c (v := (y - x) * (1 - x * y)) (V := y - x) (by
    have m1 := yield_product_monotone_in_one_input .weak .first (show 1 - x * y ≤ 1 by grind) (show (0 : Rat) ≤ y - x by grind)
    have m0 := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ y - x by grind) (show (0 : Rat) ≤ 1 - x * y by grind)
    simp only [ProductInput.withFactor] at m1; constructor <;> grind)
  unfold halfAngleSine halfAngleRate; constructor <;> grind

theorem halfAngleSine_rises : RisesOn halfAngleSine 0 1 := by
  intro x y hx hxy hy
  have e := sineHalf_sub x y
  have c := rates_product_between hx hxy hy
  have xy1 : x * y ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first hy hx
    have := yield_product_monotone_in_one_input .weak .second (show x ≤ 1 by grind) (show (0 : Rat) ≤ 1 by decide)
    simp only [ProductInput.withFactor] at *; grind
  have p := yield_product_keeps_sign_above_zero .weak c.1
    (yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ y - x by grind) (show (0 : Rat) ≤ 1 - x * y by grind))
  unfold halfAngleSine halfAngleRate; grind

/-! ## Their rates, to second order -/

/-- **yield close antiderivative of reciprocal** (candidate move, query level): the reciprocal rule.
    Plain words: if G grows at rate g and never drops below 1, then 1/G grows at rate −g/G².
    Formal: from CloseAntiderivative G g on [a, b], 1 ≤ G, |G| ≤ BG, |g| ≤ Bg and a slope bound L for G, returns
    CloseAntiderivative (1/G) (−g · (1/G)²). The error is (1/G(x))²·(1/G(y)) · (−G(x)·E_G + g(x)(y − x)(G(y) − G(x))),
    E_G the error for G, so at most (BG·M_G + Bg·L)(y − x)².
    Familiar names: the reciprocal rule, the quotient rule. Mathlib: `HasDerivAt.inv`. -/
theorem yield_close_antiderivative_of_reciprocal {G g : Rat → Rat} {a b BG Bg L : Rat}
    (hG : CloseAntiderivative G g a b) (h1 : ∀ t, a ≤ t → t ≤ b → 1 ≤ G t) (hBG : BoundedBy G a b BG)
    (hBg : BoundedBy g a b Bg) (hL : SlopeBound G a b L) (hBG0 : 0 ≤ BG) (hBg0 : 0 ≤ Bg) (hL0 : 0 ≤ L) :
    CloseAntiderivative (fun t => (G t)⁻¹) (fun t => -(g t * ((G t)⁻¹ * (G t)⁻¹))) a b := by
  obtain ⟨M, hM, hG⟩ := hG
  refine ⟨BG * M + Bg * L, ?_, fun x y hx hxy hy => ?_⟩
  · have := yield_product_keeps_sign_above_zero .weak hBG0 hM
    have := yield_product_keeps_sign_above_zero .weak hBg0 hL0
    grind
  have hd : 0 ≤ y - x := by grind
  have gx1 := h1 x hx (by grind)
  have gy1 := h1 y (by grind) hy
  have px : (G x)⁻¹ * G x = 1 := Rat.inv_mul_cancel _ (by grind)
  have py : (G y)⁻¹ * G y = 1 := Rat.inv_mul_cancel _ (by grind)
  have ppos : 0 < (G x)⁻¹ := Rat.inv_pos.mpr (by grind)
  have qpos : 0 < (G y)⁻¹ := Rat.inv_pos.mpr (by grind)
  have ple : (G x)⁻¹ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .second gx1 (Rat.le_of_lt ppos)
    simp only [ProductInput.withFactor] at this; grind
  have qle : (G y)⁻¹ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .second gy1 (Rat.le_of_lt qpos)
    simp only [ProductInput.withFactor] at this; grind
  have eG := hG x y hx hxy hy
  -- the numerator
  have n1 := mul_within (hBG x hx (by grind)) (v := G y - G x - g x * (y - x)) (V := M * (y - x) * (y - x))
    ⟨by grind, by grind⟩
  have sG := hL x y hx hxy hy
  have n2 := mul_within (hBg x hx (by grind)) (v := G y - G x) (V := L * (y - x)) ⟨by grind, by grind⟩
  have q1 := yield_product_monotone_in_one_input .weak .first n2.1 hd
  have q2 := yield_product_monotone_in_one_input .weak .first n2.2 hd
  simp only [ProductInput.withFactor] at q1 q2
  -- the factor (1/G x)²(1/G y) lies in [0, 1]
  have cpp := yield_product_keeps_sign_above_zero .weak (Rat.le_of_lt ppos) (Rat.le_of_lt ppos)
  have c1 := yield_product_monotone_in_one_input .weak .first ple (Rat.le_of_lt ppos)
  simp only [ProductInput.withFactor] at c1
  have cq := yield_product_keeps_sign_above_zero .weak cpp (Rat.le_of_lt qpos)
  have c2 := yield_product_monotone_in_one_input .weak .first qle cpp
  simp only [ProductInput.withFactor] at c2
  have w := unit_mul_within (c := (G x)⁻¹ * (G x)⁻¹ * (G y)⁻¹)
    (v := -(G x) * (G y - G x - g x * (y - x)) + g x * (y - x) * (G y - G x))
    (V := (BG * M + Bg * L) * (y - x) * (y - x)) ⟨cq, by grind⟩ (by constructor <;> grind)
  show (G y)⁻¹ - (G x)⁻¹ - -(g x * ((G x)⁻¹ * (G x)⁻¹)) * (y - x) ≤ _ ∧
    _ ≤ (G y)⁻¹ - (G x)⁻¹ - -(g x * ((G x)⁻¹ * (G x)⁻¹)) * (y - x)
  generalize (G x)⁻¹ = p at px ppos w ⊢
  generalize (G y)⁻¹ = q at py qpos w ⊢
  have split : p * p * q * (-(G x) * (G y - G x - g x * (y - x)) + g x * (y - x) * (G y - G x)) =
      -p * (p * G x) * (q * G y) + q * (p * G x) * (p * G x) + p * p * g x * (y - x) * (q * G y) := by grind
  rw [px, py] at split
  constructor <;> grind

/-- 1 + s² grows at rate 2s, exactly to second order: the error is (y − x)². -/
theorem close_one_add_sq (a b : Rat) : CloseAntiderivative (fun t => 1 + t * t) (fun t => 2 * t) a b :=
  ⟨1, by decide, fun x y _ _ _ => by
    have : 1 + y * y - (1 + x * x) - 2 * x * (y - x) = 1 * (y - x) * (y - x) := by grind
    show 1 + y * y - (1 + x * x) - 2 * x * (y - x) ≤ 1 * (y - x) * (y - x) ∧
      -(1 * (y - x) * (y - x)) ≤ 1 + y * y - (1 + x * x) - 2 * x * (y - x)
    have q := LogAll.sq_nonneg' (y - x)
    rw [this]; constructor <;> grind⟩

/-- **The rate's rate**: 2/(1 + s²) changes at the rate −sin · rate. -/
theorem close_halfAngleRate :
    CloseAntiderivative halfAngleRate (fun t => -(halfAngleSine t * halfAngleRate t)) 0 1 := by
  have r := yield_close_antiderivative_of_reciprocal (close_one_add_sq 0 1) (BG := 2) (Bg := 2) (L := 2)
    (fun t ht _ => by have := LogAll.sq_nonneg' t; grind)
    (fun t ht ht1 => by
      have := yield_product_monotone_in_one_input .weak .first ht1 ht
      have := LogAll.sq_nonneg' t; simp only [ProductInput.withFactor] at *; constructor <;> grind)
    (fun t ht ht1 => by constructor <;> grind)
    (fun x y hx hxy hy => by
      have m1 := yield_product_monotone_in_one_input .weak .first (show x + y ≤ 2 by grind) (show (0 : Rat) ≤ y - x by grind)
      have m0 := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ y - x by grind) (show (0 : Rat) ≤ x + y by grind)
      simp only [ProductInput.withFactor] at m1
      have : 1 + y * y - (1 + x * x) = (y - x) * (x + y) := by grind
      constructor <;> grind)
    (by decide) (by decide) (by decide)
  have s := close_scale 2 (by decide) r
  refine close_congr (close_same_rise s (fun t => by unfold halfAngleRate angleRate; rfl)) (fun t _ _ => ?_)
  unfold halfAngleSine halfAngleRate angleRate; grind

/-- **The sine's rate**: sin read from the half-angle slope changes at the rate cos · rate. -/
theorem close_halfAngleSine :
    CloseAntiderivative halfAngleSine (fun t => halfAngleCosine t * halfAngleRate t) 0 1 := by
  have p := yield_close_antiderivative_of_product (close_id 0 1) close_halfAngleRate (BF := 1) (Bf := 1) (BG := 2)
    (fun t ht ht1 => by constructor <;> grind) (fun t _ _ => by constructor <;> grind)
    (fun t ht ht1 => by have := halfAngle_ranges ht ht1; constructor <;> grind) halfAngleRate_slope
    (by decide) (by decide) (by decide) (by decide)
  refine close_congr (close_same_rise p (fun t => by unfold halfAngleSine; rfl)) (fun t _ _ => ?_)
  have e := angleRate_mul t
  unfold halfAngleCosine halfAngleSine halfAngleRate
  generalize angleRate t = a at e ⊢
  have : 1 * (2 * a) + t * -(t * (2 * a) * (2 * a)) = (2 * a - 1) * (2 * a) + 2 * a * (2 - 2 * (a * (1 + t * t))) := by
    grind
  rw [this, e]; grind

/-- **The cosine's rate**: cos read from the half-angle slope changes at the rate −sin · rate. -/
theorem close_halfAngleCosine :
    CloseAntiderivative halfAngleCosine (fun t => -(halfAngleSine t * halfAngleRate t)) 0 1 := by
  have c : CloseAntiderivative (fun _ => (-1 : Rat)) (fun _ => 0) 0 1 :=
    ⟨0, Rat.le_refl, fun x y _ _ _ => by constructor <;> grind⟩
  have p := close_add close_halfAngleRate c
  refine close_congr (close_same_rise p (fun t => by unfold halfAngleCosine; grind)) (fun t _ _ => by grind)

theorem halfAngleCosine_slope : SlopeBound halfAngleCosine 0 1 4 := by
  intro x y hx hxy hy
  have := halfAngleRate_slope x y hx hxy hy
  unfold halfAngleCosine; constructor <;> grind

/-! ## Powers of the sine over the quarter turn -/

theorem unit_pow_between {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ m : Nat, 0 ≤ t ^ m ∧ t ^ m ≤ 1
  | 0 => by rw [Rat.pow_zero]; decide
  | m + 1 => by
    have ih := unit_pow_between h0 h1 m
    rw [Rat.pow_succ]
    have m1 := yield_product_monotone_in_one_input .weak .second h1 ih.1
    simp only [ProductInput.withFactor] at m1
    exact ⟨yield_product_keeps_sign_above_zero .weak ih.1 h0, by grind⟩

theorem sine_pow_between {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : Nat) :
    0 ≤ halfAngleSine s ^ m ∧ halfAngleSine s ^ m ≤ 1 :=
  unit_pow_between (halfAngle_ranges h0 h1).1.1 (halfAngle_ranges h0 h1).1.2 m

/-- **The curve for sinᵐ over the quarter turn**, read along the half-angle slope: (2s/(1 + s²))ᵐ · 2/(1 + s²). -/
def sinePowerCurve (m : Nat) (s : Rat) : Rat := halfAngleSine s ^ m * halfAngleRate s

/-- A slope bound for sinᵐ, one factor at a time. -/
def sinePowSlope : Nat → Rat
  | 0 => 0
  | m + 1 => 1 * 2 + 1 * sinePowSlope m

theorem sinePowSlope_nonneg : ∀ m, 0 ≤ sinePowSlope m
  | 0 => Rat.le_refl
  | m + 1 => by have := sinePowSlope_nonneg m; simp only [sinePowSlope]; grind

theorem slope_sine_pow : ∀ m, SlopeBound (fun s => halfAngleSine s ^ m) 0 1 (sinePowSlope m)
  | 0 => fun x y _ hxy _ => by simp only [Rat.pow_zero, sinePowSlope]; constructor <;> grind
  | m + 1 => by
    have h := slopeBound_mul (slope_sine_pow m) halfAngleSine_slope (Bf := 1) (Bg := 1)
      (fun t ht ht1 => by have := sine_pow_between ht ht1 m; constructor <;> grind)
      (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).1; constructor <;> grind)
    intro x y hx hxy hy
    have := h x y hx hxy hy
    simp only [Rat.pow_succ, sinePowSlope] at this ⊢
    exact this

/-- A slope bound for the sinᵐ curve. -/
def curveSlope (m : Nat) : Rat := 1 * 4 + 2 * sinePowSlope m

theorem curveSlope_nonneg (m : Nat) : 0 ≤ curveSlope m := by
  have := sinePowSlope_nonneg m; unfold curveSlope; grind

theorem slope_sinePowerCurve (m : Nat) : SlopeBound (sinePowerCurve m) 0 1 (curveSlope m) :=
  slopeBound_mul (slope_sine_pow m) halfAngleRate_slope (Bf := 1) (Bg := 2)
    (fun t ht ht1 => by have := sine_pow_between ht ht1 m; constructor <;> grind)
    (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).2.2; constructor <;> grind)

/-- **Iₘ, the area under sinᵐ over a quarter turn**, as the area under the sinᵐ curve for s from 0 to 1. -/
def sinePowerArea (m : Nat) : Bracket :=
  areaUnder (sinePowerCurve m) 0 1 (curveSlope m) (by decide) (curveSlope_nonneg m) (slope_sinePowerCurve m)

/-- Two curves equal at every point of [a, b] have the same area. -/
theorem area_congr_of_pointwise {f g : Rat → Rat} {a b Lf Lg : Rat} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (h : ∀ x, a ≤ x → x ≤ b → f x = g x) :
    areaUnder f a b Lf hab hLf hf ≈ areaUnder g a b Lg hab hLg hg :=
  ⟨yield_area_monotone_in_curve_of_fraction_curves hab hLf hLg hf hg (fun x h1 h2 => by rw [h x h1 h2]; exact Rat.le_refl),
   yield_area_monotone_in_curve_of_fraction_curves hab hLg hLf hg hf (fun x h1 h2 => by rw [h x h1 h2]; exact Rat.le_refl)⟩

/-- **I_{m+1} ≤ Iₘ**: the sine never passes 1, so each higher power sits under the one before. -/
theorem sinePowerArea_anti (m : Nat) : sinePowerArea (m + 1) ≤ sinePowerArea m :=
  yield_area_monotone_in_curve_of_fraction_curves (by decide) (curveSlope_nonneg _) (curveSlope_nonneg _)
    (slope_sinePowerCurve _) (slope_sinePowerCurve _) (fun x hx hx1 => by
      have r := halfAngle_ranges hx hx1
      have p := sine_pow_between hx hx1 m
      have pr := yield_product_keeps_sign_above_zero .weak p.1 (show (0 : Rat) ≤ halfAngleRate x by grind)
      have mono := yield_product_monotone_in_one_input .weak .first r.1.2 pr
      simp only [ProductInput.withFactor] at mono
      unfold sinePowerCurve; rw [Rat.pow_succ]
      generalize halfAngleSine x ^ m = P at pr mono ⊢
      generalize halfAngleSine x = s at mono ⊢
      generalize halfAngleRate x = r at pr mono ⊢
      have : P * s * r = s * (P * r) := by grind
      rw [this]; grind)

/-- **I₀ = π/2**: a quarter turn of angle. -/
theorem sinePowerArea_zero : sinePowerArea 0 ≈ scale (1 / 2) pi := by
  have e1 : sinePowerArea 0 ≈ areaUnder (fun x => 2 * angleRate x) 0 1 4 (by decide) (by decide) halfAngleRate_slope :=
    area_congr_of_pointwise _ _ _ _ _ (fun x _ _ => by
      unfold sinePowerCurve halfAngleRate; rw [Rat.pow_zero]; grind)
  have e2 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve 2 (show (0 : Rat) ≤ 1 by decide)
    (show (0 : Rat) ≤ 1 by decide) (show (0 : Rat) ≤ 4 by decide) (angleRate_slope Rat.le_refl) halfAngleRate_slope
  have e3 := scale_congr_of_nonneg (show (0 : Rat) ≤ 2 by decide) angle_area_to_one_equal_quarter_pi
  refine equal_trans e1 (equal_trans e2 (equal_trans e3 ?_))
  bracket_ring_scaled

/-- **I₁ = 1**: the area under the sine over a quarter turn is the cosine's whole drop, from 1 to 0. -/
theorem sinePowerArea_one : sinePowerArea 1 ≈ ofRat 1 := by
  have c := close_congr (close_neg close_halfAngleCosine) (g := sinePowerCurve 1) (fun t _ _ => by
    unfold sinePowerCurve; rw [Rat.pow_succ, Rat.pow_zero]; grind)
  obtain ⟨M, hM, hF⟩ := c
  have A := yield_area_equal_by_antiderivative_of_fraction_curve (by decide) (curveSlope_nonneg 1)
    (slope_sinePowerCurve 1) _ hM hF
  refine equal_trans A ?_
  have : (fun t => -halfAngleCosine t) 1 - (fun t => -halfAngleCosine t) 0 = 1 := by
    unfold halfAngleCosine halfAngleRate angleRate; decide +kernel
  rw [this]; exact equal_refl _

/-! ## The reduction: (m + 2)·I_{m+2} = (m + 1)·Iₘ -/

/-- A curve stretched by c, with |c| ≤ C, keeps a slope bound C·L. -/
theorem slopeBound_scale {f : Rat → Rat} {a b L C : Rat} (c : Rat) (hf : SlopeBound f a b L) (hc : -C ≤ c ∧ c ≤ C) :
    SlopeBound (fun x => c * f x) a b (C * L) := by
  intro x y hx hxy hy
  have sf := hf x y hx hxy hy
  have w := mul_within hc (v := f y - f x) (V := L * (y - x)) ⟨by grind, by grind⟩
  have e1 : c * f y - c * f x = c * (f y - f x) := by grind
  have e2 : C * (L * (y - x)) = C * L * (y - x) := by grind
  show c * f y - c * f x ≤ _ ∧ c * f x - c * f y ≤ _
  constructor <;> grind

/-- Two curves added keep the sum of their slope bounds. -/
theorem slopeBound_add {f g : Rat → Rat} {a b Lf Lg : Rat} (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) :
    SlopeBound (fun x => f x + g x) a b (Lf + Lg) := by
  intro x y hx hxy hy
  have sf := hf x y hx hxy hy
  have sg := hg x y hx hxy hy
  show f y + g y - (f x + g x) ≤ _ ∧ f x + g x - (f y + g y) ≤ _
  constructor <;> grind

/-- sin^{n+1} along the half-angle slope rises at the rate (n + 1)·sinⁿ·cos·rate (the chain rule). -/
theorem close_sine_pow (n : Nat) :
    CloseAntiderivative (fun t => halfAngleSine t ^ (n + 1))
      (fun t => ((n : Rat) + 1) * halfAngleSine t ^ n * (halfAngleCosine t * halfAngleRate t)) 0 1 := by
  have hn : (0 : Rat) ≤ (n : Rat) + 1 := by have := Rat.natCast_nonneg (a := n); grind
  exact yield_close_antiderivative_along_rising_curve (close_pow (X := 1) (by decide) n) close_halfAngleSine
    halfAngleSine_rises (fun t ht ht1 => (halfAngle_ranges ht ht1).1) halfAngleSine_slope
    (Bf := (n : Rat) + 1) (fun t ht ht1 => by
      have p := unit_pow_between ht ht1 n
      have m := yield_product_monotone_in_one_input .weak .second p.2 hn
      have m0 := yield_product_keeps_sign_above_zero .weak hn p.1
      simp only [ProductInput.withFactor] at m
      constructor <;> grind) (by decide) hn

/-- The curve whose area is (m + 1)·Iₘ − (m + 2)·I_{m+2}. -/
def reductionCurve (m : Nat) (t : Rat) : Rat :=
  ((m : Rat) + 1) * sinePowerCurve m t + (-((m : Rat) + 2)) * sinePowerCurve (m + 2) t

/-- **sin^{m+1}·cos rises at the rate (m + 1)·sinᵐ − (m + 2)·sin^{m+2}** (times the angle's rate), using
    cos² = 1 − sin². -/
theorem close_sine_pow_cos (m : Nat) :
    CloseAntiderivative (fun t => halfAngleSine t ^ (m + 1) * halfAngleCosine t) (reductionCurve m) 0 1 := by
  have hm : (0 : Rat) ≤ (m : Rat) + 1 := by have := Rat.natCast_nonneg (a := m); grind
  have p := yield_close_antiderivative_of_product (close_sine_pow m) close_halfAngleCosine
    (BF := 1) (Bf := ((m : Rat) + 1) * 2) (BG := 1) (L := 4)
    (fun t ht ht1 => by have := sine_pow_between ht ht1 (m + 1); constructor <;> grind)
    (fun t ht ht1 => by
      have r := halfAngle_ranges ht ht1
      have q := sine_pow_between ht ht1 m
      have kr0 := yield_product_keeps_sign_above_zero .weak r.2.1.1 (show (0 : Rat) ≤ halfAngleRate t by grind)
      have kr2 := yield_product_monotone_in_one_input .weak .first r.2.1.2 (show (0 : Rat) ≤ halfAngleRate t by grind)
      simp only [ProductInput.withFactor] at kr2
      have qk0 := yield_product_keeps_sign_above_zero .weak q.1 kr0
      have qk := yield_product_monotone_in_one_input .weak .first q.2 kr0
      simp only [ProductInput.withFactor] at qk
      have a0 := yield_product_keeps_sign_above_zero .weak hm qk0
      have a2 := yield_product_monotone_in_one_input .weak .second (show halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t) ≤ 2 by grind) hm
      simp only [ProductInput.withFactor] at a2
      have e : ((m : Rat) + 1) * halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t) =
          ((m : Rat) + 1) * (halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t)) := by grind
      show -(((m : Rat) + 1) * 2) ≤ _ ∧ _ ≤ ((m : Rat) + 1) * 2
      rw [e]; constructor <;> grind)
    (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).2.1; constructor <;> grind) halfAngleCosine_slope
    (by decide) (by grind) (by decide) (by decide)
  refine close_congr p (fun t _ _ => ?_)
  have circ := halfAngle_circle t
  unfold reductionCurve sinePowerCurve
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]
  generalize halfAngleSine t ^ m = P
  generalize halfAngleSine t = s at circ ⊢
  generalize halfAngleCosine t = k at circ ⊢
  generalize halfAngleRate t = r
  have e : ((m : Rat) + 1) * P * (k * r) * k = ((m : Rat) + 1) * P * r * (k * k) := by grind
  have kk : k * k = 1 - s * s := by grind
  rw [kk] at e
  grind

/-- **The reduction** (candidate move setting, query level): (m + 1)·Iₘ − (m + 2)·I_{m+2} = 0, the area under the
    rate of sin^{m+1}·cos, which is 0 at both ends of the quarter turn.
    Familiar name: the reduction formula for Wallis' integrals, ∫ sinⁿ = (n − 1)/n · ∫ sinⁿ⁻², by parts.
    Mathlib: `integral_sin_pow`. -/
theorem sine_power_reduction (m : Nat) :
    add (scale ((m : Rat) + 1) (sinePowerArea m)) (scale (-((m : Rat) + 2)) (sinePowerArea (m + 2))) ≈ ofRat 0 := by
  have hm := Rat.natCast_nonneg (a := m)
  have hf := slopeBound_scale ((m : Rat) + 1) (slope_sinePowerCurve m) (C := (m : Rat) + 1) ⟨by grind, by grind⟩
  have hg := slopeBound_scale (-((m : Rat) + 2)) (slope_sinePowerCurve (m + 2)) (C := (m : Rat) + 2) ⟨by grind, by grind⟩
  have c1 := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ (m : Rat) + 1 by grind) (curveSlope_nonneg m)
  have c2 := yield_product_keeps_sign_above_zero .weak (show (0 : Rat) ≤ (m : Rat) + 2 by grind) (curveSlope_nonneg (m + 2))
  have hs := slopeBound_add hf hg
  have S := yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves (by decide) c1 c2 (by grind) hf hg hs
  have A1 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve ((m : Rat) + 1) (by decide)
    (curveSlope_nonneg m) c1 (slope_sinePowerCurve m) hf
  have A2 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve (-((m : Rat) + 2)) (by decide)
    (curveSlope_nonneg (m + 2)) c2 (slope_sinePowerCurve (m + 2)) hg
  obtain ⟨M, hM, hF⟩ := close_sine_pow_cos m
  have F := yield_area_equal_by_antiderivative_of_fraction_curve (by decide) (by grind) hs _ hM hF
  have ends : (fun t => halfAngleSine t ^ (m + 1) * halfAngleCosine t) 1 -
      (fun t => halfAngleSine t ^ (m + 1) * halfAngleCosine t) 0 = 0 := by
    have k1 : halfAngleCosine 1 = 0 := by unfold halfAngleCosine halfAngleRate angleRate; decide +kernel
    have s0 : halfAngleSine 0 = 0 := by unfold halfAngleSine; grind
    show halfAngleSine 1 ^ (m + 1) * halfAngleCosine 1 - halfAngleSine 0 ^ (m + 1) * halfAngleCosine 0 = 0
    rw [k1, s0, Rat.pow_succ]; grind
  rw [ends] at F
  exact equal_trans (add_congr (equal_symm A1) (equal_symm A2)) (equal_trans (equal_symm S) F)

/-- The reduction solved: I_{m+2} = (m + 1)/(m + 2) · Iₘ. -/
theorem sinePowerArea_step (m : Nat) :
    sinePowerArea (m + 2) ≈ scale (((m : Rat) + 1) * ((m : Rat) + 2)⁻¹) (sinePowerArea m) := by
  have hm := Rat.natCast_nonneg (a := m)
  have inv : ((m : Rat) + 2)⁻¹ * ((m : Rat) + 2) = 1 := Rat.inv_mul_cancel _ (by grind)
  have R := sine_power_reduction m
  have e : sinePowerArea (m + 2) ≈ sub (scale (((m : Rat) + 1) * ((m : Rat) + 2)⁻¹) (sinePowerArea m))
      (scale (((m : Rat) + 2)⁻¹) (add (scale ((m : Rat) + 1) (sinePowerArea m))
        (scale (-((m : Rat) + 2)) (sinePowerArea (m + 2))))) := by
    generalize ((m : Rat) + 2)⁻¹ = u at inv ⊢
    bracket_ring_scaled
  refine equal_trans e (equal_trans (sub_congr (equal_refl _) (scale_congr_of_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (show (0 : Rat) < (m : Rat) + 2 by grind))) R)) ?_)
  bracket_ring_scaled

/-! ## The even and odd areas in closed form -/

/-- **cₙ = (2n)!/(4ⁿ·(n!)²)**, the middle binomial coefficient over 4ⁿ, built one step at a time:
    c₀ = 1, c_{n+1} = cₙ·(2n + 1)/(2n + 2). -/
def middleShare : Nat → Rat
  | 0 => 1
  | n + 1 => middleShare n * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 2)⁻¹)

/-- The odd areas' values, one step at a time: o₀ = 1, o_{n+1} = oₙ·(2n + 2)/(2n + 3). -/
def oddShare : Nat → Rat
  | 0 => 1
  | n + 1 => oddShare n * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 3)⁻¹)

theorem two_n_cast (n : Nat) : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by push_cast; rfl

theorem two_n_one_cast (n : Nat) : ((2 * n + 1 : Nat) : Rat) = 2 * (n : Rat) + 1 := by push_cast; rfl

/-- **I_{2n} = cₙ · π/2.** -/
theorem sinePowerArea_even : ∀ n : Nat, sinePowerArea (2 * n) ≈ scale (middleShare n * (1 / 2)) pi
  | 0 => equal_trans sinePowerArea_zero (by simp only [middleShare]; bracket_ring_scaled)
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    have st := sinePowerArea_step (2 * n)
    rw [two_n_cast] at st
    refine equal_trans st (equal_trans (scale_congr_of_nonneg ?_ (sinePowerArea_even n)) ?_)
    · have := Rat.inv_pos.mpr (show (0 : Rat) < 2 * (n : Rat) + 2 by grind)
      exact Rat.le_of_lt (Rat.mul_pos (by grind) this)
    · simp only [middleShare]; bracket_ring_scaled

/-- **I_{2n+1} = oₙ.** -/
theorem sinePowerArea_odd : ∀ n : Nat, sinePowerArea (2 * n + 1) ≈ ofRat (oddShare n)
  | 0 => sinePowerArea_one
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega]
    have st := sinePowerArea_step (2 * n + 1)
    rw [two_n_one_cast] at st
    refine equal_trans st (equal_trans (scale_congr_of_nonneg ?_ (sinePowerArea_odd n)) ?_)
    · have := Rat.inv_pos.mpr (show (0 : Rat) < 2 * (n : Rat) + 1 + 2 by grind)
      exact Rat.le_of_lt (Rat.mul_pos (by grind) this)
    · refine equal_trans (scale_ofRat_equal _ _) ?_
      simp only [oddShare]
      have : (2 * (n : Rat) + 1 + 1) * (2 * (n : Rat) + 1 + 2)⁻¹ * oddShare n =
          oddShare n * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 3)⁻¹) := by
        rw [show 2 * (n : Rat) + 1 + 2 = 2 * (n : Rat) + 3 by grind]; grind
      rw [this]; exact equal_refl _

theorem middleShare_pos : ∀ n, 0 < middleShare n
  | 0 => by decide
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    simp only [middleShare]
    exact Rat.mul_pos (middleShare_pos n)
      (Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind)))

/-- (2n + 2)·c_{n+1} = (2n + 1)·cₙ. -/
theorem middleShare_succ_mul (n : Nat) :
    (2 * (n : Rat) + 2) * middleShare (n + 1) = (2 * (n : Rat) + 1) * middleShare n := by
  have hn := Rat.natCast_nonneg (a := n)
  have u : (2 * (n : Rat) + 2)⁻¹ * (2 * (n : Rat) + 2) = 1 := Rat.inv_mul_cancel _ (by grind)
  simp only [middleShare]
  generalize (2 * (n : Rat) + 2)⁻¹ = v at u ⊢
  have : (2 * (n : Rat) + 2) * (middleShare n * ((2 * (n : Rat) + 1) * v)) =
      (2 * (n : Rat) + 1) * middleShare n * (v * (2 * (n : Rat) + 2)) := by grind
  rw [this, u]; grind

/-- oₙ·(2n + 1)·cₙ = 1: the odd and even areas are tied (I_{2n+1}·I_{2n} = π/(2(2n + 1))). -/
theorem oddShare_mul_middle : ∀ n : Nat, oddShare n * ((2 * (n : Rat) + 1) * middleShare n) = 1
  | 0 => by simp only [oddShare, middleShare]; push_cast; grind
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    have ih := oddShare_mul_middle n
    have u : (2 * (n : Rat) + 3)⁻¹ * (2 * (n : Rat) + 3) = 1 := Rat.inv_mul_cancel _ (by grind)
    have st := middleShare_succ_mul n
    have e : oddShare (n + 1) * ((2 * ((n + 1 : Nat) : Rat) + 1) * middleShare (n + 1)) =
        oddShare n * ((2 * (n : Rat) + 3)⁻¹ * (2 * (n : Rat) + 3)) * ((2 * (n : Rat) + 2) * middleShare (n + 1)) := by
      simp only [oddShare]; push_cast; grind
    rw [e, u, st]; grind

/-- One fraction can't have two different partners giving 1. -/
theorem eq_of_mul_eq_one {x y z : Rat} (hy : x * y = 1) (hz : x * z = 1) : y = z :=
  calc y = y * (x * z) := by rw [hz]; grind
    _ = (x * y) * z := by grind
    _ = z := by rw [hy]; grind

/-- 16ⁿ = 4ⁿ·4ⁿ. -/
theorem sixteen_pow_eq (n : Nat) : (16 : Rat) ^ n = (4 : Rat) ^ n * (4 : Rat) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- cₙ·4ⁿ·(n!)² = (2n)!. -/
theorem middleShare_factorials : ∀ n : Nat,
    middleShare n * ((4 : Rat) ^ n * ((fact n : Rat) * (fact n : Rat))) = (fact (2 * n) : Rat)
  | 0 => by decide +kernel
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    have ih := middleShare_factorials n
    have u : (2 * (n : Rat) + 2)⁻¹ * (2 * (n : Rat) + 2) = 1 := Rat.inv_mul_cancel _ (by grind)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [middleShare, fact]
    push_cast
    rw [Rat.pow_succ, ← ih]
    generalize (2 * (n : Rat) + 2)⁻¹ = v at u ⊢
    generalize middleShare n = c
    generalize (4 : Rat) ^ n = Q
    generalize (fact n : Rat) = f
    have e : c * ((2 * (n : Rat) + 1) * v) * (Q * 4 * (((n : Rat) + 1) * f * (((n : Rat) + 1) * f))) =
        c * (Q * (f * f)) * (2 * (n : Rat) + 1) * (2 * (n : Rat) + 2) * (v * (2 * (n : Rat) + 2)) := by grind
    rw [e, u]; grind

/-- **The Wallis ratio from the middle share**: n·cₙ²·w(n) = 1 for n ≥ 1, so w(n) = 1/(n·cₙ²). -/
theorem wallisRatio_mul_middle (n : Nat) (hn : 0 < n) :
    ((n : Rat) * middleShare n * middleShare n) * wallisRatio n = 1 := by
  have F := middleShare_factorials n
  have hn' : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have Fp := fact_pos' (2 * n)
  have u : (n : Rat)⁻¹ * (n : Rat) = 1 := Rat.inv_mul_cancel _ (by grind)
  have w : (((fact (2 * n) : Rat) ^ 2)⁻¹) * ((fact (2 * n) : Rat) ^ 2) = 1 :=
    Rat.inv_mul_cancel _ (by have := pow_pos' Fp 2; grind)
  have p2 : ((fact (2 * n) : Rat) ^ 2) = (fact (2 * n) : Rat) * (fact (2 * n) : Rat) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
  have p4 : ((fact n : Rat) ^ 4) = (fact n : Rat) * (fact n : Rat) * ((fact n : Rat) * (fact n : Rat)) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
  unfold wallisRatio
  rw [sixteen_pow_eq, p4, p2]
  rw [p2] at w
  generalize ((fact (2 * n) : Rat) * (fact (2 * n) : Rat))⁻¹ = W at w ⊢
  generalize (n : Rat)⁻¹ = v at u ⊢
  generalize (fact (2 * n) : Rat) = Fv at F w
  generalize middleShare n = c at F ⊢
  generalize (4 : Rat) ^ n = Q at F ⊢
  generalize (fact n : Rat) = f at F ⊢
  have e : (n : Rat) * c * c * (Q * Q * (f * f * (f * f)) * (v * W)) =
      (v * (n : Rat)) * (W * ((c * (Q * (f * f))) * (c * (Q * (f * f))))) := by grind
  rw [e, u, F, w]; grind

/-! ## Wallis' squeeze -/

theorem pi_nonneg : ofRat 0 ≤ pi :=
  le_trans (fun n => by simp only [ofRat]; grind) pi_four_places.1

/-- A larger stretch of a number at least 0 is at least as large. -/
theorem scale_le_scale_of_le {a b : Rat} {X : Bracket} (hX : ofRat 0 ≤ X) (hab : a ≤ b) : scale a X ≤ scale b X := by
  have h0 := scale_le_scale_of_nonneg (show 0 ≤ b - a by grind) hX
  have e1 : scale b X ≈ add (scale a X) (scale (b - a) X) := by bracket_ring_scaled
  have e2 : add (scale a X) (scale (b - a) (ofRat 0)) ≈ scale a X := by bracket_ring_scaled
  exact le_trans e2.2 (le_trans (add_le_add (le_refl _) h0) e1.2)

/-- **π is at most every Wallis ratio**: from I_{2n} ≤ I_{2n−1}. -/
theorem pi_le_wallisRatio (k : Nat) : pi ≤ ofRat (wallisRatio (k + 1)) := by
  have hk := Rat.natCast_nonneg (a := k)
  have A := le_trans (sinePowerArea_even (k + 1)).2 (le_trans (sinePowerArea_anti (2 * k + 1))
    (sinePowerArea_odd k).1)
  have cp := middleShare_pos (k + 1)
  have ci : (middleShare (k + 1))⁻¹ * middleShare (k + 1) = 1 := Rat.inv_mul_cancel _ (by grind)
  have B := scale_le_scale_of_nonneg (show (0 : Rat) ≤ 2 * (middleShare (k + 1))⁻¹ by
    have := Rat.inv_pos.mpr cp; grind) A
  have e1 : scale (2 * (middleShare (k + 1))⁻¹) (scale (middleShare (k + 1) * (1 / 2)) pi) ≈ pi := by
    generalize (middleShare (k + 1))⁻¹ = v at ci ⊢
    bracket_ring_scaled
  have e2 := scale_ofRat_equal (2 * (middleShare (k + 1))⁻¹) (oddShare k)
  have C := le_trans e1.2 (le_trans B e2.1)
  -- 2·o_k/c_{k+1} is the Wallis ratio at k + 1
  have val : 2 * (middleShare (k + 1))⁻¹ * oddShare k = wallisRatio (k + 1) := by
    apply eq_of_mul_eq_one (x := ((k + 1 : Nat) : Rat) * middleShare (k + 1) * middleShare (k + 1))
    · have o := oddShare_mul_middle k
      have st := middleShare_succ_mul k
      push_cast
      generalize (middleShare (k + 1))⁻¹ = v at ci ⊢
      have e : ((k : Rat) + 1) * middleShare (k + 1) * middleShare (k + 1) * (2 * v * oddShare k) =
          (v * middleShare (k + 1)) * (oddShare k * ((2 * (k : Rat) + 2) * middleShare (k + 1))) := by grind
      rw [e, ci, st, o]; grind
    · exact wallisRatio_mul_middle (k + 1) (by omega)
  rw [val] at C; exact C

/-- **Every Wallis ratio is at most (1 + 1/(2n))·π**: from I_{2n+1} ≤ I_{2n}. -/
theorem wallisRatio_le (k : Nat) :
    ofRat (wallisRatio (k + 1)) ≤ scale (1 + ((k : Rat) + 1)⁻¹) pi := by
  have hk := Rat.natCast_nonneg (a := k)
  have A := le_trans (sinePowerArea_odd (k + 1)).2 (le_trans (sinePowerArea_anti (2 * (k + 1)))
    (sinePowerArea_even (k + 1)).1)
  have cp := middleShare_pos (k + 1)
  have ci : (middleShare (k + 1))⁻¹ * middleShare (k + 1) = 1 := Rat.inv_mul_cancel _ (by grind)
  have ni : (((k : Rat) + 1))⁻¹ * ((k : Rat) + 1) = 1 := Rat.inv_mul_cancel _ (by grind)
  -- stretch by λ = (2n + 1)/(n·cₙ), n = k + 1
  have lp : (0 : Rat) ≤ (2 * ((k : Rat) + 1) + 1) * (((k : Rat) + 1)⁻¹ * (middleShare (k + 1))⁻¹) := by
    have := Rat.inv_pos.mpr cp
    have := Rat.inv_pos.mpr (show (0 : Rat) < (k : Rat) + 1 by grind)
    exact Rat.le_of_lt (Rat.mul_pos (by grind) (Rat.mul_pos (by grind) (by grind)))
  have B := scale_le_scale_of_nonneg lp A
  have e1 := scale_ofRat_equal ((2 * ((k : Rat) + 1) + 1) * (((k : Rat) + 1)⁻¹ * (middleShare (k + 1))⁻¹))
    (oddShare (k + 1))
  have val : (2 * ((k : Rat) + 1) + 1) * (((k : Rat) + 1)⁻¹ * (middleShare (k + 1))⁻¹) * oddShare (k + 1) =
      wallisRatio (k + 1) := by
    apply eq_of_mul_eq_one (x := ((k + 1 : Nat) : Rat) * middleShare (k + 1) * middleShare (k + 1))
    · have o := oddShare_mul_middle (k + 1)
      push_cast at o ⊢
      generalize (middleShare (k + 1))⁻¹ = v at ci ⊢
      generalize ((k : Rat) + 1)⁻¹ = w at ni ⊢
      have e : ((k : Rat) + 1) * middleShare (k + 1) * middleShare (k + 1) *
          ((2 * ((k : Rat) + 1) + 1) * (w * v) * oddShare (k + 1)) =
          (w * ((k : Rat) + 1)) * (v * middleShare (k + 1)) *
            (oddShare (k + 1) * ((2 * ((k : Rat) + 1) + 1) * middleShare (k + 1))) := by grind
      rw [e, ni, ci, o]; grind
    · exact wallisRatio_mul_middle (k + 1) (by omega)
  have e2 : scale ((2 * ((k : Rat) + 1) + 1) * (((k : Rat) + 1)⁻¹ * (middleShare (k + 1))⁻¹))
      (scale (middleShare (k + 1) * (1 / 2)) pi) ≈ scale (1 + (2 * ((k : Rat) + 1))⁻¹) pi := by
    have hi : (2 * ((k : Rat) + 1))⁻¹ = ((k : Rat) + 1)⁻¹ * (1 / 2) := by
      rw [Rat.inv_mul_rev]; grind
    rw [hi]
    generalize (middleShare (k + 1))⁻¹ = v at ci ⊢
    generalize ((k : Rat) + 1)⁻¹ = w at ni ⊢
    bracket_ring_scaled
  have mono : 1 + (2 * ((k : Rat) + 1))⁻¹ ≤ 1 + ((k : Rat) + 1)⁻¹ := by
    have := ToInfinity.inv_le_inv_of_le (show (0 : Rat) < (k : Rat) + 1 by grind) (show (k : Rat) + 1 ≤ 2 * ((k : Rat) + 1) by grind)
    grind
  rw [val] at e1
  exact le_trans e1.2 (le_trans B (le_trans e2.1 (scale_le_scale_of_le pi_nonneg mono)))

/-! ## Stirling's constant through Wallis -/

/-- **e^(2C) = 2π through sine powers**: Wallis' squeeze π ≤ w(n) ≤ (1 + 1/(2n))·π, with n = k + 1, fed to the
    shared end of rung 4 (page 9.2.5.4.43). Equivalently C = log √(2π), so n! ≈ √(2πn)·(n/e)ⁿ. -/
theorem exp_of_twice_stirling_constant_equal_two_pi_through_sine_powers :
    expOfNumber (scale 2 stirlingConstant) ≈ scale 2 pi :=
  exp_of_twice_stirling_constant_equal_two_pi (fun k => k + 1) (fun _ => Nat.le_refl _) pi_le_wallisRatio wallisRatio_le

end Moves.Limits.WallisSinePowers
