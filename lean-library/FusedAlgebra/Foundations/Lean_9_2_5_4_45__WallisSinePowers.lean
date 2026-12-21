import FusedAlgebra.Foundations.Lean_9_2_5_4_43__StirlingConstant
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution

/-!
# Rung 4 through Wallis: sine powers over a quarter turn (page 9.2.5.4.45)

Both routes to Stirling's constant were built and both are kept, each as the origin of its own move. This page is where the reciprocal rule
comes from. Stirling's constant itself is proved once, through Gamma (page 9.2.5.4.44, with page 9.2.5.4.43), so this
page stops at Wallis' integrals and does not prove the squeeze or the constant a second time.

The picture. Walk the quarter circle by the slope s of the half-angle ray, s from 0 to 1. The point on the circle is
(cos θ, sin θ) = ((1 − s²)/(1 + s²), 2s/(1 + s²)), a fraction for every fraction s (the rational parametrization of
the circle), and the angle grows at the rate 2/(1 + s²), twice the angle rate of page 9.2.5.4.35. So the area under
sinᵐ θ over the quarter turn is the area under (2s/(1 + s²))ᵐ · 2/(1 + s²) for s from 0 to 1: a fraction curve, with
no square root, no sine as a number and no real-number type.

Three facts about these areas Iₘ (from which Wallis' squeeze follows in a few lines; one proof per fact, so it is left to page 9.2.5.4.44):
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

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## The quarter circle walked by fractions -/

/-- **The rate of the angle along the half-angle slope**, 2/(1 + s²) (the angle doubles the half-angle). -/
def halfAngleRate (s : α) : α := 2 * angleRate s

/-- **The sine read from the half-angle slope**, 2s/(1 + s²). -/
def halfAngleSine (s : α) : α := s * halfAngleRate s

/-- **The cosine read from the half-angle slope**, (1 − s²)/(1 + s²) = 2/(1 + s²) − 1. -/
def halfAngleCosine (s : α) : α := halfAngleRate s - 1

/-- On [0, 1]: 1/2 ≤ 1/(1 + s²) ≤ 1. -/
theorem angleRate_between {s : α} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 / 2 ≤ angleRate s ∧ angleRate s ≤ 1 := by
  have e : angleRate s * (1 + s * s) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg s; constructive_linarith))
  have p : 0 < angleRate s := OrderedFieldFacts.inv_pos.mpr (by have := Moves.Missing.sq_nonneg s; constructive_linarith)
  have q := Moves.Missing.sq_nonneg s
  have ss : s * s ≤ 1 := by
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .first h1 h0
    simp only [ProductInput.withFactor] at this; constructive_linarith
  have m1 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt p) q
  have m2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .second ss (OrderedFieldFacts.le_of_lt p)
  simp only [ProductInput.withFactor] at m2
  constructor <;> constructive_linarith

/-- The circle: cos² + sin² = 1, read from the half-angle slope. -/
theorem halfAngle_circle (s : α) :
    halfAngleCosine s * halfAngleCosine s + halfAngleSine s * halfAngleSine s = 1 := by
  unfold halfAngleCosine halfAngleSine halfAngleRate
  have e : angleRate s * (1 + s * s) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg s; constructive_linarith))
  generalize angleRate s = a at e ⊢
  have : (2 * a - 1) * (2 * a - 1) + s * (2 * a) * (s * (2 * a)) = 4 * a * (a * (1 + s * s)) - 4 * a + 1 := by constructive_linarith
  rw [this, e]; constructive_linarith

/-- On [0, 1] the sine, the cosine and the rate stay in range: 0 ≤ sin ≤ 1, 0 ≤ cos ≤ 1, 1 ≤ rate ≤ 2. -/
theorem halfAngle_ranges {s : α} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (0 ≤ halfAngleSine s ∧ halfAngleSine s ≤ 1) ∧ (0 ≤ halfAngleCosine s ∧ halfAngleCosine s ≤ 1) ∧
    (1 ≤ halfAngleRate s ∧ halfAngleRate s ≤ 2) := by
  obtain ⟨l, u⟩ := angleRate_between h0 h1
  have e : angleRate s * (1 + s * s) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg s; constructive_linarith))
  unfold halfAngleSine halfAngleCosine halfAngleRate
  generalize angleRate s = a at l u e ⊢
  have d := Moves.Missing.sq_nonneg (1 - s)
  have ad : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ a by constructive_linarith) d
  have sa : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak h0 (show (0 : α) ≤ 2 * a by constructive_linarith)
  have k : s * (2 * a) = 1 - a * ((1 - s) * (1 - s)) := by
    have : a * ((1 - s) * (1 - s)) = a * (1 + s * s) - 2 * (s * a) := by constructive_linarith
    rw [this, e]; constructive_linarith
  refine ⟨⟨sa, ?_⟩, ⟨by constructive_linarith, by constructive_linarith⟩, ⟨by constructive_linarith, by constructive_linarith⟩⟩
  rw [k]; constructive_linarith

/-! ## How fast they move -/

/-- The angle rates at two points: 1/(1 + y²) − 1/(1 + x²) = −(y − x)(x + y)/((1 + x²)(1 + y²)). -/
theorem angleRate_sub (x y : α) :
    angleRate y - angleRate x = -(angleRate x * angleRate y * ((y - x) * (x + y))) := by
  have ex : angleRate x * (1 + x * x) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg x; constructive_linarith))
  have ey : angleRate y * (1 + y * y) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg y; constructive_linarith))
  generalize angleRate x = a at ex ⊢
  generalize angleRate y = b at ey ⊢
  have : -(a * b * ((y - x) * (x + y))) = b * (a * (1 + x * x)) - a * (b * (1 + y * y)) := by constructive_linarith
  rw [this, ex, ey]; constructive_linarith

/-- The sine at two points: y/(1 + y²) − x/(1 + x²) = (y − x)(1 − xy)/((1 + x²)(1 + y²)). -/
theorem sineHalf_sub (x y : α) :
    y * angleRate y - x * angleRate x = angleRate x * angleRate y * ((y - x) * (1 - x * y)) := by
  have ex : angleRate x * (1 + x * x) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg x; constructive_linarith))
  have ey : angleRate y * (1 + y * y) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg y; constructive_linarith))
  generalize angleRate x = a at ex ⊢
  generalize angleRate y = b at ey ⊢
  have : a * b * ((y - x) * (1 - x * y)) = y * b * (a * (1 + x * x)) - x * a * (b * (1 + y * y)) := by constructive_linarith
  rw [this, ex, ey]; constructive_linarith

theorem rates_product_between {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ angleRate x * angleRate y ∧ angleRate x * angleRate y ≤ 1 := by
  obtain ⟨lx, ux⟩ := angleRate_between hx (by constructive_linarith)
  obtain ⟨ly, uy⟩ := angleRate_between (by constructive_linarith) hy
  have m : _ ≤ _ := yield_product_monotone_in_one_input .weak .first uy (show (0 : α) ≤ angleRate x by constructive_linarith)
  simp only [ProductInput.withFactor] at m
  exact ⟨yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (by constructive_linarith), by constructive_linarith⟩

/-- 0 ≤ c ≤ 1 and |v| ≤ V give |c v| ≤ V. -/
theorem unit_mul_within {c v V : α} (hc : 0 ≤ c ∧ c ≤ 1) (hv : -V ≤ v ∧ v ≤ V) : -V ≤ c * v ∧ c * v ≤ V := by
  have := mul_within (U := 1) (u := c) ⟨by constructive_linarith, hc.2⟩ hv
  constructor <;> constructive_linarith


/-- The rate moves by at most 4 per unit of s on [0, 1]. -/
theorem halfAngleRate_slope : SlopeBound (halfAngleRate : α → α) 0 1 4 := by
  intro x y hx hxy hy
  have e := angleRate_sub x y
  have c := rates_product_between hx hxy hy
  have w := unit_mul_within c (v := (y - x) * (x + y)) (V := 2 * (y - x)) (by
    have m1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first (show x + y ≤ 2 by constructive_linarith) (show (0 : α) ≤ y - x by constructive_linarith)
    have m0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ y - x by constructive_linarith) (show (0 : α) ≤ x + y by constructive_linarith)
    simp only [ProductInput.withFactor] at m1; constructor <;> constructive_linarith)
  unfold halfAngleRate; constructor <;> constructive_linarith

/-- The sine moves by at most 2 per unit of s on [0, 1], and never falls. -/
theorem halfAngleSine_slope : SlopeBound (halfAngleSine : α → α) 0 1 2 := by
  intro x y hx hxy hy
  have e := sineHalf_sub x y
  have c := rates_product_between hx hxy hy
  have xy1 : x * y ≤ 1 := by
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .first hy hx
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second (show x ≤ 1 by constructive_linarith) (show (0 : α) ≤ 1 by constructive_linarith)
    simp only [ProductInput.withFactor] at *; constructive_linarith
  have xy0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hx (show (0 : α) ≤ y by constructive_linarith)
  have w := unit_mul_within c (v := (y - x) * (1 - x * y)) (V := y - x) (by
    have m1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first (show 1 - x * y ≤ 1 by constructive_linarith) (show (0 : α) ≤ y - x by constructive_linarith)
    have m0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ y - x by constructive_linarith) (show (0 : α) ≤ 1 - x * y by constructive_linarith)
    simp only [ProductInput.withFactor] at m1; constructor <;> constructive_linarith)
  unfold halfAngleSine halfAngleRate; constructor <;> constructive_linarith

theorem halfAngleSine_rises : RisesOn (halfAngleSine : α → α) 0 1 := by
  intro x y hx hxy hy
  have e := sineHalf_sub x y
  have c := rates_product_between hx hxy hy
  have xy1 : x * y ≤ 1 := by
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .first hy hx
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second (show x ≤ 1 by constructive_linarith) (show (0 : α) ≤ 1 by constructive_linarith)
    simp only [ProductInput.withFactor] at *; constructive_linarith
  have p : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak c.1
    (yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ y - x by constructive_linarith) (show (0 : α) ≤ 1 - x * y by constructive_linarith))
  unfold halfAngleSine halfAngleRate; constructive_linarith

/-! ## Their rates, to second order -/

/-- **yield close antiderivative of reciprocal** (candidate move, query level): the reciprocal rule.
    Plain words: if G grows at rate g and never drops below 1, then 1/G grows at rate −g/G².
    Formal: from CloseAntiderivative G g on [a, b], 1 ≤ G, |G| ≤ BG, |g| ≤ Bg and a slope bound L for G, returns
    CloseAntiderivative (1/G) (−g · (1/G)²). The error is (1/G(x))²·(1/G(y)) · (−G(x)·E_G + g(x)(y − x)(G(y) − G(x))),
    E_G the error for G, so at most (BG·M_G + Bg·L)(y − x)².
    Standard terms: the reciprocal rule, the quotient rule (calculus); Mathlib `HasDerivAt.inv`. -/
theorem yield_close_antiderivative_of_reciprocal {G g : α → α} {a b BG Bg L : α}
    (hG : CloseAntiderivative G g a b) (h1 : ∀ t, a ≤ t → t ≤ b → 1 ≤ G t) (hBG : BoundedBy G a b BG)
    (hBg : BoundedBy g a b Bg) (hL : SlopeBound G a b L) (hBG0 : 0 ≤ BG) (hBg0 : 0 ≤ Bg) (hL0 : 0 ≤ L) :
    CloseAntiderivative (fun t => (G t)⁻¹) (fun t => -(g t * ((G t)⁻¹ * (G t)⁻¹))) a b := by
  obtain ⟨M, hM, hG⟩ := hG
  refine ⟨BG * M + Bg * L, ?_, fun x y hx hxy hy => ?_⟩
  · have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hBG0 hM
    have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hBg0 hL0
    constructive_linarith
  have hd : 0 ≤ y - x := by constructive_linarith
  have gx1 := h1 x hx (by constructive_linarith)
  have gy1 := h1 y (by constructive_linarith) hy
  have px : (G x)⁻¹ * G x = 1 := OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
  have py : (G y)⁻¹ * G y = 1 := OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
  have ppos : 0 < (G x)⁻¹ := OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)
  have qpos : 0 < (G y)⁻¹ := OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)
  have ple : (G x)⁻¹ ≤ 1 := by
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second gx1 (OrderedFieldFacts.le_of_lt ppos)
    simp only [ProductInput.withFactor] at this; constructive_linarith
  have qle : (G y)⁻¹ ≤ 1 := by
    have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second gy1 (OrderedFieldFacts.le_of_lt qpos)
    simp only [ProductInput.withFactor] at this; constructive_linarith
  have eG := hG x y hx hxy hy
  -- the numerator
  have n1 := mul_within (hBG x hx (by constructive_linarith)) (v := G y - G x - g x * (y - x)) (V := M * (y - x) * (y - x))
    ⟨by constructive_linarith, by constructive_linarith⟩
  have sG := hL x y hx hxy hy
  have n2 := mul_within (hBg x hx (by constructive_linarith)) (v := G y - G x) (V := L * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩
  have q1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first n2.1 hd
  have q2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first n2.2 hd
  simp only [ProductInput.withFactor] at q1 q2
  -- the factor (1/G x)²(1/G y) lies in [0, 1]
  have cpp : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt ppos) (OrderedFieldFacts.le_of_lt ppos)
  have c1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first ple (OrderedFieldFacts.le_of_lt ppos)
  simp only [ProductInput.withFactor] at c1
  have cq : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak cpp (OrderedFieldFacts.le_of_lt qpos)
  have c2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first qle cpp
  simp only [ProductInput.withFactor] at c2
  have w := unit_mul_within (c := (G x)⁻¹ * (G x)⁻¹ * (G y)⁻¹)
    (v := -(G x) * (G y - G x - g x * (y - x)) + g x * (y - x) * (G y - G x))
    (V := (BG * M + Bg * L) * (y - x) * (y - x)) ⟨cq, by constructive_linarith⟩ (by constructor <;> constructive_linarith)
  show (G y)⁻¹ - (G x)⁻¹ - -(g x * ((G x)⁻¹ * (G x)⁻¹)) * (y - x) ≤ _ ∧
    _ ≤ (G y)⁻¹ - (G x)⁻¹ - -(g x * ((G x)⁻¹ * (G x)⁻¹)) * (y - x)
  generalize (G x)⁻¹ = p at px ppos w ⊢
  generalize (G y)⁻¹ = q at py qpos w ⊢
  have split : p * p * q * (-(G x) * (G y - G x - g x * (y - x)) + g x * (y - x) * (G y - G x)) =
      -p * (p * G x) * (q * G y) + q * (p * G x) * (p * G x) + p * p * g x * (y - x) * (q * G y) := by constructive_linarith
  rw [px, py] at split
  constructor <;> constructive_linarith

/-- 1 + s² grows at rate 2s, exactly to second order: the error is (y − x)². -/
theorem close_one_add_sq (a b : α) : CloseAntiderivative (fun t => 1 + t * t) (fun t => 2 * t) a b :=
  ⟨1, by constructive_linarith, fun x y _ _ _ => by
    have : 1 + y * y - (1 + x * x) - 2 * x * (y - x) = 1 * (y - x) * (y - x) := by constructive_linarith
    show 1 + y * y - (1 + x * x) - 2 * x * (y - x) ≤ 1 * (y - x) * (y - x) ∧
      -(1 * (y - x) * (y - x)) ≤ 1 + y * y - (1 + x * x) - 2 * x * (y - x)
    have q := Moves.Missing.sq_nonneg (y - x)
    rw [this]; constructor <;> constructive_linarith⟩

/-- **The rate's rate**: 2/(1 + s²) changes at the rate −sin · rate. -/
theorem close_halfAngleRate :
    CloseAntiderivative (halfAngleRate : α → α) (fun t => -(halfAngleSine t * halfAngleRate t)) 0 1 := by
  have r := yield_close_antiderivative_of_reciprocal (close_one_add_sq (0 : α) 1) (BG := 2) (Bg := 2) (L := 2)
    (fun t ht _ => by have := Moves.Missing.sq_nonneg t; constructive_linarith)
    (fun t ht ht1 => by
      have : _ ≤ _ := yield_product_monotone_in_one_input .weak .first ht1 ht
      have := Moves.Missing.sq_nonneg t; simp only [ProductInput.withFactor] at *; constructor <;> constructive_linarith)
    (fun t ht ht1 => by constructor <;> constructive_linarith)
    (fun x y hx hxy hy => by
      have m1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first (show x + y ≤ 2 by constructive_linarith) (show (0 : α) ≤ y - x by constructive_linarith)
      have m0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ y - x by constructive_linarith) (show (0 : α) ≤ x + y by constructive_linarith)
      simp only [ProductInput.withFactor] at m1
      have : 1 + y * y - (1 + x * x) = (y - x) * (x + y) := by constructive_linarith
      constructor <;> constructive_linarith)
    (by constructive_linarith) (by constructive_linarith) (by constructive_linarith)
  have s := close_scale 2 (by constructive_linarith) r
  refine close_congr (close_same_rise s (fun t => by unfold halfAngleRate angleRate; rfl)) (fun t _ _ => ?_)
  unfold halfAngleSine halfAngleRate angleRate; constructive_linarith

/-- **The sine's rate**: sin read from the half-angle slope changes at the rate cos · rate. -/
theorem close_halfAngleSine :
    CloseAntiderivative (halfAngleSine : α → α) (fun t => halfAngleCosine t * halfAngleRate t) 0 1 := by
  have p := yield_close_antiderivative_of_product (close_id (0 : α) 1) close_halfAngleRate (BF := 1) (Bf := 1) (BG := 2)
    (fun t ht ht1 => by constructor <;> constructive_linarith) (fun t _ _ => by constructor <;> constructive_linarith)
    (fun t ht ht1 => by have := halfAngle_ranges ht ht1; constructor <;> constructive_linarith) halfAngleRate_slope
    (by constructive_linarith) (by constructive_linarith) (by constructive_linarith) (by constructive_linarith)
  refine close_congr (close_same_rise p (fun t => by unfold halfAngleSine; rfl)) (fun t _ _ => ?_)
  have e : angleRate t * (1 + t * t) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by have := Moves.Missing.sq_nonneg t; constructive_linarith))
  unfold halfAngleCosine halfAngleSine halfAngleRate
  generalize angleRate t = a at e ⊢
  have : 1 * (2 * a) + t * -(t * (2 * a) * (2 * a)) = (2 * a - 1) * (2 * a) + 2 * a * (2 - 2 * (a * (1 + t * t))) := by
    constructive_linarith
  rw [this, e]; constructive_linarith

/-- **The cosine's rate**: cos read from the half-angle slope changes at the rate −sin · rate. -/
theorem close_halfAngleCosine :
    CloseAntiderivative (halfAngleCosine : α → α) (fun t => -(halfAngleSine t * halfAngleRate t)) 0 1 := by
  have c : CloseAntiderivative (fun _ => (-1 : α)) (fun _ => 0) 0 1 :=
    ⟨0, OrderedFieldFacts.le_refl, fun x y _ _ _ => by dsimp only; constructor <;> constructive_linarith⟩
  have p := close_add close_halfAngleRate c
  refine close_congr (close_same_rise p (fun t => by unfold halfAngleCosine; constructive_linarith)) (fun t _ _ => by constructive_linarith)

theorem halfAngleCosine_slope : SlopeBound (halfAngleCosine : α → α) 0 1 4 := by
  intro x y hx hxy hy
  have := halfAngleRate_slope x y hx hxy hy
  unfold halfAngleCosine; constructor <;> constructive_linarith

/-! ## Powers of the sine over the quarter turn -/

theorem unit_pow_between {t : α} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∀ m : Nat, 0 ≤ t ^ m ∧ t ^ m ≤ 1
  | 0 => by rw [OrderedFieldFacts.pow_zero]; constructor <;> constructive_linarith
  | m + 1 => by
    have ih := unit_pow_between h0 h1 m
    rw [OrderedFieldFacts.pow_succ]
    have m1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .second h1 ih.1
    simp only [ProductInput.withFactor] at m1
    exact ⟨yield_product_keeps_sign_above_zero .weak ih.1 h0, by constructive_linarith⟩


theorem sine_pow_between {s : α} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : Nat) :
    0 ≤ halfAngleSine s ^ m ∧ halfAngleSine s ^ m ≤ 1 :=
  unit_pow_between (halfAngle_ranges h0 h1).1.1 (halfAngle_ranges h0 h1).1.2 m

/-- **The curve for sinᵐ over the quarter turn**, read along the half-angle slope: (2s/(1 + s²))ᵐ · 2/(1 + s²). -/
def sinePowerCurve (m : Nat) (s : α) : α := halfAngleSine s ^ m * halfAngleRate s

/-- A slope bound for sinᵐ, one factor at a time. -/
def sinePowSlope : Nat → α
  | 0 => 0
  | m + 1 => 1 * 2 + 1 * sinePowSlope m

theorem sinePowSlope_nonneg : ∀ m, (0 : α) ≤ sinePowSlope m
  | 0 => OrderedFieldFacts.le_refl
  | m + 1 => by have : (0 : α) ≤ sinePowSlope m := sinePowSlope_nonneg m; simp only [sinePowSlope]; constructive_linarith

/-- A slope bound for the sinᵐ curve. -/
def curveSlope (m : Nat) : α := 1 * 4 + 2 * sinePowSlope m

theorem curveSlope_nonneg (m : Nat) : (0 : α) ≤ curveSlope m := by
  have := sinePowSlope_nonneg (α := α) m; unfold curveSlope; constructive_linarith


theorem slope_sine_pow : ∀ m, SlopeBound (fun s : α => halfAngleSine s ^ m) 0 1 (sinePowSlope m)
  | 0 => fun x y _ hxy _ => by simp only [OrderedFieldFacts.pow_zero, sinePowSlope]; constructor <;> constructive_linarith
  | m + 1 => by
    have h := slopeBound_mul (slope_sine_pow m) halfAngleSine_slope (Bf := 1) (Bg := 1)
      (fun t ht ht1 => by have := sine_pow_between ht ht1 m; constructor <;> constructive_linarith)
      (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).1; constructor <;> constructive_linarith)
    intro x y hx hxy hy
    have := h x y hx hxy hy
    simp only [OrderedFieldFacts.pow_succ, sinePowSlope] at this ⊢
    exact this

theorem slope_sinePowerCurve (m : Nat) : SlopeBound (sinePowerCurve m : α → α) 0 1 (curveSlope m) :=
  slopeBound_mul (slope_sine_pow m) halfAngleRate_slope (Bf := 1) (Bg := 2)
    (fun t ht ht1 => by have := sine_pow_between ht ht1 m; constructor <;> constructive_linarith)
    (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).2.2; constructor <;> constructive_linarith)

/-- **Iₘ, the area under sinᵐ over a quarter turn**, as the area under the sinᵐ curve for s from 0 to 1. -/
def sinePowerArea (m : Nat) : Bracket α :=
  areaUnder (sinePowerCurve m) 0 1 (curveSlope m) (by constructive_linarith) (curveSlope_nonneg m) (slope_sinePowerCurve m)

/-- Two curves equal at every point of [a, b] have the same area. -/
theorem area_congr_of_pointwise {f g : α → α} {a b Lf Lg : α} (hab : a ≤ b) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) (h : ∀ x, a ≤ x → x ≤ b → f x = g x) :
    areaUnder f a b Lf hab hLf hf ≈ areaUnder g a b Lg hab hLg hg :=
  ⟨yield_area_monotone_in_curve_of_fraction_curves hab hLf hLg hf hg (fun x h1 h2 => by rw [h x h1 h2]; exact OrderedFieldFacts.le_refl),
   yield_area_monotone_in_curve_of_fraction_curves hab hLg hLf hg hf (fun x h1 h2 => by rw [h x h1 h2]; exact OrderedFieldFacts.le_refl)⟩

/-- **I_{m+1} ≤ Iₘ**: the sine never passes 1, so each higher power sits under the one before. -/
theorem sinePowerArea_anti (m : Nat) : (sinePowerArea (m + 1) : Bracket α) ≤ sinePowerArea m :=
  yield_area_monotone_in_curve_of_fraction_curves (by constructive_linarith) (curveSlope_nonneg _) (curveSlope_nonneg _)
    (slope_sinePowerCurve _) (slope_sinePowerCurve _) (fun x hx hx1 => by
      have r := halfAngle_ranges hx hx1
      have p := sine_pow_between hx hx1 m
      have pr : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak p.1 (show (0 : α) ≤ halfAngleRate x by constructive_linarith)
      have mono : _ ≤ _ := yield_product_monotone_in_one_input .weak .first r.1.2 pr
      simp only [ProductInput.withFactor] at mono
      unfold sinePowerCurve; rw [OrderedFieldFacts.pow_succ]
      generalize halfAngleSine x ^ m = P at pr mono ⊢
      generalize halfAngleSine x = s at mono ⊢
      generalize halfAngleRate x = r at pr mono ⊢
      have : P * s * r = s * (P * r) := by constructive_linarith
      rw [this]; constructive_linarith)

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **I₀ = π/2**: a quarter turn of angle. -/
theorem sinePowerArea_zero : sinePowerArea 0 ≈ scale (1 / 2) (pi (α := α)) := by
  have e1 : sinePowerArea 0 ≈ areaUnder (fun x : α => 2 * angleRate x) 0 1 4 (by (first | decide | constructive_ring | constructive_linarith)) (by (first | decide | constructive_ring | constructive_linarith)) halfAngleRate_slope :=
    area_congr_of_pointwise _ _ _ _ _ (fun x _ _ => by
      unfold sinePowerCurve halfAngleRate; rw [OrderedFieldFacts.pow_zero]; constructive_linarith)
  have e2 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve 2 (show (0 : α) ≤ 1 by constructive_linarith)
    (show (0 : α) ≤ 1 by constructive_linarith) (show (0 : α) ≤ 4 by (first | decide | constructive_ring | constructive_linarith)) (angleRate_slope OrderedFieldFacts.le_refl) halfAngleRate_slope
  have e3 := scale_congr_of_nonneg (show (0 : α) ≤ 2 by (first | decide | constructive_ring | constructive_linarith)) angle_area_to_one_equal_quarter_pi
  refine equal_trans e1 (equal_trans e2 (equal_trans e3 ?_))
  bracket_ring

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **I₁ = 1**: the area under the sine over a quarter turn is the cosine's whole drop, from 1 to 0. -/
theorem sinePowerArea_one : sinePowerArea 1 ≈ ofRat (1 : α) := by
  have c := close_congr (close_neg close_halfAngleCosine) (g := (sinePowerCurve 1 : α → α)) (fun t _ _ => by
    unfold sinePowerCurve; rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero]; constructive_linarith)
  obtain ⟨M, hM, hF⟩ := c
  have A := yield_area_equal_by_antiderivative_of_fraction_curve (by constructive_linarith) (curveSlope_nonneg (α := α) 1)
    (slope_sinePowerCurve 1) _ hM hF
  refine equal_trans A ?_
  have : (fun t : α => -halfAngleCosine t) 1 - (fun t : α => -halfAngleCosine t) 0 = 1 := by
    dsimp only; unfold halfAngleCosine halfAngleRate angleRate
    rw [show (1 : α) + 1 * 1 = 2 by constructive_ring, show (1 : α) + 0 * 0 = 1 by constructive_ring]
    constructive_linarith
  rw [this]; exact equal_refl _

/-! ## The reduction: (m + 2)·I_{m+2} = (m + 1)·Iₘ -/

/-- A curve stretched by c, with |c| ≤ C, keeps a slope bound C·L. -/
theorem slopeBound_scale {f : α → α} {a b L C : α} (c : α) (hf : SlopeBound f a b L) (hc : -C ≤ c ∧ c ≤ C) :
    SlopeBound (fun x => c * f x) a b (C * L) := by
  intro x y hx hxy hy
  have sf := hf x y hx hxy hy
  have w := mul_within hc (v := f y - f x) (V := L * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩
  have e1 : c * f y - c * f x = c * (f y - f x) := by constructive_ring
  have e2 : C * (L * (y - x)) = C * L * (y - x) := by constructive_ring
  show c * f y - c * f x ≤ _ ∧ c * f x - c * f y ≤ _
  constructor <;> constructive_linarith

/-- Two curves added keep the sum of their slope bounds. -/
theorem slopeBound_add {f g : α → α} {a b Lf Lg : α} (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg) :
    SlopeBound (fun x => f x + g x) a b (Lf + Lg) := by
  intro x y hx hxy hy
  have sf := hf x y hx hxy hy
  have sg := hg x y hx hxy hy
  show f y + g y - (f x + g x) ≤ _ ∧ f x + g x - (f y + g y) ≤ _
  constructor <;> constructive_linarith


/-- sin^{n+1} along the half-angle slope rises at the rate (n + 1)·sinⁿ·cos·rate (the chain rule). -/
theorem close_sine_pow (n : Nat) :
    CloseAntiderivative (fun t : α => halfAngleSine t ^ (n + 1))
      (fun t => ((n : α) + 1) * halfAngleSine t ^ n * (halfAngleCosine t * halfAngleRate t)) 0 1 := by
  have hn : (0 : α) ≤ (n : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith
  exact yield_close_antiderivative_along_rising_curve (close_pow (X := 1) (by constructive_linarith) n) close_halfAngleSine
    halfAngleSine_rises (fun t ht ht1 => (halfAngle_ranges ht ht1).1) halfAngleSine_slope
    (Bf := (n : α) + 1) (fun t ht ht1 => by
      have p := unit_pow_between ht ht1 n
      have m : _ ≤ _ := yield_product_monotone_in_one_input .weak .second p.2 hn
      have m0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hn p.1
      simp only [ProductInput.withFactor] at m
      dsimp only; constructor <;> constructive_linarith) (by constructive_linarith) hn

/-- The curve whose area is (m + 1)·Iₘ − (m + 2)·I_{m+2}. -/
def reductionCurve (m : Nat) (t : α) : α :=
  ((m : α) + 1) * sinePowerCurve m t + (-((m : α) + 2)) * sinePowerCurve (m + 2) t

/-- **sin^{m+1}·cos rises at the rate (m + 1)·sinᵐ − (m + 2)·sin^{m+2}** (times the angle's rate), using
    cos² = 1 − sin². -/
theorem close_sine_pow_cos (m : Nat) :
    CloseAntiderivative (fun t : α => halfAngleSine t ^ (m + 1) * halfAngleCosine t) (reductionCurve m) 0 1 := by
  have hm : (0 : α) ≤ (m : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := m); constructive_linarith
  have p := yield_close_antiderivative_of_product (close_sine_pow m) close_halfAngleCosine
    (BF := 1) (Bf := ((m : α) + 1) * 2) (BG := 1) (L := 4)
    (fun t ht ht1 => by have := sine_pow_between ht ht1 (m + 1); constructor <;> constructive_linarith)
    (fun t ht ht1 => by
      have r := halfAngle_ranges ht ht1
      have q := sine_pow_between ht ht1 m
      have kr0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak r.2.1.1 (show (0 : α) ≤ halfAngleRate t by constructive_linarith)
      have kr2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first r.2.1.2 (show (0 : α) ≤ halfAngleRate t by constructive_linarith)
      simp only [ProductInput.withFactor] at kr2
      have qk0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak q.1 kr0
      have qk : _ ≤ _ := yield_product_monotone_in_one_input .weak .first q.2 kr0
      simp only [ProductInput.withFactor] at qk
      have a0 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak hm qk0
      have a2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .second (show halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t) ≤ 2 by constructive_linarith) hm
      simp only [ProductInput.withFactor] at a2
      have e : ((m : α) + 1) * halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t) =
          ((m : α) + 1) * (halfAngleSine t ^ m * (halfAngleCosine t * halfAngleRate t)) := by constructive_linarith
      show -(((m : α) + 1) * 2) ≤ _ ∧ _ ≤ ((m : α) + 1) * 2
      rw [e]; constructor <;> constructive_linarith)
    (fun t ht ht1 => by have := (halfAngle_ranges ht ht1).2.1; constructor <;> constructive_linarith) halfAngleCosine_slope
    (by constructive_linarith) (by constructive_linarith) (by constructive_linarith) (by constructive_linarith)
  refine close_congr p (fun t _ _ => ?_)
  have circ := halfAngle_circle t
  unfold reductionCurve sinePowerCurve
  rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
  generalize halfAngleSine t ^ m = P
  generalize halfAngleSine t = s at circ ⊢
  generalize halfAngleCosine t = k at circ ⊢
  generalize halfAngleRate t = r
  have e : ((m : α) + 1) * P * (k * r) * k = ((m : α) + 1) * P * r * (k * k) := by constructive_linarith
  have kk : k * k = 1 - s * s := by constructive_linarith
  rw [kk] at e
  constructive_linarith

/-- **The reduction** (candidate move setting, query level): (m + 1)·Iₘ − (m + 2)·I_{m+2} = 0, the area under the
    rate of sin^{m+1}·cos, which is 0 at both ends of the quarter turn.
    Familiar name: the reduction formula for Wallis' integrals, ∫ sinⁿ = (n − 1)/n · ∫ sinⁿ⁻², by parts.
    Mathlib: `integral_sin_pow`. -/
theorem sine_power_reduction (m : Nat) :
    add (scale ((m : α) + 1) (sinePowerArea m)) (scale (-((m : α) + 2)) (sinePowerArea (m + 2))) ≈ ofRat (0 : α) := by
  have hm := OrderedFieldFacts.natCast_nonneg (α := α) (a := m)
  have hf := slopeBound_scale ((m : α) + 1) (slope_sinePowerCurve m) (C := (m : α) + 1) ⟨by constructive_linarith, by constructive_linarith⟩
  have hg := slopeBound_scale (-((m : α) + 2)) (slope_sinePowerCurve (m + 2)) (C := (m : α) + 2) ⟨by constructive_linarith, by constructive_linarith⟩
  have c1 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ (m : α) + 1 by constructive_linarith) (curveSlope_nonneg m)
  have c2 : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ (m : α) + 2 by constructive_linarith) (curveSlope_nonneg (m + 2))
  have hs := slopeBound_add hf hg
  have S := yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves (by constructive_linarith) c1 c2 (by constructive_linarith) hf hg hs
  have A1 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve ((m : α) + 1) (by constructive_linarith)
    (curveSlope_nonneg m) c1 (slope_sinePowerCurve m) hf
  have A2 := yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve (-((m : α) + 2)) (by constructive_linarith)
    (curveSlope_nonneg (m + 2)) c2 (slope_sinePowerCurve (m + 2)) hg
  obtain ⟨M, hM, hF⟩ := close_sine_pow_cos (α := α) m
  have F := yield_area_equal_by_antiderivative_of_fraction_curve (by constructive_linarith) (by constructive_linarith) hs _ hM hF
  have ends : (fun t : α => halfAngleSine t ^ (m + 1) * halfAngleCosine t) 1 -
      (fun t : α => halfAngleSine t ^ (m + 1) * halfAngleCosine t) 0 = 0 := by
    have k1 : halfAngleCosine (1 : α) = 0 := by
      unfold halfAngleCosine halfAngleRate angleRate
      rw [show (1 : α) + 1 * 1 = 2 by constructive_ring]; constructive_linarith
    have s0 : halfAngleSine (0 : α) = 0 := by unfold halfAngleSine; constructive_ring
    show halfAngleSine (1 : α) ^ (m + 1) * halfAngleCosine 1 - halfAngleSine (0 : α) ^ (m + 1) * halfAngleCosine 0 = 0
    rw [k1, s0, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]; constructive_ring
  rw [ends] at F
  exact equal_trans (add_congr (equal_symm A1) (equal_symm A2)) (equal_trans (equal_symm S) F)

/-- The reduction solved: I_{m+2} = (m + 1)/(m + 2) · Iₘ. -/
theorem sinePowerArea_step (m : Nat) :
    sinePowerArea (m + 2) ≈ scale (((m : α) + 1) * ((m : α) + 2)⁻¹) (sinePowerArea m) := by
  have hm := OrderedFieldFacts.natCast_nonneg (α := α) (a := m)
  have inv : ((m : α) + 2)⁻¹ * ((m : α) + 2) = 1 :=
    OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have R := sine_power_reduction (α := α) m
  have e : sinePowerArea (m + 2) ≈ sub (scale (((m : α) + 1) * ((m : α) + 2)⁻¹) (sinePowerArea m))
      (scale (((m : α) + 2)⁻¹) (add (scale ((m : α) + 1) (sinePowerArea m))
        (scale (-((m : α) + 2)) (sinePowerArea (m + 2))))) := by
    generalize ((m : α) + 2)⁻¹ = u at inv ⊢
    apply equal_of_points; intro n
    refine ⟨_, _, by holds_chain, by holds_chain, ?_⟩
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-(sinePowerArea (m + 2)).lo n) inv (by constructive_ring)
  refine equal_trans e (equal_trans (sub_congr (equal_refl _) (scale_congr_of_nonneg
    (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr (show (0 : α) < (m : α) + 2 by constructive_linarith))) R)) ?_)
  bracket_ring

/-! ## The even and odd areas in closed form -/

/-- The odd areas' values, one step at a time: o₀ = 1, o_{n+1} = oₙ·(2n + 2)/(2n + 3). -/
def oddShare : Nat → α
  | 0 => 1
  | n + 1 => oddShare n * ((2 * (n : α) + 2) * (2 * (n : α) + 3)⁻¹)

theorem two_n_cast (n : Nat) : ((2 * n : Nat) : α) = 2 * (n : α) := by
  simp only [OrderedFieldFacts.natCast_mul, Moves.Limits.StirlingStep.natCast_ofNat]

theorem two_n_one_cast (n : Nat) : ((2 * n + 1 : Nat) : α) = 2 * (n : α) + 1 := by
  simp only [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul, Moves.Limits.StirlingStep.natCast_ofNat]


end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **I_{2n} = cₙ · π/2.** -/
theorem sinePowerArea_even : ∀ n : Nat, sinePowerArea (2 * n) ≈ scale (middleShare n * (1 / 2)) (pi (α := α))
  | 0 => equal_trans sinePowerArea_zero (by simp only [middleShare]; bracket_ring)
  | n + 1 => by
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    rw [show 2 * (n + 1) = 2 * n + 2 by constructive_linarith]
    have st := sinePowerArea_step (α := α) (2 * n)
    rw [two_n_cast] at st
    refine equal_trans st (equal_trans (scale_congr_of_nonneg ?_ (sinePowerArea_even n)) ?_)
    · have := OrderedFieldFacts.inv_pos.mpr (show (0 : α) < 2 * (n : α) + 2 by constructive_linarith)
      exact OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (by constructive_linarith) this)
    · simp only [middleShare]; bracket_ring

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **I_{2n+1} = oₙ.** -/
theorem sinePowerArea_odd : ∀ n : Nat, (sinePowerArea (2 * n + 1) : Bracket α) ≈ ofRat (oddShare n)
  | 0 => sinePowerArea_one
  | n + 1 => by
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by constructive_linarith]
    have st := sinePowerArea_step (α := α) (2 * n + 1)
    rw [two_n_one_cast] at st
    refine equal_trans st (equal_trans (scale_congr_of_nonneg ?_ (sinePowerArea_odd n)) ?_)
    · have := OrderedFieldFacts.inv_pos.mpr (show (0 : α) < 2 * (n : α) + 1 + 2 by constructive_linarith)
      exact OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (by constructive_linarith) this)
    · refine equal_trans (scale_ofRat_equal _ _) ?_
      simp only [oddShare]
      have : (2 * (n : α) + 1 + 1) * (2 * (n : α) + 1 + 2)⁻¹ * oddShare n =
          oddShare n * ((2 * (n : α) + 2) * (2 * (n : α) + 3)⁻¹) := by
        rw [show 2 * (n : α) + 1 + 2 = 2 * (n : α) + 3 by constructive_linarith]; constructive_linarith
      rw [this]; exact equal_refl _

/-- oₙ·(2n + 1)·cₙ = 1: the odd and even areas are tied (I_{2n+1}·I_{2n} = π/(2(2n + 1))). -/
theorem oddShare_mul_middle : ∀ n : Nat, oddShare n * ((2 * (n : α) + 1) * middleShare n) = 1
  | 0 => by
    show (1 : α) * ((2 * ((0 : Nat) : α) + 1) * 1) = 1
    rw [Semiring.natCast_zero]; constructive_ring
  | n + 1 => by
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    have ih : oddShare n * ((2 * (n : α) + 1) * middleShare n) = 1 := oddShare_mul_middle n
    have u : (2 * (n : α) + 3)⁻¹ * (2 * (n : α) + 3) = 1 :=
      OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have st := middleShare_succ_mul (α := α) n
    have e : oddShare (n + 1) * ((2 * ((n + 1 : Nat) : α) + 1) * middleShare (n + 1)) =
        oddShare n * ((2 * (n : α) + 3)⁻¹ * (2 * (n : α) + 3)) * ((2 * (n : α) + 2) * middleShare (n + 1)) := by
      simp only [oddShare]; rw [Semiring.natCast_succ]; constructive_ring
    rw [e, u, st]; constructive_linarith


end Generic

end Moves.Limits.WallisSinePowers
