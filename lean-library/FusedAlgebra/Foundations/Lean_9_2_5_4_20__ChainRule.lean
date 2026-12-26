import FusedAlgebra.Foundations.Lean_9_2_5_4_19__NumberCurveRules

/-!
# The chain rule, and e^(−u^q) as a curve (page 9.2.5.4.20)

Step 2 of the road to Γ at fractions (begun Dec 13, 2026). The chain rule on curves with
second-order antiderivatives (candidate move **yield close antiderivative along rising curve**), a number curve read
along a rising fraction curve (`NumberCurve.along`), e^(−u^q) for q = Q + 1 on [0, X] as a number curve, and the
first check ∫₀^X q u^(q−1) e^(−u^q) du = 1 − e^(−X^q). Core Lean only, no `sorry`.
-/

namespace Moves.Limits.ChainRule

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.Gamma CircleOp.E Moves

open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- g never falls on [a, b]. -/
def RisesOn (g : α → α) (a b : α) : Prop := ∀ x y, a ≤ x → x ≤ y → y ≤ b → g x ≤ g y

/-- g sends [a, b] into [A, B]. -/
def MapsInto (g : α → α) (a b A B : α) : Prop := ∀ t, a ≤ t → t ≤ b → A ≤ g t ∧ g t ≤ B

/-- A curve read along a rising curve keeps a slope bound: the product of the two. -/
theorem slopeBound_comp {f g : α → α} {a b A B Lf Lg : α} (hf : SlopeBound f A B Lf)
    (hg : SlopeBound g a b Lg) (hr : RisesOn g a b) (hm : MapsInto g a b A B) (hLf : 0 ≤ Lf) :
    SlopeBound (fun t => f (g t)) a b (Lf * Lg) := by
  intro x y hx hxy hy
  have gx := hm x hx (by constructive_linarith)
  have gy := hm y (by constructive_linarith) hy
  have r := hr x y hx hxy hy
  have sf := hf (g x) (g y) gx.1 r gy.2
  have sg := hg x y hx hxy hy
  have m := yield_product_monotone_in_one_input .weak .second sg.1 hLf
  simp only [ProductInput.withFactor, Strictness.bound] at m
  show f (g y) - f (g x) ≤ _ ∧ f (g x) - f (g y) ≤ _
  constructor <;> constructive_linarith

/-- **yield close antiderivative along rising curve** (candidate move, query level): the chain rule.
    Interface: takes F, f with CloseAntiderivative F f on [A, B], and g, g' with CloseAntiderivative g g' on [a, b],
    g rising on [a, b] and sending it into [A, B], with slope bound G, and |f| ≤ Bf on [A, B]; returns
    CloseAntiderivative (F ∘ g) ((f ∘ g) · g') on [a, b].
    Layman's: if F grows at rate f, and g grows at rate g', then F read along g grows at rate f (at g) times g'.
    Read backwards, it is substitution in an integral. Named "along", not "composition", because composition
    here means the root composition a ∘ₖ b.
    Formal: F(g y) − F(g x) − f(g x) g'(x)(y − x) = E_F(g x, g y) + f(g x) · E_g(x, y), with
    |E_F| ≤ M_F (g y − g x)² ≤ M_F G² (y − x)² and |f(g x) E_g| ≤ Bf M_g (y − x)². Familiar names: the chain rule;
    integration by substitution. Mathlib: `HasDerivAt.comp`, `intervalIntegral.integral_comp_mul_deriv`.
    Recipes (special cases kept here, not as moves of their own):
    - The reciprocal rule: outer curve F(u) = 1/u with rate f(u) = −1/u² on [1, B] (`close_reciprocal`, error at most
      (y − x)², and |f| ≤ 1 there), inner curve g rising with 1 ≤ g ≤ B. Then 1/g grows at rate −g'/g². The inner
      curve has to be rising, because this move asks it. Familiar terms: the reciprocal rule, the quotient rule
      (with a product); Mathlib `HasDerivAt.inv`. Used for the half-angle rate 2/(1 + s²) on page 9.2.5.4.45
      (`close_halfAngleRate`, g = 1 + s² on [0, 1]). Was the move yield close antiderivative of reciprocal. -/
theorem yield_close_antiderivative_along_rising_curve {F f g g' : α → α} {a b A B Bf G : α}
    (hF : CloseAntiderivative F f A B) (hg : CloseAntiderivative g g' a b)
    (hr : RisesOn g a b) (hm : MapsInto g a b A B) (hG : SlopeBound g a b G) (hBf : BoundedBy f A B Bf)
    (hG0 : 0 ≤ G) (hBf0 : 0 ≤ Bf) :
    CloseAntiderivative (fun t => F (g t)) (fun t => f (g t) * g' t) a b := by
  obtain ⟨MF, hMF, hF⟩ := hF
  obtain ⟨Mg, hMg, hg⟩ := hg
  have hGG := yield_product_keeps_sign_above_zero .weak hG0 hG0
  simp only [Strictness.aboveZero] at hGG
  refine ⟨MF * (G * G) + Bf * Mg, ?_, fun x y hx hxy hy => ?_⟩
  · have := yield_product_keeps_sign_above_zero .weak hMF hGG
    simp only [Strictness.aboveZero] at this
    have := yield_product_keeps_sign_above_zero .weak hBf0 hMg
    simp only [Strictness.aboveZero] at this
    constructive_linarith
  have gx := hm x hx (by constructive_linarith)
  have gy := hm y (by constructive_linarith) hy
  have r := hr x y hx hxy hy
  have eF := hF (g x) (g y) gx.1 r gy.2
  have eg := hg x y hx hxy hy
  have sg := hG x y hx hxy hy
  have hd : 0 ≤ y - x := by constructive_linarith
  have hdg : 0 ≤ g y - g x := by constructive_linarith
  have hGd := yield_product_keeps_sign_above_zero .weak hG0 hd
  simp only [Strictness.aboveZero] at hGd
  have s1 := yield_product_monotone_in_one_input .weak .first sg.1 hdg
  simp only [Strictness.bound, ProductInput.withFactor] at s1
  have s2 := yield_product_monotone_in_one_input .weak .second sg.1 hGd
  simp only [ProductInput.withFactor, Strictness.bound] at s1 s2
  have sq : (g y - g x) * (g y - g x) ≤ G * (y - x) * (G * (y - x)) := OrderedFieldFacts.le_trans s1 s2
  have t1 := yield_product_monotone_in_one_input .weak .second sq hMF
  simp only [ProductInput.withFactor, Strictness.bound] at t1
  have p := mul_within (hBf (g x) gx.1 gx.2) (v := g y - g x - g' x * (y - x)) (V := Mg * (y - x) * (y - x))
    ⟨by constructive_linarith, by constructive_linarith⟩
  have e1 : MF * (g y - g x) * (g y - g x) = MF * ((g y - g x) * (g y - g x)) := by constructive_linarith
  have e2 : MF * (G * (y - x) * (G * (y - x))) = MF * (G * G) * (y - x) * (y - x) := by constructive_linarith
  have e3 : Bf * (Mg * (y - x) * (y - x)) = Bf * Mg * (y - x) * (y - x) := by constructive_linarith
  have split : F (g y) - F (g x) - f (g x) * g' x * (y - x) =
      (F (g y) - F (g x) - f (g x) * (g y - g x)) + f (g x) * (g y - g x - g' x * (y - x)) := by constructive_linarith
  show F (g y) - F (g x) - f (g x) * g' x * (y - x) ≤ _ ∧ _ ≤ F (g y) - F (g x) - f (g x) * g' x * (y - x)
  rw [split]
  constructor <;> constructive_linarith

/-! ## Powers rise -/

theorem pow_rises (X : α) (n : Nat) : RisesOn (fun t => t ^ n) 0 X :=
  fun _ _ hx hxy _ => (pow_between hx hxy n).2

theorem pow_mapsInto {X : α} (n : Nat) : MapsInto (fun t => t ^ n) 0 X 0 (X ^ n) :=
  fun _ ht htX => pow_between ht htX n

end Moves.Limits.ChainRule

namespace Moves.Limits.NumberCurves.NumberCurve

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.ChainRule CircleOp.E Moves

open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **A number curve read along a rising fraction curve.** Layman's: the heights of c at the points g t.
    Formal: approx k t = c.approx k (g t), slope c.slope · G, the same gaps. -/
def along {A B : α} (c : NumberCurve A B) (g : α → α) {a b G : α} (hG : 0 ≤ G)
    (hg : SlopeBound g a b G) (hr : RisesOn g a b) (hm : MapsInto g a b A B) : NumberCurve a b where
  approx k t := c.approx k (g t)
  slope := c.slope * G
  slope_nonneg := yield_product_keeps_sign_above_zero .weak c.slope_nonneg hG
  approx_slope k := slopeBound_comp (c.approx_slope k) hg hr hm c.slope_nonneg
  gap := c.gap
  gap_half := c.gap_half
  close k m h t h1 h2 := c.close k m h (g t) (hm t h1 h2).1 (hm t h1 h2).2

theorem value_along {A B : α} (c : NumberCurve A B) (g : α → α) {a b G : α} (hG : 0 ≤ G)
    (hg : SlopeBound g a b G) (hr : RisesOn g a b) (hm : MapsInto g a b A B) (t : α) (ht : a ≤ t ∧ t ≤ b) :
    (c.along g hG hg hr hm).value t ht = c.value (g t) (hm t ht.1 ht.2) := rfl

end Moves.Limits.NumberCurves.NumberCurve

namespace Moves.Limits.ChainRule

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.NumberCurves Moves.Limits.Gamma CircleOp.E Moves

open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## e^(−u^q) on [0, X], q = Q + 1 -/

/-- **e^(−u^q) on [0, X]** for q = Q + 1, as a number curve: e^(−t) on [0, X^q] read along u ↦ u^q. -/
def expNegPowCurve (Q : Nat) (X : α) (hX : 0 ≤ X) : NumberCurve 0 X :=
  (expNegCurve (X ^ (Q + 1)) (OrderedFieldFacts.pow_nonneg hX)).along (fun u => u ^ (Q + 1))
    (powSlope_nonneg hX (Q + 1)) (slope_pow (Q + 1)) (pow_rises X (Q + 1)) (pow_mapsInto (Q + 1))

/-- Its heights are e^(−u^q). -/
theorem expNegPowCurve_value_equal_exp (Q : Nat) (X : α) (hX : 0 ≤ X) (u : α) (hu : 0 ≤ u ∧ u ≤ X) :
    (expNegPowCurve Q X hX).value u hu ≈ exp (-(u ^ (Q + 1))) :=
  expNegCurve_value_equal_exp (X ^ (Q + 1)) (OrderedFieldFacts.pow_nonneg hX) (u ^ (Q + 1)) (pow_mapsInto (Q + 1) u hu.1 hu.2)

/-- The constant curve c has slope 0. -/
theorem slope_const (c a b : α) : SlopeBound (fun _ => c) a b 0 := fun _ _ _ _ _ => by
  constructor <;> constructive_linarith

/-- q · u^(q − 1) on [0, X], q = Q + 1: its slope bound. -/
theorem slope_powRate (Q : Nat) {X : α} :
    SlopeBound (fun u => ((Q : α) + 1) * u ^ Q) 0 X (((Q : α) + 1) * powSlope X Q + X ^ Q * 0) :=
  slopeBound_mul (slope_const ((Q : α) + 1) 0 X) (slope_pow Q)
    (fun _ _ _ => by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := Q); constructor <;> constructive_linarith) (pow_boundedBy Q)

theorem powRate_boundedBy (Q : Nat) {X : α} (_hX : 0 ≤ X) :
    BoundedBy (fun u => ((Q : α) + 1) * u ^ Q) 0 X (((Q : α) + 1) * X ^ Q) := fun u hu huX => by
  have hq : (0 : α) ≤ (Q : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := Q); constructive_linarith
  have := pow_between hu huX Q
  have m := yield_product_monotone_in_one_input .weak .second this.2 hq
  simp only [Strictness.bound, ProductInput.withFactor] at m
  have z := yield_product_keeps_sign_above_zero .weak hq this.1
  simp only [Strictness.aboveZero] at z
  dsimp only; constructor <;> constructive_linarith

theorem powRate_slope_nonneg (Q : Nat) {X : α} (hX : 0 ≤ X) :
    0 ≤ ((Q : α) + 1) * powSlope X Q + X ^ Q * 0 := by
  have hq : (0 : α) ≤ (Q : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := Q); constructive_linarith
  have := yield_product_keeps_sign_above_zero .weak hq (powSlope_nonneg hX Q)
  simp only [Strictness.aboveZero] at this
  constructive_linarith

/-- **q u^(q−1) e^(−u^q) on [0, X]**, q = Q + 1, as a number curve. -/
def substCheckCurve (Q : Nat) (X : α) (hX : 0 ≤ X) : NumberCurve 0 X :=
  timesFraction (expNegPowCurve Q X hX) (fun u => ((Q : α) + 1) * u ^ Q)
    (((Q : α) + 1) * powSlope X Q + X ^ Q * 0) (((Q : α) + 1) * X ^ Q) (negSumBound (X ^ (Q + 1)))
    (powRate_slope_nonneg Q hX)
    (by have hq : (0 : α) ≤ (Q : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := Q); constructive_linarith
        exact yield_product_keeps_sign_above_zero .weak hq (OrderedFieldFacts.pow_nonneg hX))
    (negSumBound_nonneg (OrderedFieldFacts.pow_nonneg hX)) (slope_powRate Q) (powRate_boundedBy Q hX)
    (fun k u hu huX => expSum_neg_boundedBy (OrderedFieldFacts.pow_nonneg hX) _ (u ^ (Q + 1))
      (pow_between hu huX (Q + 1)).1 (pow_between hu huX (Q + 1)).2)

/-- The antiderivative of curve k, by the chain rule: −(partial sum of e^(−t)) at t = u^q. -/
theorem substCheck_close (Q : Nat) (X : α) (hX : 0 ≤ X) (k : Nat) :
    CloseAntiderivative (fun u => expNegAntiderivative (X ^ (Q + 1)) k (u ^ (Q + 1)))
      ((substCheckCurve Q X hX).approx k) 0 X := by
  have hXq := OrderedFieldFacts.pow_nonneg (n := Q + 1) hX
  have hF : CloseAntiderivative (expNegAntiderivative (X ^ (Q + 1)) k)
      ((expNegCurve (X ^ (Q + 1)) hXq).approx k) 0 (X ^ (Q + 1)) := expNegAntiderivative_close _ hXq k
  have h := yield_close_antiderivative_along_rising_curve hF (close_pow hX Q) (pow_rises X (Q + 1))
    (pow_mapsInto (Q + 1)) (slope_pow (Q + 1)) (expSum_neg_boundedBy hXq _) (powSlope_nonneg hX (Q + 1))
    (negSumBound_nonneg hXq)
  exact close_congr h (fun u _ _ => OrderedFieldFacts.mul_comm _ _)

/-- **∫₀^X q u^(q−1) e^(−u^q) du = 1 − e^(−X^q)**, q = Q + 1: the first check of the chain rule, against step 3's
    ∫₀^(X^q) e^(−t) dt = 1 − e^(−X^q). -/
theorem area_under_substitution_check (Q : Nat) (X : α) (hX : 0 ≤ X) :
    (substCheckCurve Q X hX).area hX ≈ sub (ofRat (1 : α)) (exp (-(X ^ (Q + 1)))) := by
  refine yield_area_equal_by_antiderivative (substCheckCurve Q X hX) hX
    (fun k u => expNegAntiderivative (X ^ (Q + 1)) k (u ^ (Q + 1))) (fun k => substCheck_close Q X hX k) _ ?_
  intro n
  obtain ⟨N0, hN0⟩ := expNegAntiderivative_ends_hold (X ^ (Q + 1)) n
  refine ⟨N0, fun k hk => ?_⟩
  have z : (0 : α) ^ (Q + 1) = 0 := by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.mul_zero]
  show (sub (ofRat (1 : α)) (exp (-(X ^ (Q + 1))))).Holds n
    (expNegAntiderivative (X ^ (Q + 1)) k (X ^ (Q + 1)) - expNegAntiderivative (X ^ (Q + 1)) k ((0 : α) ^ (Q + 1)))
  rw [z]; exact hN0 k hk

end Moves.Limits.ChainRule
