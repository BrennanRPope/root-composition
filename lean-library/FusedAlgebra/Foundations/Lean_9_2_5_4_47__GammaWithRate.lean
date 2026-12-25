import FusedAlgebra.Foundations.Lean_9_2_5_4_39__GammaHalfSquare

/-!
# Γ with a rate: the area under t^(s−1)·e^(−ct) is c^(−s)·Γ(s) (page 9.2.5.4.47)

Rung 6 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md) is the Beta function, B(a, b) = Γ(a)Γ(b)/Γ(a + b),
by swapping the order of a double area, the way Γ(1/2)² = π was proved (page 9.2.5.4.39). Its first stage is this
page: the inner areas of that double area are Γ's area with a rate c, and they come out as c^(−s)·Γ(s).

Picture: the curve u^(s−1)·e^(−u) squeezed sideways by c, so that it reads t^(s−1)·e^(−ct) at t = u/c. Squeezing
the ruler by c shrinks every box's width by c; reading the height at ct instead of t multiplies it by c^(s−1).
Together the area shrinks by c^s.

Three general facts, each a setting of a move already in the language, and one result:
- **A number comes out of an area** (`yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling`): K times a
  rising-times-falling height has K times its area, for any number K ≥ 0 (a setting of yield equal area of scaled
  curve and scaled area, page 9.2.5.4.19).
- **Stretching the ruler by c** (`yield_equal_area_by_substitution_of_rising_falling_linear_map`): the area of a height
  on [ca, cb] is c times the area of the same height read at cu on [a, b] (a setting of yield equal area by
  substitution, page 9.2.5.4.36). The grid sums match box for box, so no estimate is needed.
- **A number comes out of an area to infinity** (`yield_equal_area_of_scaled_curve_and_scaled_area_of_outward_areas`).
- **Γ with a rate** (`gamma_with_rate_equal_scaled_gamma`): for every number s > 0 and fraction c > 0, the area under
  t^(s−1)·e^(−ct) from 0 out to infinity is c^(−s)·Γ(s).

Known math: ∫₀^∞ t^(s−1) e^(−ct) dt = c^(−s) Γ(s), by the substitution u = ct. Ours: on brackets of fractions in core
Lean, one proof for every s > 0 and every c > 0, no cases.
-/

namespace Moves.Limits.GammaWithRate

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.AreaBySubstitution Moves.Limits.NegativePowers Moves.Limits.SwapOrder Moves.Limits.ExpOfLog
open CircleOp.E Moves
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## Small pieces -/

theorem gridSum_mul_left {a b : α} (c : α) (h : α → α → α) (n : Nat) :
    gridSum a b (fun x y => c * h x y) n = c * gridSum a b h n := by
  unfold gridSum; rw [← rsum_mul]; apply rsum_congr; intro k _; dsimp only; constructive_ring

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- An ε shared out against a bound H ≥ 0: ε/(2(H + 1)) is above 0 and H times it is at most ε/2. -/
theorem share_against {H ε : α} (hH : 0 ≤ H) (hε : 0 < ε) :
    0 < ε * (2 * (H + 1))⁻¹ ∧ H * (ε * (2 * (H + 1))⁻¹) ≤ ε / 2 := by
  have hd : 0 < 2 * (H + 1) := by constructive_linarith
  have i : (2 * (H + 1)) * (2 * (H + 1))⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hd)
  have p : 0 < ε * (2 * (H + 1))⁻¹ := OrderedFieldFacts.mul_pos hε (OrderedFieldFacts.inv_pos_of_pos hd)
  refine ⟨p, ?_⟩
  have e : (H + 1) * (ε * (2 * (H + 1))⁻¹) = ε / 2 := by
    have k : ε / 2 * ((2 * (H + 1)) * (2 * (H + 1))⁻¹) = ε / 2 * 1 := by rw [i]
    constructive_linarith
  constructive_linarith

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- K times x, x below Y plus t: K·x is below K·Y plus (K's first upper cut)·t. -/
theorem mul_le_add_of_le_add {K X Y : Bracket α} {t : α} (hK : ofRat (0 : α) ≤ K) (ht : 0 ≤ t) (h : X ≤ add Y (ofRat t)) :
    mul K X ≤ add (mul K Y) (ofRat (K.hi 0 * t)) :=
  le_trans (mul_le_mul_left_of_nonneg hK h) (le_trans (mul_add K Y (ofRat t)).1
    (add_le_add (le_refl _) (le_trans (bracket_mul_le_mul_of_nonneg hK (fun _ => ht)
      (RisingFalling.le_ofRat_hi K 0) (le_refl _)) (mul_ofRat _ _).1)))

/-! ## A number comes out of an area -/

end GenericNumber2
section ScaledCurve
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable {a b : α} (K : Bracket α) (hK : ofRat (0 : α) ≤ K) (R : RisingFalling a b)

theorem height_nonneg (t : α) (ht : a ≤ t ∧ t ≤ b) : ofRat (0 : α) ≤ R.height t ht :=
  zero_le_mul (R.rising_nonneg t ht) (R.falling_nonneg t ht)

/-- **K times a rising-times-falling height**, with floors max(K's lower cut, 0) times R's floors and ceilings K's
    upper cut times R's ceilings. -/
def scaledHeights : BoxHeights a b where
  le := R.le
  height t ht := mul K (R.height t ht)
  floor m x y := max (K.lo m) 0 * R.floor m x y
  ceiling m x y := K.hi m * R.ceiling m x y
  floor_ok m x y hx hxy hy t ht h1 h2 :=
    le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => OrderedFieldFacts.le_max_right _ _)
      (fun _ => RisingFallingPrecision.floor_nonneg R m x y) (RisingFalling.ofRat_max_lo_le K hK m)
      (R.floor_ok m x y hx hxy hy t ht h1 h2))
  ceiling_ok m x y hx hxy hy t ht h1 h2 :=
    le_trans (bracket_mul_le_mul_of_nonneg hK (height_nonneg R t ht) (RisingFalling.le_ofRat_hi K m)
      (R.ceiling_ok m x y hx hxy hy t ht h1 h2)) (mul_ofRat _ _).1
  closes ε hε := by
    have H0 : 0 ≤ K.hi 0 := hK 0
    have C0 : 0 ≤ gridSum a b (R.ceiling 0) 0 :=
      OrderedFieldFacts.le_trans (gridSum_nonneg_of R.le _ 0 (RisingFallingPrecision.floor_nonneg R 0))
        (R.toBoxHeights.grid_floor_le_grid_ceiling 0 0 0 0)
    obtain ⟨δp, δH⟩ := share_against H0 hε
    obtain ⟨ηp, ηC⟩ := share_against C0 hε
    obtain ⟨N, hN⟩ := R.closes _ δp
    obtain ⟨NK, hNK⟩ := width_eventually K ηp
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m1, hm1⟩ := hN n hn
    refine ⟨max m1 NK, ?_⟩
    have g := RisingFallingPrecision.grid_gap_anti R (Nat.le_max_left m1 NK) n
    have w := hNK (max m1 NK) (Nat.le_max_right _ _)
    rw [gridSum_mul_left, gridSum_mul_left]
    have F0 := gridSum_nonneg_of R.le (R.floor (max m1 NK)) n (RisingFallingPrecision.floor_nonneg R _)
    have FC := R.toBoxHeights.grid_floor_le_grid_ceiling n (max m1 NK) 0 0
    have FC' : gridSum a b (R.floor (max m1 NK)) n ≤ gridSum a b (R.ceiling 0) 0 := FC
    have FL := R.toBoxHeights.grid_floor_le_grid_ceiling n (max m1 NK) n (max m1 NK)
    have FL' : gridSum a b (R.floor (max m1 NK)) n ≤ gridSum a b (R.ceiling (max m1 NK)) n := FL
    have hh : K.hi (max m1 NK) ≤ K.hi 0 := hi_anti K (Nat.zero_le _)
    have hh0 : 0 ≤ K.hi (max m1 NK) := hK _
    have hl := K.lo_le_hi (max m1 NK)
    have ml := OrderedFieldFacts.le_max_right (K.lo (max m1 NK)) 0
    have ml' := OrderedFieldFacts.le_max_left (K.lo (max m1 NK)) 0
    have mh := OrderedFieldFacts.max_le hl hh0
    have p1 := mul_le_mul_of_nonneg hh0 hh (show 0 ≤ gridSum a b (R.ceiling (max m1 NK)) n -
      gridSum a b (R.floor (max m1 NK)) n by constructive_linarith) (show _ ≤ ε * (2 * (K.hi 0 + 1))⁻¹ by constructive_linarith)
    have p2 := mul_le_mul_of_nonneg (show 0 ≤ K.hi (max m1 NK) - max (K.lo (max m1 NK)) 0 by constructive_linarith)
      (show K.hi (max m1 NK) - max (K.lo (max m1 NK)) 0 ≤ ε * (2 * (gridSum a b (R.ceiling 0) 0 + 1))⁻¹ by constructive_linarith)
      F0 FC'
    have p3 : (K.hi (max m1 NK) - max (K.lo (max m1 NK)) 0) * gridSum a b (R.floor (max m1 NK)) n ≤
        ε * (2 * (gridSum a b (R.ceiling 0) 0 + 1))⁻¹ * gridSum a b (R.ceiling 0) 0 := p2
    constructive_linarith

/-- **The rising-falling setting of yield equal area of scaled curve and scaled area** (the move is on page
    9.2.5.4.19; this setting takes a number K, not only a fraction).

    Layman's: multiply a rising-times-falling height by a number K at or above 0 and its area is multiplied by K.
    Every floor sum of the new height is max(K's lower cut, 0) times a floor sum of the old one, and every ceiling sum
    K's upper cut times a ceiling sum, so the two areas are squeezed by the same cuts.

    Formal: for K ≥ 0 and a rising-times-falling height R on [a, b], the box area of t ↦ K·R(t) (`scaledHeights`)
    ≈ K · (R's box area). Familiar name: constants come out of the integral, ∫ K f = K ∫ f.
    Mathlib: `MeasureTheory.integral_mul_left`. -/
theorem yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling :
    (scaledHeights K hK R).area ≈ mul K R.toBoxHeights.area := by
  apply BoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have F0 := gridSum_nonneg_of R.le (R.floor m) n (RisingFallingPrecision.floor_nonneg R m)
  have G := grid_sums_around_area R n m
  constructor
  · show ofRat (gridSum a b (fun x y => max (K.lo m) 0 * R.floor m x y) n) ≤ _
    rw [gridSum_mul_left]
    exact le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => OrderedFieldFacts.le_max_right _ _)
      (fun _ => F0) (RisingFalling.ofRat_max_lo_le K hK m) G.1)
  · show _ ≤ ofRat (gridSum a b (fun x y => K.hi m * R.ceiling m x y) n)
    rw [gridSum_mul_left]
    exact le_trans (bracket_mul_le_mul_of_nonneg hK (rising_falling_area_nonneg R) (RisingFalling.le_ofRat_hi K m) G.2)
      (mul_ofRat _ _).1

end ScaledCurve

/-! ## Stretching the ruler by c -/

section LinearIn
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽]

theorem linear_in {α β c : 𝔽} (hc : 0 < c) {u : 𝔽} (hu : α ≤ u ∧ u ≤ β) : c * α ≤ c * u ∧ c * u ≤ c * β :=
  ⟨OrderedFieldFacts.mul_le_mul_of_nonneg_left hu.1 (OrderedFieldFacts.le_of_lt hc),
    OrderedFieldFacts.mul_le_mul_of_nonneg_left hu.2 (OrderedFieldFacts.le_of_lt hc)⟩

end LinearIn

section LinearMap
open Lean.Grind
variable {𝔽 : Type} [Field 𝔽] [LE 𝔽] [LT 𝔽] [Std.IsLinearOrder 𝔽] [Std.LawfulOrderLT 𝔽] [OrderedRing 𝔽]
  [DecidableLE 𝔽] [OrderedFieldFacts.WholeNumbersUnbounded 𝔽]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable {α β c : 𝔽} (hc : 0 < c) (hαβ : α ≤ β) (T : RisingFalling (c * α) (c * β))

/-- **The height pulled back along t = c·u**: rising part R(cu), falling part F(cu), on [α, β]. -/
def linearPullback : RisingFalling α β where
  le := hαβ
  rising u hu := T.rising (c * u) (linear_in hc hu)
  falling u hu := T.falling (c * u) (linear_in hc hu)
  rising_nonneg _ _ := T.rising_nonneg _ _
  falling_nonneg _ _ := T.falling_nonneg _ _
  rises _ _ _ _ hxy := T.rises _ _ _ _ (OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy (OrderedFieldFacts.le_of_lt hc))
  falls _ _ _ _ hxy := T.falls _ _ _ _ (OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy (OrderedFieldFacts.le_of_lt hc))

theorem boxPoint_scale (a b c : 𝔽) (n k : Nat) : boxPoint (c * a) (c * b) n k = c * boxPoint a b n k := by
  simp only [boxPoint]; rw [boxWidth_scale]; constructive_linarith

/-- On the stretched grid every floor box is c times as wide and just as high. -/
theorem floor_sum_scale (m n : Nat) :
    gridSum (c * α) (c * β) (T.floor m) n = c * gridSum α β ((linearPullback hc hαβ T).floor m) n := by
  unfold gridSum; rw [← rsum_mul]; apply rsum_congr; intro k hk
  have hx := boxPoint_in hαβ n (show k ≤ boxCount n by constructive_linarith)
  have hy := boxPoint_in hαβ n (show k + 1 ≤ boxCount n by constructive_linarith)
  rw [boxPoint_scale, boxPoint_scale, boxWidth_scale]
  unfold RisingFalling.floor
  rw [loAt_of hx, loAt_of hy, loAt_of (linear_in hc hx), loAt_of (linear_in hc hy)]
  simp only [linearPullback]
  constructive_linarith

/-- On the stretched grid every ceiling box is c times as wide and just as high. -/
theorem ceiling_sum_scale (m n : Nat) :
    gridSum (c * α) (c * β) (T.ceiling m) n = c * gridSum α β ((linearPullback hc hαβ T).ceiling m) n := by
  unfold gridSum; rw [← rsum_mul]; apply rsum_congr; intro k hk
  have hx := boxPoint_in hαβ n (show k ≤ boxCount n by constructive_linarith)
  have hy := boxPoint_in hαβ n (show k + 1 ≤ boxCount n by constructive_linarith)
  rw [boxPoint_scale, boxPoint_scale, boxWidth_scale]
  unfold RisingFalling.ceiling
  rw [hiAt_of hx, hiAt_of hy, hiAt_of (linear_in hc hx), hiAt_of (linear_in hc hy)]
  simp only [linearPullback]
  constructive_linarith

/-- **The linear setting of yield equal area by substitution** (the move is on page 9.2.5.4.36).

    Layman's: stretch the ruler by c > 0. The area of a rising-times-falling height between ca and cb is c times the
    area of the same height read at cu, between a and b. Box for box the stretched grid has boxes c times wider and
    just as high, so the sums match exactly.

    Formal: for c > 0, α ≤ β and a rising-times-falling height R(t)·F(t) on [cα, cβ], its box area ≈ c · (box area of
    R(cu)·F(cu) on [α, β]) (`linearPullback`). Familiar name: change of variables t = cu, ∫ f(t) dt = c ∫ f(cu) du.
    Mathlib: `intervalIntegral.integral_comp_mul_left`. Other settings: the power map u ↦ u^q
    (`GammaTForm.yield_equal_area_by_substitution_of_rising_falling_power_map`), 1/x on its own
    (`AreaLog.yield_equal_area_under_reciprocal_by_scaling_both_ends`). -/
theorem yield_equal_area_by_substitution_of_rising_falling_linear_map :
    T.toBoxHeights.area ≈ scale c (linearPullback hc hαβ T).toBoxHeights.area := by
  apply BoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have G := grid_sums_around_area (linearPullback hc hαβ T) n m
  constructor
  · show ofRat (gridSum (c * α) (c * β) (T.floor m) n) ≤ _
    rw [floor_sum_scale hc hαβ T]; exact ofRat_le_scale (OrderedFieldFacts.le_of_lt hc) G.1
  · show _ ≤ ofRat (gridSum (c * α) (c * β) (T.ceiling m) n)
    rw [ceiling_sum_scale hc hαβ T]; exact scale_le_ofRat (OrderedFieldFacts.le_of_lt hc) G.2

end LinearMap

/-! ## A number comes out of an area to infinity -/

section Outward
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (K : Bracket α) (hK : ofRat (0 : α) ≤ K) (A : OutwardAreas α) (B : Nat → Bracket α) (hB : ∀ j, B j ≈ mul K (A.area j))

include hK hB in
theorem scaled_settle (j m : Nat) (h : j ≤ m) :
    B j ≤ add (B m) (ofRat (K.hi 0 * A.tail j)) ∧ B m ≤ add (B j) (ofRat (K.hi 0 * A.tail j)) := by
  have s := A.settle j m h
  have t0 := A.tail_nonneg j
  exact ⟨le_of_equal_le (equal_symm (hB j)) (add_congr (equal_symm (hB m)) (equal_refl _))
      (mul_le_add_of_le_add hK t0 s.1),
    le_of_equal_le (equal_symm (hB m)) (add_congr (equal_symm (hB j)) (equal_refl _))
      (mul_le_add_of_le_add hK t0 s.2)⟩

/-- **K times outward areas**: areas B j equal to K times A's, with tails K's first upper cut times A's. -/
def scaledOutward : OutwardAreas α where
  area := B
  tail j := K.hi 0 * A.tail j
  tail_nonneg j := OrderedFieldFacts.mul_nonneg (hK 0) (A.tail_nonneg j)
  tail_small ε hε := by
    obtain ⟨p, hp⟩ := share_against (hK 0) hε
    obtain ⟨j, hj⟩ := A.tail_small _ p
    refine ⟨j, ?_⟩
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hj (hK 0)
    have := A.tail_nonneg j
    constructive_linarith
  settle := scaled_settle K hK A B hB

/-- **The outward-area setting of yield equal area of scaled curve and scaled area** (the move is on page
    9.2.5.4.19).

    Layman's: if every area out to an end is K times another's, the whole area out to infinity is K times the other
    whole area.

    Formal: for K ≥ 0, outward areas A and areas B j ≈ K · A.area j, the area to infinity of B (`scaledOutward`) ≈
    K · A.toInfinity. Familiar name: ∫₀^∞ K f = K ∫₀^∞ f. Mathlib: `MeasureTheory.integral_mul_left`. -/
theorem yield_equal_area_of_scaled_curve_and_scaled_area_of_outward_areas :
    (scaledOutward K hK A B hB).toInfinity ≈ mul K A.toInfinity := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have w := yield_area_to_end_within_tail_bound_of_area_to_infinity A j
  have t0 := A.tail_nonneg j
  exact ⟨le_of_equal_le (equal_symm (hB j)) (equal_refl _) (mul_le_add_of_le_add hK t0 w.1),
    le_trans (mul_le_add_of_le_add hK t0 w.2) (add_le_add (hB j).2 (le_refl _))⟩

end Outward

/-! ## Γ's height with a rate -/

section Rate
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (S : Bracket α) (hS : ofRat (0 : α) ≤ S) {c : α} (hc : 0 < c)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- The falling part with a rate: e^(−ct)/t. -/
def rateFalling (c t : α) : Bracket α := mul (ofRat t⁻¹) (exp (-(c * t)))

end Generic


include hc in
theorem rateFalling_nonneg {t : α} (ht : 0 < t) : ofRat (0 : α) ≤ rateFalling c t :=
  zero_le_mul (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt ht))
    (exp_neg_between_zero_and_two_over (c * t) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hc) (OrderedFieldFacts.le_of_lt ht))).1

include hc in
theorem rateFalling_falls {x y : α} (hx : 0 < x) (hxy : x ≤ y) : rateFalling c y ≤ rateFalling c x :=
  bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le hx hxy)))
    (exp_neg_between_zero_and_two_over (c * y) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hc) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le hx hxy)))).1
    (fun _ => OrderedFieldFacts.inv_le_inv_of_le hx hxy)
    (exp_neg_antitone (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hc) (OrderedFieldFacts.le_of_lt hx)) (OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy (OrderedFieldFacts.le_of_lt hc)))

/-- **Γ's height with a rate c**, t^(s−1)·e^(−ct) on [a, b], 0 < a: rising t^s times falling e^(−ct)/t. -/
def gammaRateShape {a b : α} (ha : 0 < a) (hab : a ≤ b) : RisingFalling a b where
  le := hab
  rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  falling t _ := rateFalling c t
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := rateFalling_nonneg hc (pos_of_ge ha ht.1)
  rises _ _ _ _ hxy := pow_rises S hS _ _ hxy
  falls _ _ hx _ hxy := rateFalling_falls hc (pos_of_ge ha hx.1) hxy

/-- The area under t^(s−1)·e^(−ct) on [a, b], 0 < a. -/
def gammaRatePiece {a b : α} (ha : 0 < a) (hab : a ≤ b) : Bracket α :=
  (gammaRateShape S hS hc ha hab).toBoxHeights.area

/-- (cu)^s = c^s · u^s. Mathlib: `Real.mul_rpow`. -/
theorem powOfNumber_mul_base {u : α} (hu : 0 < u) (h : 0 < c * u) :
    powOfNumber (c * u) h S ≈ mul (powOfNumber c hc S) (powOfNumber u hu S) :=
  equal_trans (expOfNumber_congr (equal_trans (mul_congr (equal_refl S) (yield_log_of_product_equal_sum_of_logs hc hu))
    (mul_add _ _ _))) (expOfNumber_add_equal_mul _ _)

/-- The constant that comes out: c^s / c. -/
def rateConst : Bracket α := mul (powOfNumber c hc S) (ofRat c⁻¹)

theorem rateConst_nonneg : ofRat (0 : α) ≤ rateConst S hc :=
  zero_le_mul (expOfNumber_nonneg _) (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hc))

/-- Γ's height read at cu is c^s/c times the height with rate c at u. -/
theorem gamma_height_at_scaled {u : α} (hu : 0 < u) (h : 0 < c * u) :
    mul (powOfNumber (c * u) h S) (fallingPart (c * u)) ≈
      mul (rateConst S hc) (mul (powOfNumber u hu S) (rateFalling c u)) := by
  have ei : (c * u)⁻¹ = c⁻¹ * u⁻¹ := by
    rw [OrderedFieldFacts.inv_mul_rev]; constructive_ring
  have fp : fallingPart (c * u) ≈ mul (ofRat c⁻¹) (rateFalling c u) := by
    unfold fallingPart rateFalling
    rw [ei]
    exact equal_trans (mul_congr (equal_symm (mul_ofRat_equal _ _)) (equal_refl _)) (mul_assoc _ _ _)
  refine equal_trans (mul_congr (powOfNumber_mul_base S hc hu h) fp) ?_
  unfold rateConst
  -- (Pc·Pu)·(ci·X) ≈ (Pc·ci)·(Pu·X)
  refine equal_trans (mul_assoc _ _ _) ?_
  refine equal_trans ?_ (equal_symm (mul_assoc _ _ _))
  refine mul_congr (equal_refl _) ?_
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  refine equal_trans (mul_congr (mul_comm _ _) (equal_refl _)) ?_
  exact mul_assoc _ _ _

/-- **Γ's area with a rate on a piece**: ∫_{ca}^{cb} u^(s−1) e^(−u) du = c^s · ∫_a^b t^(s−1) e^(−ct) dt. -/
theorem gamma_piece_equal_scaled_rate_piece {a b : α} (ha : 0 < a) (hab : a ≤ b) (h1 : 0 < c * a) (h2 : c * a ≤ c * b) :
    gammaPiece S hS h1 h2 ≈ mul (powOfNumber c hc S) (gammaRatePiece S hS hc ha hab) := by
  have L := yield_equal_area_by_substitution_of_rising_falling_linear_map hc hab (gammaShape S hS h1 h2)
  have Hs : (linearPullback hc hab (gammaShape S hS h1 h2)).toBoxHeights.area ≈
      (scaledHeights (rateConst S hc) (rateConst_nonneg S hc) (gammaRateShape S hS hc ha hab)).area :=
    BoxHeights.area_equal_of_same_heights _ _ (fun u hu =>
      gamma_height_at_scaled S hc (pos_of_ge ha hu.1) (pos_of_ge h1 (linear_in hc hu).1))
  have Sc := yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling (rateConst S hc) (rateConst_nonneg S hc)
    (gammaRateShape S hS hc ha hab)
  have i1 : c * c⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  refine equal_trans L (equal_trans (equal_symm (mul_ofRat_equal_scale c _))
    (equal_trans (mul_congr (equal_refl _) (equal_trans Hs Sc)) ?_))
  -- c · ((Pc · c⁻¹) · R) ≈ Pc · R
  refine equal_trans (equal_symm (mul_assoc _ _ _)) (mul_congr ?_ (equal_refl _))
  unfold rateConst
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  refine equal_trans (mul_congr (mul_comm _ _) (equal_refl _)) ?_
  refine equal_trans (mul_assoc _ _ _) ?_
  refine equal_trans (mul_congr (equal_refl _) (mul_ofRat_equal _ _)) ?_
  rw [i1]
  exact mul_one _

end Rate

/-! ## Γ with a rate as a number -/

section Number
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (S : Bracket α) {σ : α} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) {c : α} (hc : 0 < c)

theorem gammaPiece_ends {S : Bracket α} {hS : ofRat (0 : α) ≤ S} {a a' b b' : α} (ea : a = a') (eb : b = b')
    (h1 : 0 < a) (h2 : a ≤ b) (h1' : 0 < a') (h2' : a' ≤ b') : gammaPiece S hS h1 h2 ≈ gammaPiece S hS h1' h2' := by
  subst ea; subst eb; exact equal_refl _

/-- c^(−s) · c^s = 1. -/
theorem pow_neg_mul_pow : mul (powOfNumber c hc (neg S)) (powOfNumber c hc S) ≈ ofRat (1 : α) :=
  equal_trans (equal_symm (powOfNumber_add_equal_mul c hc _ _))
    (equal_trans (powOfNumber_congr c hc (equal_trans (add_comm _ _) (sub_self S))) (powOfNumber_zero_equal_one c hc))

include hc in
theorem inner_rate_pos (j : Nat) : 0 < innerEnd j * c⁻¹ := OrderedFieldFacts.mul_pos (innerEnd_pos j) (OrderedFieldFacts.inv_pos_of_pos hc)

include hc in
theorem inner_le_outer_rate (j : Nat) : innerEnd j * c⁻¹ ≤ outerEnd j * c⁻¹ :=
  OrderedFieldFacts.mul_le_mul_of_nonneg_right (innerEnd_le_outerEnd j) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hc))

/-- The area under t^(s−1)·e^(−ct) out to step j: from 2^(−(j+1))/c to (j + 1)/c. -/
def gammaRateStep (j : Nat) : Bracket α :=
  gammaRatePiece S (zero_le_of_above hσ0 hσ) hc (inner_rate_pos hc j) (inner_le_outer_rate hc j)

include hσ in
/-- Each rate step is c^(−s) times Γ's step. -/
theorem gammaRateStep_equal (j : Nat) :
    gammaRateStep S hσ0 hσ hc j ≈ mul (powOfNumber c hc (neg S)) (gammaStep S (zero_le_of_above hσ0 hσ) j) := by
  have hS := zero_le_of_above hσ0 hσ
  have i1 : c * c⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_linarith)
  have P := gamma_piece_equal_scaled_rate_piece S hS hc (inner_rate_pos hc j) (inner_le_outer_rate hc j)
    (OrderedFieldFacts.mul_pos hc (inner_rate_pos hc j)) (OrderedFieldFacts.mul_le_mul_of_nonneg_left (inner_le_outer_rate hc j) (OrderedFieldFacts.le_of_lt hc))
  have E := gammaPiece_ends (S := S) (hS := hS) (show c * (innerEnd j * c⁻¹) = innerEnd j by
      rw [show c * (innerEnd j * c⁻¹) = innerEnd j * (c * c⁻¹) by constructive_ring, i1, OrderedFieldFacts.mul_one])
    (show c * (outerEnd j * c⁻¹) = outerEnd j by
      rw [show c * (outerEnd j * c⁻¹) = outerEnd j * (c * c⁻¹) by constructive_ring, i1, OrderedFieldFacts.mul_one]) (OrderedFieldFacts.mul_pos hc (inner_rate_pos hc j))
    (OrderedFieldFacts.mul_le_mul_of_nonneg_left (inner_le_outer_rate hc j) (OrderedFieldFacts.le_of_lt hc)) (innerEnd_pos j) (innerEnd_le_outerEnd j)
  have G : gammaStep S hS j ≈ mul (powOfNumber c hc S) (gammaRateStep S hσ0 hσ hc j) := equal_trans (equal_symm E) P
  refine equal_symm (equal_trans (mul_congr (equal_refl _) G) ?_)
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  exact equal_trans (mul_congr (pow_neg_mul_pow S hc) (equal_refl _)) (one_mul_equal _)

/-- **Γ with a rate c, for every number s > 0**: the area under t^(s−1)·e^(−ct) from 0 out to infinity. -/
def gammaRateOfNumber : Bracket α :=
  (scaledOutward (powOfNumber c hc (neg S)) (expOfNumber_nonneg _)
    (gammaOutward S (zero_le_of_above hσ0 hσ) hσ0 hσ (le_wholeAbove S)) (gammaRateStep S hσ0 hσ hc)
    (gammaRateStep_equal S hσ0 hσ hc)).toInfinity

/-- **Γ with a rate**: for every number s > 0 and every fraction c > 0, ∫₀^∞ t^(s−1) e^(−ct) dt = c^(−s) · Γ(s).

    Plain words: squeeze Γ's curve sideways by c and its area shrinks by c^s. Every piece of the squeezed curve is
    c^(−s) times the matching piece of Γ's (stretch the ruler, then take the constant out), and the same constant
    comes out of the area to infinity. -/
theorem gamma_with_rate_equal_scaled_gamma :
    gammaRateOfNumber S hσ0 hσ hc ≈ mul (powOfNumber c hc (neg S)) (gammaOfNumber S hσ0 hσ) :=
  yield_equal_area_of_scaled_curve_and_scaled_area_of_outward_areas _ _ _ _ _

end Number

end Moves.Limits.GammaWithRate
