/-
# Gamma at whole numbers (9.2.5.4.18)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_18__gamma/

  Brennan (Dec 13, 2026): "Yes build those 5 steps"; "In my own words, I want to work on putting integrals and gamma in
  the root composition language." This is step 5 of 5: Γ(n + 1) = ∫₀^∞ tⁿ e^(−t) dt = n! for every whole n, and
  Γ(n + 2) = (n + 1) · Γ(n + 1), the rule Γ(s + 1) = s · Γ(s) at whole s.

  The picture: tⁿ e^(−t) is a fraction curve (tⁿ) times a number curve (e^(−t)), so it is a number curve too
  (`timesFraction`). Its antiderivative comes by parts: the product rule (**yield close antiderivative of product**,
  candidate move) says t^(n+1) · e^(−t) rises like (n + 1) tⁿ e^(−t) − t^(n+1) e^(−t); read backwards, the area under
  t^(n+1) e^(−t) is (n + 1) times the area under tⁿ e^(−t), less the end term. Worked on partial sums, this gives an
  exact antiderivative for each curve of the run (`gammaAnti`), whose value at 0 is −n! and whose value at X closes in
  on a number that shrinks like 1/X (`gammaEnd`, `gammaEnd_small`). So the area out to X is n! plus that end value
  (`area_under_power_times_exp_neg`), and out to infinity it is n! (`gamma_at_succ_equal_factorial`, by step 4's move).
  One argument for every n; no case split.

  Not yet: Γ(s) for fractional s. t^(s−1) needs roots (or exp and log of t), and for s < 1 it blows up at 0; both are
  later steps.

  Known math: all of it (Euler's integral; integration by parts; Γ(n + 1) = n!). Mathlib: `Real.Gamma_nat_eq_factorial`,
  `Real.Gamma_add_one`, `HasDerivAt.mul`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. Ours: the same on
  brackets of fractions in core Lean, with every rate written down. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_17__ToInfinity

namespace Moves.Limits.Gamma

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.ToInfinity CircleOp.E CircleOp.Cube Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## Rising like a slope, to second order -/

/-- f stays between −B and B on [a, b]. -/
def BoundedBy (f : α → α) (a b B : α) : Prop := ∀ t, a ≤ t → t ≤ b → -B ≤ f t ∧ f t ≤ B

/-- **F rises like f to second order on [a, b]**: F y − F x is f x · (y − x) up to M · (y − x)², for one M. This is
    the antiderivative hypothesis of the integral moves. -/
def CloseAntiderivative (F f : α → α) (a b : α) : Prop :=
  ∃ M, 0 ≤ M ∧ ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x)

theorem close_congr {F f g : α → α} {a b : α} (h : CloseAntiderivative F f a b)
    (hfg : ∀ t, a ≤ t → t ≤ b → f t = g t) : CloseAntiderivative F g a b := by
  obtain ⟨M, hM, hF⟩ := h
  exact ⟨M, hM, fun x y hx hxy hy => by rw [← hfg x hx (by constructive_linarith)]; exact hF x y hx hxy hy⟩

theorem close_add {F f G g : α → α} {a b : α} (hF : CloseAntiderivative F f a b)
    (hG : CloseAntiderivative G g a b) :
    CloseAntiderivative (fun t => F t + G t) (fun t => f t + g t) a b := by
  obtain ⟨M, hM, hF⟩ := hF
  obtain ⟨N, hN, hG⟩ := hG
  refine ⟨M + N, by constructive_linarith, fun x y hx hxy hy => ?_⟩
  have h1 := hF x y hx hxy hy
  have h2 := hG x y hx hxy hy
  dsimp only; constructor <;> constructive_linarith

theorem close_neg {F f : α → α} {a b : α} (hF : CloseAntiderivative F f a b) :
    CloseAntiderivative (fun t => -F t) (fun t => -f t) a b := by
  obtain ⟨M, hM, hF⟩ := hF
  refine ⟨M, hM, fun x y hx hxy hy => ?_⟩
  have h1 := hF x y hx hxy hy
  dsimp only; constructor <;> constructive_linarith

theorem close_scale {F f : α → α} {a b : α} (c : α) (hc : 0 ≤ c) (hF : CloseAntiderivative F f a b) :
    CloseAntiderivative (fun t => c * F t) (fun t => c * f t) a b := by
  obtain ⟨M, hM, hF⟩ := hF
  refine ⟨c * M, yield_product_keeps_sign_above_zero .weak hc hM, fun x y hx hxy hy => ?_⟩
  have h1 := hF x y hx hxy hy
  have m1 := yield_product_monotone_in_one_input .weak .second h1.1 hc
  simp only [Strictness.bound, ProductInput.withFactor] at m1
  have m2 := yield_product_monotone_in_one_input .weak .second h1.2 hc
  simp only [ProductInput.withFactor, Strictness.bound] at m2
  dsimp only; constructor <;> constructive_linarith

/-- **yield close antiderivative of product** (candidate): the product rule. If F rises like f and G like g, to
    second order, and F, f, G stay bounded with G no steeper than L, then F · G rises like f · G + F · g.
    Interface: takes F, f, G, g with CloseAntiderivative F f and CloseAntiderivative G g on [a, b], bounds
    |F| ≤ BF, |f| ≤ Bf, |G| ≤ BG and a slope bound L for G; returns CloseAntiderivative (F · G) (f · G + F · g).
    Plain words: A product grows by the first factor's growth times the second, plus the first times the
    second's growth. Read backwards, this is integration by parts.
    Formal: F(y)G(y) − F(x)G(x) − (f(x)G(x) + F(x)g(x))(y − x) = E_F · G(y) + F(x) · E_G + f(x)(y − x)(G(y) − G(x)),
    each piece at most a constant times (y − x)². Familiar names: the product rule; integration by parts.
    Mathlib: `HasDerivAt.mul`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem yield_close_antiderivative_of_product {F f G g : α → α} {a b BF Bf BG L : α}
    (hF : CloseAntiderivative F f a b) (hG : CloseAntiderivative G g a b)
    (hBF : BoundedBy F a b BF) (hBf : BoundedBy f a b Bf) (hBG : BoundedBy G a b BG) (hL : SlopeBound G a b L)
    (hBF0 : 0 ≤ BF) (hBf0 : 0 ≤ Bf) (hBG0 : 0 ≤ BG) (hL0 : 0 ≤ L) :
    CloseAntiderivative (fun t => F t * G t) (fun t => f t * G t + F t * g t) a b := by
  obtain ⟨MF, hMF, hF⟩ := hF
  obtain ⟨MG, hMG, hG⟩ := hG
  refine ⟨MF * BG + BF * MG + Bf * L, ?_, fun x y hx hxy hy => ?_⟩
  · have p1 : 0 ≤ MF * BG := yield_product_keeps_sign_above_zero .weak hMF hBG0
    have p2 : 0 ≤ BF * MG := yield_product_keeps_sign_above_zero .weak hBF0 hMG
    have p3 : 0 ≤ Bf * L := yield_product_keeps_sign_above_zero .weak hBf0 hL0
    constructive_linarith
  have hd : 0 ≤ y - x := by constructive_linarith
  have hdd := yield_product_keeps_sign_above_zero .weak hd hd
  simp only [Strictness.aboveZero] at hdd
  have eF := hF x y hx hxy hy
  have eG := hG x y hx hxy hy
  -- E_F · G(y)
  have p1 := mul_within (u := F y - F x - f x * (y - x)) (U := MF * (y - x) * (y - x))
    ⟨by constructive_linarith, by constructive_linarith⟩ (hBG y (by constructive_linarith) hy)
  -- F(x) · E_G
  have p2 := mul_within (hBF x hx (by constructive_linarith)) (v := G y - G x - g x * (y - x)) (V := MG * (y - x) * (y - x))
    ⟨by constructive_linarith, by constructive_linarith⟩
  -- f(x) · (G(y) − G(x)), then times (y − x)
  have sG := hL x y hx hxy hy
  have p3 := mul_within (hBf x hx (by constructive_linarith)) (v := G y - G x) (V := L * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩
  have q1 := yield_product_monotone_in_one_input .weak .first p3.1 hd
  simp only [Strictness.bound, ProductInput.withFactor] at q1
  have q2 := yield_product_monotone_in_one_input .weak .first p3.2 hd
  simp only [ProductInput.withFactor, Strictness.bound] at q1 q2
  have split : F y * G y - F x * G x - (f x * G x + F x * g x) * (y - x) =
      (F y - F x - f x * (y - x)) * G y + F x * (G y - G x - g x * (y - x)) + f x * (G y - G x) * (y - x) := by
    constructive_linarith
  show F y * G y - F x * G x - (f x * G x + F x * g x) * (y - x) ≤ _ ∧ _ ≤ F y * G y - F x * G x - (f x * G x + F x * g x) * (y - x)
  rw [split]
  constructor <;> constructive_linarith

/-- A product of two curves with slope bounds and size bounds has a slope bound. -/
theorem slopeBound_mul {f g : α → α} {a b Lf Lg Bf Bg : α} (hf : SlopeBound f a b Lf) (hg : SlopeBound g a b Lg)
    (hBf : BoundedBy f a b Bf) (hBg : BoundedBy g a b Bg) :
    SlopeBound (fun t => f t * g t) a b (Bf * Lg + Bg * Lf) := by
  intro x y hx hxy hy
  have sf := hf x y hx hxy hy
  have sg := hg x y hx hxy hy
  have p1 := mul_within (u := f y - f x) (U := Lf * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩ (hBg y (by constructive_linarith) hy)
  have p2 := mul_within (hBf x hx (by constructive_linarith)) (v := g y - g x) (V := Lg * (y - x)) ⟨by constructive_linarith, by constructive_linarith⟩
  have split : f y * g y - f x * g x = (f y - f x) * g y + f x * (g y - g x) := by constructive_linarith
  show f y * g y - f x * g x ≤ _ ∧ f x * g x - f y * g y ≤ _
  constructor <;> constructive_linarith

/-! ## Powers t^n on [0, X] -/

theorem pow_between {X t : α} (ht : 0 ≤ t) (htX : t ≤ X) : ∀ n : Nat, 0 ≤ t ^ n ∧ t ^ n ≤ X ^ n
  | 0 => by simp only [OrderedFieldFacts.pow_zero]; constructor <;> constructive_linarith
  | n + 1 => by
    have ih := pow_between ht htX n
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    have hX : 0 ≤ X := by constructive_linarith
    have m1 := yield_product_monotone_in_one_input .weak .first ih.2 ht
    simp only [Strictness.bound, ProductInput.withFactor] at m1
    have m2 := yield_product_monotone_in_one_input .weak .second htX (OrderedFieldFacts.le_trans ih.1 ih.2)
    simp only [ProductInput.withFactor, Strictness.bound] at m1 m2
    exact ⟨yield_product_keeps_sign_above_zero .weak ih.1 ht, OrderedFieldFacts.le_trans m1 m2⟩

theorem pow_boundedBy {X : α} (n : Nat) : BoundedBy (fun t => t ^ n) 0 X (X ^ n) := fun t ht htX => by
  have := pow_between ht htX n; constructor <;> constructive_linarith

theorem X_pow_nonneg {X : α} (hX : 0 ≤ X) (n : Nat) : 0 ≤ X ^ n := (pow_between hX (OrderedFieldFacts.le_refl) n).1

/-- A slope bound for t^n on [0, X], built one factor at a time. -/
def powSlope (X : α) : Nat → α
  | 0 => 0
  | n + 1 => X ^ n * 1 + X * powSlope X n

theorem powSlope_nonneg {X : α} (hX : 0 ≤ X) : ∀ n, 0 ≤ powSlope X n
  | 0 => OrderedFieldFacts.le_refl
  | n + 1 => by
    have := powSlope_nonneg hX n
    have := X_pow_nonneg hX n
    have := yield_product_keeps_sign_above_zero .weak hX (powSlope_nonneg hX n)
    simp only [Strictness.aboveZero] at this
    simp only [powSlope]; constructive_linarith

theorem slope_id (a b : α) : SlopeBound (fun t => t) a b 1 := fun x y _ hxy _ => by constructor <;> constructive_linarith

theorem slope_pow {X : α} : ∀ n, SlopeBound (fun t => t ^ n) 0 X (powSlope X n)
  | 0 => fun x y _ hxy _ => by simp only [OrderedFieldFacts.pow_zero, powSlope]; constructor <;> constructive_linarith
  | n + 1 => by
    have h := slopeBound_mul (slope_pow n) (slope_id 0 X) (pow_boundedBy (X := X) n)
      (Bg := X) (fun t ht htX => by constructor <;> constructive_linarith)
    intro x y hx hxy hy
    have := h x y hx hxy hy
    simp only [OrderedFieldFacts.pow_succ, powSlope] at this ⊢
    exact this

theorem close_id (a b : α) : CloseAntiderivative (fun t => t) (fun _ => 1) a b :=
  ⟨0, OrderedFieldFacts.le_refl, fun x y _ hxy _ => by dsimp only; constructor <;> constructive_linarith⟩

/-- t^(n+1) rises like (n + 1) · t^n, to second order. -/
theorem close_pow {X : α} (hX : 0 ≤ X) :
    ∀ n : Nat, CloseAntiderivative (fun t => t ^ (n + 1)) (fun t => ((n : α) + 1) * t ^ n) 0 X
  | 0 => by
    obtain ⟨M, hM, h⟩ := close_id 0 X
    refine close_congr (f := fun _ => 1) ⟨M, hM, fun x y hx hxy hy => ?_⟩ (fun t _ _ => ?_)
    · have := h x y hx hxy hy
      simp only [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul] at this ⊢; exact this
    · show (1 : α) = (((0 : Nat) : α) + 1) * t ^ 0
      rw [OrderedFieldFacts.pow_zero, Semiring.natCast_zero]; constructive_ring
  | n + 1 => by
    have hc := close_pow hX n
    have hn : (0 : α) ≤ (n : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith
    have hBf : BoundedBy (fun t => ((n : α) + 1) * t ^ n) 0 X (((n : α) + 1) * X ^ n) := fun t ht htX => by
      have := pow_between ht htX n
      have m := yield_product_monotone_in_one_input .weak .second this.2 hn
      simp only [Strictness.bound, ProductInput.withFactor] at m
      have m0 : 0 ≤ ((n : α) + 1) * t ^ n := yield_product_keeps_sign_above_zero .weak hn this.1
      dsimp only; constructor <;> constructive_linarith
    have p := yield_close_antiderivative_of_product hc (close_id 0 X) (pow_boundedBy (n + 1)) hBf
      (BG := X) (fun t ht htX => by constructor <;> constructive_linarith) (slope_id 0 X) (X_pow_nonneg hX _)
      (yield_product_keeps_sign_above_zero .weak hn (X_pow_nonneg hX _)) hX (by constructive_linarith)
    have e : (fun t : α => t ^ (n + 1) * t) = (fun t => t ^ (n + 1 + 1)) := funext fun t => (OrderedFieldFacts.pow_succ t (n + 1)).symm
    rw [e] at p
    refine close_congr p (fun t _ _ => ?_)
    simp only [OrderedFieldFacts.pow_succ, OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring

/-- 1/u falls like −1/u², to second order, wherever u ≥ 1: 1/y − 1/x + (y − x)/x² = (y − x)²/(x²·y), and
    1/(x²·y) ≤ 1, so the error is at most (y − x)². The helper behind the reciprocal rule's recipe (yield close
    antiderivative along rising curve with the outer curve 1/u). -/
theorem close_reciprocal {A B : α} (hA : 1 ≤ A) :
    CloseAntiderivative (fun u => u⁻¹) (fun u => -(u⁻¹ * u⁻¹)) A B :=
  ⟨1, by constructive_linarith, fun x y hx hxy _ => by
    have x1 : 1 ≤ x := by constructive_linarith
    have y1 : 1 ≤ y := by constructive_linarith
    have px : x⁻¹ * x = 1 := OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
    have py : y⁻¹ * y = 1 := OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
    have ppos : 0 < x⁻¹ := OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)
    have qpos : 0 < y⁻¹ := OrderedFieldFacts.inv_pos.mpr (by constructive_linarith)
    have ple : x⁻¹ ≤ 1 := by
      have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second x1 (OrderedFieldFacts.le_of_lt ppos)
      simp only [ProductInput.withFactor] at this; constructive_linarith
    have qle : y⁻¹ ≤ 1 := by
      have : _ ≤ _ := yield_product_monotone_in_one_input .weak .second y1 (OrderedFieldFacts.le_of_lt qpos)
      simp only [ProductInput.withFactor] at this; constructive_linarith
    show y⁻¹ - x⁻¹ - -(x⁻¹ * x⁻¹) * (y - x) ≤ 1 * (y - x) * (y - x) ∧
      -(1 * (y - x) * (y - x)) ≤ y⁻¹ - x⁻¹ - -(x⁻¹ * x⁻¹) * (y - x)
    generalize x⁻¹ = p at px ppos ple ⊢
    generalize y⁻¹ = q at py qpos qle ⊢
    -- the error is c·(y − x)² with c = p²q in [0, 1]
    have e : q - p - -(p * p) * (y - x) = p * p * q * ((y - x) * (y - x)) := by
      have l : q - p - -(p * p) * (y - x) = p * p * y - p * (p * x) - p + q := by constructive_ring
      have r : p * p * q * ((y - x) * (y - x)) = p * p * y * (q * y) - 2 * p * (p * x) * (q * y) + q * (p * x) * (p * x) := by
        constructive_ring
      rw [l, r, px, py]; constructive_ring
    have d := Moves.Missing.sq_nonneg (y - x)
    have c0 : (0 : α) ≤ p * p * q :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt ppos) (OrderedFieldFacts.le_of_lt ppos)) (OrderedFieldFacts.le_of_lt qpos)
    have c1 : p * p * q ≤ 1 := by
      have a1 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first ple (OrderedFieldFacts.le_of_lt ppos)
      have a0 : (0 : α) ≤ p * p := yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt ppos) (OrderedFieldFacts.le_of_lt ppos)
      have a2 : _ ≤ _ := yield_product_monotone_in_one_input .weak .first qle a0
      simp only [ProductInput.withFactor] at a1 a2; constructive_linarith
    have lo : (0 : α) ≤ p * p * q * ((y - x) * (y - x)) := yield_product_keeps_sign_above_zero .weak c0 d
    have hi : _ ≤ _ := yield_product_monotone_in_one_input .weak .first c1 d
    simp only [ProductInput.withFactor] at hi
    rw [e]; constructor <;> constructive_linarith⟩

/-! ## The partial sums of e^(−t) on [0, X] -/

theorem expSum_zero_between : ∀ L, 0 ≤ expSum (0 : α) L ∧ expSum (0 : α) L ≤ 1
  | 0 => by simp only [expSum]; constructor <;> constructive_linarith
  | L + 1 => by rw [expSum_zero_succ]; constructor <;> constructive_linarith

/-- The size bound on the partial sums of e^(−t) for t in [0, X]: 1 + ceiling · X. -/
def negSumBound (X : α) : α := 1 + expSumCeiling X * X

theorem negSumBound_nonneg {X : α} (hX : 0 ≤ X) : 0 ≤ negSumBound X := by
  have := yield_product_keeps_sign_above_zero .weak (expSumCeiling_nonneg hX) hX
  simp only [Strictness.aboveZero] at this
  simp only [negSumBound]; constructive_linarith

theorem expSum_neg_boundedBy {X : α} (hX : 0 ≤ X) (L : Nat) :
    BoundedBy (fun t => expSum (-t) L) 0 X (negSumBound X) := fun t ht htX => by
  have h := expSum_close_by_ceiling (s := -t) (t := 0) (d := t) hX ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩
    ⟨by constructive_linarith, by constructive_linarith⟩ L
  have z := expSum_zero_between (α := α) L
  have m := yield_product_monotone_in_one_input .weak .second htX (expSumCeiling_nonneg hX)
  simp only [ProductInput.withFactor, Strictness.bound] at m
  simp only [negSumBound]
  constructor <;> constructive_linarith

theorem expSum_neg_slope {X : α} (hX : 0 ≤ X) (L : Nat) :
    SlopeBound (fun t => expSum (-t) L) 0 X (expSumCeiling X) := fun x y hx hxy hy => by
  have h := expSum_close_by_ceiling (s := -y) (t := -x) (d := y - x) hX
    ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ L
  constructor <;> constructive_linarith

/-- The partial sum of e^(−t) to L + 1 terms falls like minus the sum to L terms, to second order. -/
theorem close_expSum_neg {X : α} (hX : 0 ≤ X) (L : Nat) :
    CloseAntiderivative (fun t => expSum (-t) (L + 1)) (fun t => -expSum (-t) L) 0 X := by
  refine ⟨rsum (secondCoef X) L, rsum_nonneg _ _ (fun j _ => secondCoef_nonneg hX j), fun x y hx hxy hy => ?_⟩
  have h := expSum_second_close (s := -y) (t := -x) (X := X) (d := y - x)
    ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ ⟨by constructive_linarith, by constructive_linarith⟩ L
  have e1 : -y - -x = -(y - x) := by constructive_linarith
  rw [e1] at h
  have hm : expSum (-x) L * -(y - x) = -(expSum (-x) L * (y - x)) := by constructive_linarith
  have hr : rsum (secondCoef X) L * ((y - x) * (y - x)) = rsum (secondCoef X) L * (y - x) * (y - x) := by constructive_linarith
  rw [hm, hr] at h
  show expSum (-y) (L + 1) - expSum (-x) (L + 1) - -expSum (-x) L * (y - x) ≤ _ ∧
    _ ≤ expSum (-y) (L + 1) - expSum (-x) (L + 1) - -expSum (-x) L * (y - x)
  constructor <;> constructive_linarith

/-! ## A number curve times a fraction curve -/

/-- A number curve times a fraction curve p, when p and every curve of the run stay bounded: the run of products,
    with the product slope bound and the gap scaled by p's bound. -/
def timesFraction {a b : α} (c : NumberCurve a b) (p : α → α) (Lp Bp Bc : α) (hLp : 0 ≤ Lp)
    (hBp : 0 ≤ Bp) (hBc : 0 ≤ Bc) (hp : SlopeBound p a b Lp) (hpB : BoundedBy p a b Bp)
    (hcB : ∀ k, BoundedBy (c.approx k) a b Bc) : NumberCurve a b where
  approx k t := p t * c.approx k t
  slope := Bp * c.slope + Bc * Lp
  slope_nonneg := by
    have := yield_product_keeps_sign_above_zero .weak hBp c.slope_nonneg
    simp only [Strictness.aboveZero] at this
    have := yield_product_keeps_sign_above_zero .weak hBc hLp
    simp only [Strictness.aboveZero] at this
    constructive_linarith
  approx_slope k := slopeBound_mul hp (c.approx_slope k) hpB (hcB k)
  gap k := Bp * c.gap k
  gap_half k := by
    have m := yield_product_monotone_in_one_input .weak .second (c.gap_half k) hBp
    simp only [ProductInput.withFactor, Strictness.bound] at m
    constructive_linarith
  close k m h t ht1 ht2 := by
    have cl := c.close k m h t ht1 ht2
    have w := mul_within (hpB t ht1 ht2) (v := c.approx m t - c.approx k t) (V := c.gap k) ⟨by constructive_linarith, by constructive_linarith⟩
    constructor <;> constructive_linarith

/-! ## The Gamma curve tⁿ e^(−t) on [0, X], and its antiderivative by parts -/

/-- tⁿ e^(−t) on [0, X] as a number curve: tⁿ times the partial sums of e^(−t). -/
def gammaCurve (n : Nat) (X : α) (hX : 0 ≤ X) : NumberCurve 0 X :=
  timesFraction (expNegCurve X hX) (fun t => t ^ n) (powSlope X n) (X ^ n) (negSumBound X)
    (powSlope_nonneg hX n) (X_pow_nonneg hX n) (negSumBound_nonneg hX) (slope_pow n) (pow_boundedBy n)
    (fun k => expSum_neg_boundedBy hX (expStart X + k))

/-- **The antiderivative by parts.** For n = 0 it is −(partial sum of e^(−t)); for n + 1,
    −t^(n+1) · (partial sum) + (n + 1) · (the one for n, one term longer). -/
def gammaAnti : Nat → Nat → α → α
  | 0, L, t => -expSum (-t) (L + 1)
  | n + 1, L, t => -(t ^ (n + 1) * expSum (-t) (L + 1)) + ((n : α) + 1) * gammaAnti n (L + 1) t

/-- gammaAnti n L rises like tⁿ times the partial sum of e^(−t) to L terms, to second order. -/
theorem gammaAnti_close {X : α} (hX : 0 ≤ X) :
    ∀ n L, CloseAntiderivative (gammaAnti n L) (fun t => t ^ n * expSum (-t) L) 0 X
  | 0, L => by
    have h := close_neg (close_expSum_neg hX L)
    refine close_congr h (fun t _ _ => ?_)
    simp only [OrderedFieldFacts.pow_zero]; constructive_linarith
  | n + 1, L => by
    have hn : (0 : α) ≤ (n : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith
    have hBf : BoundedBy (fun t => ((n : α) + 1) * t ^ n) 0 X (((n : α) + 1) * X ^ n) := fun t ht htX => by
      have := pow_between ht htX n
      have m := yield_product_monotone_in_one_input .weak .second this.2 hn
      simp only [Strictness.bound, ProductInput.withFactor] at m
      have m0 : 0 ≤ ((n : α) + 1) * t ^ n := yield_product_keeps_sign_above_zero .weak hn this.1
      dsimp only; constructor <;> constructive_linarith
    have p := yield_close_antiderivative_of_product (close_pow hX n) (close_expSum_neg hX L)
      (pow_boundedBy (n + 1)) hBf (expSum_neg_boundedBy hX (L + 1)) (expSum_neg_slope hX (L + 1))
      (X_pow_nonneg hX _) (yield_product_keeps_sign_above_zero .weak hn (X_pow_nonneg hX _))
      (negSumBound_nonneg hX) (expSumCeiling_nonneg hX)
    have q := close_add (close_neg p) (close_scale ((n : α) + 1) hn (gammaAnti_close hX n (L + 1)))
    refine close_congr q (fun t _ _ => ?_)
    simp only [OrderedFieldFacts.pow_succ]; constructive_linarith

/-- At t = 0 the antiderivative is −n!. -/
theorem gammaAnti_at_zero : ∀ n L, gammaAnti n L 0 = -(fact n : α)
  | 0, L => by
    simp only [gammaAnti]; rw [show (-(0 : α)) = 0 by constructive_ring, expSum_zero_succ]
    show (-1 : α) = -((1 : Nat) : α); rw [Semiring.natCast_one]
  | n + 1, L => by
    have ih := gammaAnti_at_zero n (L + 1)
    simp only [gammaAnti]; rw [ih]
    simp only [fact, OrderedFieldFacts.pow_succ, OrderedFieldFacts.mul_zero, OrderedFieldFacts.natCast_mul,
      OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring

/-- The value at the far end X, as a number: the n = 0 piece is −e^(−X), and each step adds −X^(n+1) e^(−X) to
    (n + 1) times the last. -/
def gammaEnd : Nat → α → Bracket α
  | 0, X => neg (exp (-X))
  | n + 1, X => add (neg (scale (X ^ (n + 1)) (exp (-X)))) (scale ((n : α) + 1) (gammaEnd n X))

theorem gammaEnd_holds (X : α) : ∀ n m, ∃ N0, ∀ L, N0 ≤ L → (gammaEnd n X).Holds m (gammaAnti n L X)
  | 0, m => by
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-X) m
    exact ⟨N0, fun L hL => neg_holds (hN0 (L + 1) (by constructive_linarith))⟩
  | n + 1, m => by
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-X) m
    obtain ⟨N1, hN1⟩ := gammaEnd_holds X n m
    exact ⟨N0 + N1, fun L hL => add_holds (neg_holds (scale_holds _ (hN0 (L + 1) (by constructive_linarith))))
      (scale_holds _ (hN1 (L + 1) (by constructive_linarith)))⟩

/-- **∫₀^X tⁿ e^(−t) dt = n! + (the far-end value)**, for every whole n and fraction X ≥ 0, by **yield area equal by
    antiderivative** with the antiderivative by parts. -/
theorem area_under_power_times_exp_neg (n : Nat) (X : α) (hX : 0 ≤ X) :
    (gammaCurve n X hX).area hX ≈ add (gammaEnd n X) (ofRat (fact n : α)) := by
  apply yield_area_equal_by_antiderivative (gammaCurve n X hX) hX
    (fun k => gammaAnti n (expStart X + k)) (fun k => gammaAnti_close hX n (expStart X + k))
  intro m
  obtain ⟨N0, hN0⟩ := gammaEnd_holds X n m
  refine ⟨N0, fun k hk => ?_⟩
  have h := add_holds (hN0 (expStart X + k) (by constructive_linarith)) (ofRat_holds (fact n : α) m)
  rw [gammaAnti_at_zero]
  have e : gammaAnti n (expStart X + k) X - -(fact n : α) = gammaAnti n (expStart X + k) X + (fact n : α) := by
    constructive_linarith
  rw [e]; exact h

/-! ## Out to infinity: Γ(n + 1) = n! -/

theorem expTerm_mul_fact (x : α) : ∀ k, expTerm x k * (fact k : α) = x ^ k
  | 0 => by simp only [expTerm, fact, OrderedFieldFacts.pow_zero]; rw [Semiring.natCast_one]; constructive_ring
  | k + 1 => by
    have ih := expTerm_mul_fact x k
    have hk : ((k : α) + 1) ≠ 0 := OrderedFieldFacts.ne_of_gt (by
      have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith)
    have hw : ((k : α) + 1) * ((k : α) + 1)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ hk
    show expTerm x k * (x * ((k : α) + 1)⁻¹) * (((k + 1) * fact k : Nat) : α) = x ^ (k + 1)
    rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    rw [show expTerm x k * (x * ((k : α) + 1)⁻¹) * (((k : α) + 1) * (fact k : α))
      = (expTerm x k * (fact k : α)) * x * (((k : α) + 1) * ((k : α) + 1)⁻¹) by constructive_ring, ih, hw, OrderedFieldFacts.pow_succ]
    constructive_ring

theorem expTerm_le_expSum {x : α} (hx : 0 ≤ x) {k L : Nat} (h : k < L) : expTerm x k ≤ expSum x L := by
  have h0 := expSum_mono hx (Nat.zero_le k)
  have h1 := expSum_mono hx (show k + 1 ≤ L by constructive_linarith)
  simp only [expSum] at h0 h1
  constructive_linarith

/-- Far enough along, the partial sums of e^(−x) (x ≥ 0) are at least 0, and times x^(i+1) at most 2 · (i + 1)!. -/
theorem expSum_neg_times_power_eventually (x : α) (hx : 0 ≤ x) (i : Nat) :
    ∃ K, ∀ N, K ≤ N → 0 ≤ expSum (-x) N ∧ expSum (-x) N * x ^ (i + 1) ≤ 2 * (fact (i + 1) : α) := by
  have hc : 0 ≤ size x + size (-x) := OrderedFieldFacts.add_nonneg (size_nonneg x) (size_nonneg (-x))
  obtain ⟨K, hK, hT⟩ := expTerm_eventually_at_most_half _ hc
  refine ⟨K + i + 2, fun N hN => ?_⟩
  have hg := product_gap_le x (-x) (show expStart (size x + size (-x)) ≤ N by constructive_linarith)
  have ht := hT N (by constructive_linarith)
  rw [show x + -x = 0 by constructive_linarith] at hg
  have h1 : expSum (0 : α) N = 1 := by
    have := expSum_zero_succ (α := α) (N - 1); rw [show N - 1 + 1 = N by constructive_linarith] at this; exact this
  rw [h1] at hg
  have hs2 : 2 ≤ N := by constructive_linarith
  have h2 : expSum x 2 = 1 + x := by
    rw [show expSum x 2 = 0 + expTerm x 0 + expTerm x 1 from rfl, expTerm_one_eq_self]
    show 0 + 1 + x = 1 + x; constructive_ring
  have hS : 1 + x ≤ expSum x N := h2 ▸ expSum_mono hx hs2
  have hpos : 0 ≤ expSum (-x) N := by
    apply OrderedFieldFacts.le_of_lt_imp_false
    intro hneg
    have := yield_product_keeps_sign_above_zero .strict (show 0 < expSum x N by constructive_linarith)
      (show 0 < -expSum (-x) N by constructive_linarith)
    simp only [Strictness.aboveZero] at this
    constructive_linarith
  refine ⟨hpos, ?_⟩
  have hterm := expTerm_le_expSum hx (show i + 1 < N by constructive_linarith)
  have m := yield_product_monotone_in_one_input .weak .second hterm hpos
  simp only [ProductInput.withFactor, Strictness.bound] at m
  have hf : (0 : α) ≤ (fact (i + 1) : α) := OrderedFieldFacts.natCast_nonneg
  have m2 := yield_product_monotone_in_one_input .weak .first m hf
  simp only [ProductInput.withFactor, Strictness.bound] at m2
  have e := expTerm_mul_fact x (i + 1)
  have a1 : expSum (-x) N * expTerm x (i + 1) * (fact (i + 1) : α) = expSum (-x) N * x ^ (i + 1) := by
    rw [← e]; constructive_linarith
  rw [a1] at m2
  have hp : expSum (-x) N * expSum x N ≤ 2 := by constructive_linarith
  have m3 := yield_product_monotone_in_one_input .weak .first hp hf
  simp only [ProductInput.withFactor, Strictness.bound] at m3
  constructive_linarith

/-- The constant in the far-end bound: x · (antiderivative at x) stays within D n of 0. -/
def gammaConst : Nat → α
  | 0 => 2
  | n + 1 => 2 * (fact (n + 2) : α) + ((n : α) + 1) * gammaConst n

theorem gammaConst_nonneg : ∀ n, (0 : α) ≤ gammaConst n
  | 0 => by show (0 : α) ≤ 2; constructive_linarith
  | n + 1 => by
    have := gammaConst_nonneg n
    have hn : (0 : α) ≤ (n : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith
    have := yield_product_keeps_sign_above_zero .weak hn (gammaConst_nonneg n)
    simp only [Strictness.aboveZero] at this
    have : (0 : α) ≤ (fact (n + 2) : α) := OrderedFieldFacts.natCast_nonneg
    simp only [gammaConst]; constructive_linarith

theorem gammaAnti_far_end_small (x : α) (hx : 0 ≤ x) :
    ∀ n, ∃ K, ∀ L, K ≤ L → -gammaConst n ≤ x * gammaAnti n L x ∧ x * gammaAnti n L x ≤ gammaConst n
  | 0 => by
    obtain ⟨K, hK⟩ := expSum_neg_times_power_eventually x hx 0
    refine ⟨K, fun L hL => ?_⟩
    have h := hK (L + 1) (by constructive_linarith)
    have := yield_product_keeps_sign_above_zero .weak h.1 hx
    simp only [Strictness.aboveZero] at this
    simp only [gammaAnti, gammaConst, fact, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero] at h ⊢
    rw [show (((0 + 1) * 1 : Nat) : α) = 1 from Semiring.natCast_one] at h
    constructor <;> constructive_linarith
  | n + 1 => by
    obtain ⟨K, hK⟩ := expSum_neg_times_power_eventually x hx (n + 1)
    obtain ⟨K', hK'⟩ := gammaAnti_far_end_small x hx n
    refine ⟨K + K', fun L hL => ?_⟩
    have h := hK (L + 1) (by constructive_linarith)
    have g := hK' (L + 1) (by constructive_linarith)
    have hn : (0 : α) ≤ (n : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith
    have w := mul_within (u := (n : α) + 1) (U := (n : α) + 1) ⟨by constructive_linarith, by constructive_linarith⟩ ⟨g.1, g.2⟩
    have p0 := yield_product_keeps_sign_above_zero .weak h.1 (X_pow_nonneg hx (n + 1 + 1))
    simp only [Strictness.aboveZero] at p0
    have e : x * gammaAnti (n + 1) L x =
        -(expSum (-x) (L + 1) * x ^ (n + 1 + 1)) + ((n : α) + 1) * (x * gammaAnti n (L + 1) x) := by
      simp only [gammaAnti, OrderedFieldFacts.pow_succ]; constructive_linarith
    rw [e]
    simp only [gammaConst]
    constructor <;> constructive_linarith

/-- The far-end value at x > 0 is within D n / x of 0. -/
theorem gammaEnd_small (n : Nat) (x : α) (hx : 0 < x) :
    gammaEnd n x ≤ ofRat (gammaConst n * x⁻¹) ∧ ofRat (-(gammaConst n * x⁻¹)) ≤ gammaEnd n x := by
  have hi := inv_nonneg_of_pos hx
  have e1 := OrderedFieldFacts.mul_inv_cancel x (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have back : ∀ L, gammaAnti n L x = (x * gammaAnti n L x) * x⁻¹ := fun L => by
    rw [show (x * gammaAnti n L x) * x⁻¹ = gammaAnti n L x * (x * x⁻¹) by constructive_linarith, e1]; constructive_linarith
  constructor
  · intro m
    obtain ⟨N0, hN0⟩ := gammaEnd_holds x n m
    obtain ⟨K, hK⟩ := gammaAnti_far_end_small x (by constructive_linarith) n
    have h := hN0 (N0 + K) (by constructive_linarith)
    have b := hK (N0 + K) (by constructive_linarith)
    have mm := yield_product_monotone_in_one_input .weak .first b.2 hi
    simp only [ProductInput.withFactor, Strictness.bound] at mm
    rw [← back] at mm
    have := h.1
    show (gammaEnd n x).lo m ≤ gammaConst n * x⁻¹
    constructive_linarith
  · intro m
    obtain ⟨N0, hN0⟩ := gammaEnd_holds x n m
    obtain ⟨K, hK⟩ := gammaAnti_far_end_small x (by constructive_linarith) n
    have h := hN0 (N0 + K) (by constructive_linarith)
    have b := hK (N0 + K) (by constructive_linarith)
    have mm := yield_product_monotone_in_one_input .weak .first b.1 hi
    simp only [ProductInput.withFactor, Strictness.bound] at mm
    rw [← back] at mm
    have := h.2
    show -(gammaConst n * x⁻¹) ≤ (gammaEnd n x).hi m
    constructive_linarith

/-- A constant D over 1 + j. -/
def overOnePlus (D : α) (j : Nat) : α := D * (1 + (j : α))⁻¹

theorem overOnePlus_nonneg {D : α} (hD : 0 ≤ D) (j : Nat) : 0 ≤ overOnePlus D j :=
  yield_product_keeps_sign_above_zero .weak hD
    (inv_nonneg_of_pos (show (0 : α) < 1 + (j : α) by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith))

theorem overOnePlus_shrinks {D : α} (hD : 0 ≤ D) (j m : Nat) (h : j ≤ m) : overOnePlus D m ≤ overOnePlus D j := by
  have hj := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hjm : (j : α) ≤ (m : α) := OrderedFieldFacts.natCast_le_natCast_of_le h
  have := OrderedFieldFacts.inv_le_inv_of_le (show (0 : α) < 1 + (j : α) by constructive_linarith) (show 1 + (j : α) ≤ 1 + (m : α) by constructive_linarith)
  have mm := yield_product_monotone_in_one_input .weak .second this hD
  simp only [ProductInput.withFactor, Strictness.bound] at mm
  exact mm

theorem overOnePlus_small (D : α) (ε : α) (hε : 0 < ε) : ∃ j, 2 * overOnePlus D j ≤ ε := by
  obtain ⟨j, hj⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (2 * D * ε⁻¹)
  refine ⟨j, ?_⟩
  have hjn := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hp : (0 : α) < 1 + (j : α) := by constructive_linarith
  have hi := inv_nonneg_of_pos hp
  have e1 := OrderedFieldFacts.mul_inv_cancel (1 + (j : α)) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have e2 := OrderedFieldFacts.mul_inv_cancel ε (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have m1 := yield_product_monotone_in_one_input .weak .second hj (show 0 ≤ ε by constructive_linarith)
  simp only [ProductInput.withFactor, Strictness.bound] at m1
  have a1 : ε * (2 * D * ε⁻¹) = 2 * D * (ε * ε⁻¹) := by constructive_linarith
  rw [a1, e2] at m1
  have h4 : 2 * D ≤ ε * (1 + (j : α)) := by constructive_linarith
  have m2 := yield_product_monotone_in_one_input .weak .first h4 hi
  simp only [ProductInput.withFactor, Strictness.bound] at m2
  have a2 : ε * (1 + (j : α)) * (1 + (j : α))⁻¹ = ε * ((1 + (j : α)) * (1 + (j : α))⁻¹) := by constructive_linarith
  rw [a2, e1] at m2
  simp only [overOnePlus]; constructive_linarith

/-- The area under tⁿ e^(−t) from 0 out to the j-th end, 1 + j. -/
def gammaArea (n j : Nat) : Bracket α :=
  (gammaCurve n (1 + (j : α)) (by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith)).area
    (by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith)

theorem gammaArea_near_factorial (n j : Nat) :
    gammaArea n j ≤ add (ofRat (fact n : α)) (ofRat (overOnePlus (gammaConst n) j)) ∧
      ofRat (fact n : α) ≤ add (gammaArea n j) (ofRat (overOnePlus (gammaConst n) j)) := by
  have hj := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hA := area_under_power_times_exp_neg n (1 + (j : α)) (by constructive_linarith)
  have hb := gammaEnd_small n (1 + (j : α)) (by constructive_linarith)
  constructor
  · refine le_trans hA.1 ?_
    intro m
    have := hb.1 m
    simp only [add, ofRat, overOnePlus] at this ⊢
    constructive_linarith
  · refine le_trans ?_ (add_le_add hA.2 (le_refl _))
    intro m
    have := hb.2 m
    simp only [add, ofRat, overOnePlus] at this ⊢
    constructive_linarith

/-- The areas under tⁿ e^(−t) out to the ends 1, 2, 3, …, each within D n/(1 + j) of n!. -/
def gammaOutward (n : Nat) : OutwardAreas α where
  area := gammaArea n
  tail j := 2 * overOnePlus (gammaConst n) j
  tail_nonneg j := by have := overOnePlus_nonneg (gammaConst_nonneg (α := α) n) j; constructive_linarith
  tail_small := overOnePlus_small (gammaConst n)
  settle := settle_of_shared_bound (gammaArea n) (ofRat (fact n : α)) (overOnePlus (gammaConst n))
    (overOnePlus_shrinks (gammaConst_nonneg (α := α) n)) (gammaArea_near_factorial n)

/-- **Γ(n + 1)** = ∫₀^∞ tⁿ e^(−t) dt, as a number. -/
def gammaAtSucc (n : Nat) : Bracket α := (gammaOutward n).toInfinity

/-- **Γ(n + 1) = n!**, by **yield area to infinity equal by tail bound**. -/
theorem gamma_at_succ_equal_factorial (n : Nat) : gammaAtSucc n ≈ ofRat (fact n : α) := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have h := gammaArea_near_factorial (α := α) n j
  have h0 := overOnePlus_nonneg (gammaConst_nonneg (α := α) n) j
  constructor
  · refine le_trans h.1 (add_le_add (le_refl _) ?_)
    intro m; show overOnePlus (gammaConst n) j ≤ 2 * overOnePlus (gammaConst n) j; constructive_linarith
  · refine le_trans h.2 (add_le_add (le_refl _) ?_)
    intro m; show overOnePlus (gammaConst n) j ≤ 2 * overOnePlus (gammaConst n) j; constructive_linarith

/-- **Γ(s + 1) = s · Γ(s)** at s = n + 1: Γ(n + 2) = (n + 1) · Γ(n + 1). -/
theorem gamma_at_succ_recurrence (n : Nat) : gammaAtSucc (n + 1) ≈ scale ((n : α) + 1) (gammaAtSucc n) := by
  have h1 := gamma_at_succ_equal_factorial (α := α) (n + 1)
  have h0 := (equal_ofRat_iff _ _).mp (gamma_at_succ_equal_factorial (α := α) n)
  have hs : scale ((n : α) + 1) (gammaAtSucc n) ≈ ofRat (((n : α) + 1) * (fact n : α)) :=
    (equal_ofRat_iff _ _).mpr (fun m => scale_holds _ (h0 m))
  have e : (fact (n + 1) : α) = ((n : α) + 1) * (fact n : α) := by simp only [fact]; rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
  rw [e] at h1
  exact equal_trans h1 (equal_symm hs)


end Generic

end Moves.Limits.Gamma
