import FusedAlgebra.Foundations.Lean_9_2_5_4_43__StirlingConstant

/-!
# Rung 4 through Gamma: Γ at the half steps (page 9.2.5.4.44)

Two routes to Stirling's constant were built, one through Gamma and one through Wallis' integrals. This is the
Gamma route, and the one that proves it; page 9.2.5.4.45 keeps Wallis' integrals as the source of the reciprocal rule's recipe,
so each route stays the origin of its own move.

The picture. Take the bell e^(−u²) and weigh it by uᵐ: the area Mₘ under uᵐ e^(−u²) from 0 out to infinity is half
of Γ((m + 1)/2) (page 9.2.5.4.21). Under the bell, uⁿ e^(−u²) (λ − u)² is never below 0, so its area is not either.
Opened up, that area is λ²·Mₙ − 2λ·M_{n+1} + M_{n+2}:

    2λ · M_{n+1} ≤ λ² · Mₙ + M_{n+2}      for every fraction λ ≥ 0,

the bell's recipe of the candidate move yield cross moment bound by completed square (any two curves f, g and a
weight at or above 0; here f = 1, g = u, weight uⁿ e^(−u²)). Together with the half step
Γ(s + 1) = s·Γ(s) (page 9.2.5.4.22), Γ(1) = 1 and Γ(1/2)² = π (page 9.2.5.4.39), every Γ at a half step is a
fraction times 1 or a fraction times Γ(1/2):

    Γ(N + 1) = N!,    Γ(n + 1/2) = (the middle binomial share) · n! · Γ(1/2).

At n = κ², the bound with λ = κ centred on Γ(n + 1/2) gives π ≤ w(n), and centred on Γ(n + 1) gives
w(n) ≤ (1 + 1/κ)·π, where w is the Wallis ratio. The choice n = κ² makes λ = √n a fraction, so no square root is ever taken. Page 9.2.5.4.43 turns
the squeeze into e^(2C) = 2π.

Known math: the Cauchy–Schwarz inequality for moments, which gives the log-convexity of Γ (Bohr–Mollerup), and
Wallis' squeeze through Γ at half-integers. Mathlib: `Real.Gamma`, `Real.convexOn_log_Gamma`,
`Real.Gamma_one_half_eq`, `Real.tendsto_prod_pi_div_two`. Ours: on fractions in core Lean, from the bell's moments and
the completed square, with no square root; no `sorry`.
-/

namespace Moves.Limits.GammaHalfSteps

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.NumberCurveRules Moves.Limits.Gamma Moves.Limits.ChainRule Moves.Limits.ToInfinity
open Moves.Limits.GammaFractions Moves.Limits.GammaStep Moves.Limits.GammaSameFraction Moves.Limits.GammaTForm
open Moves.Limits.GammaHalfSquare Moves.Limits.RootOfNumber Moves.Limits.StirlingConstant
open Moves.Limits.StirlingRemainder Moves.Limits.GammaOfNumber Moves.Limits.BoxAreas Moves.Limits.NegativePowers
open Moves.Limits.PowerOfNumber Moves.Limits.ExpOfLog Moves.Limits.StirlingStep Moves.Limits.AreaLog
open CircleOp.E CircleOp.Cube Moves
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- Scaling keeps equal numbers equal, for a scale of either sign: c·x ≈ c·y once x ≈ y. -/
theorem scale_congr (c : α) {x y : Bracket α} (h : x ≈ y) : scale c x ≈ scale c y :=
  equal_trans (equal_symm (mul_ofRat_equal_scale c x)) (equal_trans (mul_congr (equal_refl _) h) (mul_ofRat_equal_scale c y))

/-- **yield cross moment bound by completed square** (candidate move, query level; a flow move).

    Plain words: weigh two curves f and g by a weight w that is never below 0. Then w·(λf − g)² is never below 0, so
    its area is not either; opened up, twice λ times the cross moment is at most λ² times f's moment plus g's moment.

    Formal: on [a, b], for fraction curves f and g, a weight W(t) ≥ 0 (a number at each t) and number curves with
    heights f²·W, f·g·W and g²·W: 2λ·∫f·g·W ≤ λ²·∫f²·W + ∫g²·W, for every fraction λ of either sign (a negative λ
    gives the matching lower bound). This is the form with a free λ; the usual product form
    (∫f·g·W)² ≤ ∫f²·W · ∫g²·W follows by choosing λ, which this move does not do.

    A flow move: the square that is never negative (`mul_self_nonneg`), the area of a curve at or above 0
    (`yield_area_monotone_in_curve` against the zero curve), and linearity of the area
    (`yield_equal_area_of_sum_and_sum_of_areas`, `yield_equal_area_of_scaled_curve_and_scaled_area`). Carrying the
    bound out to infinity is a separate step (`le_to_infinity_of_le_at_ends`).

    Shape: the area under a square, weighted, is never below the floor; the cross term is the overlap of the two
    curves, and completing the square trades it for the two curves' own areas.

    Familiar terms: the Cauchy–Schwarz inequality for a weighted inner product; the cross moment and the covariance
    bound (statistics); the log-convexity of Gamma (Bohr–Mollerup). Standard terms: Mathlib `inner_mul_le_norm_mul_norm`,
    `integral_mul_le_Lp_mul_Lq`, `Real.convexOn_log_Gamma`.

    Recipes (special cases kept here, not as moves of their own):
    - The bell's moments: f = 1, g = u, W = uⁿ·e^(−u²) gives 2λ·M_{n+1} ≤ λ²·Mₙ + M_{n+2} out to each end
      (`midpoint_at_end`), carried out to infinity by `le_to_infinity_of_le_at_ends` for λ ≥ 0 (`gamma_half_midpoint`,
      both squeezes on π, page 9.2.5.4.44). Was the move yield middle moment bound by completed square. -/
theorem yield_cross_moment_bound_by_completed_square {a b : α} (hab : a ≤ b) (f g : α → α)
    (W : ∀ t, a ≤ t ∧ t ≤ b → Bracket α) (hW : ∀ t ht, ofRat (0 : α) ≤ W t ht)
    (cff cfg cgg : NumberCurve a b)
    (hff : ∀ t ht, cff.value t ht ≈ scale (f t * f t) (W t ht))
    (hfg : ∀ t ht, cfg.value t ht ≈ scale (f t * g t) (W t ht))
    (hgg : ∀ t ht, cgg.value t ht ≈ scale (g t * g t) (W t ht)) (l : α) :
    scale (2 * l) (cfg.area hab) ≤ add (scale (l * l) (cff.area hab)) (cgg.area hab) := by
  let h := ((cff.scale (l * l)).add cgg).add (cfg.scale (-(2 * l)))
  have hv : ∀ t (ht : a ≤ t ∧ t ≤ b), ofRat (0 : α) ≤ h.value t ht := by
    intro t ht
    have e1 : h.value t ht ≈
        add (add (scale (l * l) (cff.value t ht)) (cgg.value t ht)) (scale (-(2 * l)) (cfg.value t ht)) :=
      value_equal_of_holds _ t ht _ (fun n => ⟨n, fun _ hm => add_holds (add_holds
        (scale_holds _ (cff.value_holds t ht hm)) (cgg.value_holds t ht hm)) (scale_holds _ (cfg.value_holds t ht hm))⟩)
    have e2 := add_congr (add_congr (scale_congr (l * l) (hff t ht)) (hgg t ht)) (scale_congr (-(2 * l)) (hfg t ht))
    have e3 : add (add (scale (l * l) (scale (f t * f t) (W t ht))) (scale (g t * g t) (W t ht)))
        (scale (-(2 * l)) (scale (f t * g t) (W t ht))) ≈
        scale ((l * f t - g t) * (l * f t - g t)) (W t ht) := by bracket_ring
    exact le_trans (zero_le_scale (OrderedFieldFacts.mul_self_nonneg _) (hW t ht)) (equal_trans e1 (equal_trans e2 e3)).2
  have h0 : ofRat (0 : α) ≤ h.area hab :=
    le_trans (zeroCurve_area a b hab).2
      (yield_area_monotone_in_curve (zeroCurve a b) h hab (fun t ht => le_trans (zeroCurve_value a b t ht).1 (hv t ht)))
  have hA : h.area hab ≈ add (add (scale (l * l) (cff.area hab)) (cgg.area hab)) (scale (-(2 * l)) (cfg.area hab)) :=
    equal_trans (yield_equal_area_of_sum_and_sum_of_areas _ _ hab)
      (add_congr (equal_trans (yield_equal_area_of_sum_and_sum_of_areas _ _ hab)
        (add_congr (yield_equal_area_of_scaled_curve_and_scaled_area _ _ hab) (equal_refl _)))
        (yield_equal_area_of_scaled_curve_and_scaled_area _ _ hab))
  have hS : add (add (scale (l * l) (cff.area hab)) (cgg.area hab)) (scale (-(2 * l)) (cfg.area hab)) ≈
      sub (add (scale (l * l) (cff.area hab)) (cgg.area hab)) (scale (2 * l) (cfg.area hab)) := by
    bracket_ring
  exact le_of_zero_le_sub (le_trans h0 (le_trans hA.1 hS.1))

/-- Out to the end 1 + j: 2λ · A(n+1) ≤ λ² · A(n) + A(n+2), where A(m) is the area under u^m e^(−u²): the bell's
    recipe of yield cross moment bound by completed square (f = 1, g = u, W = uⁿ·e^(−u²)). -/
theorem midpoint_at_end (n : Nat) (l : α) (j : Nat) :
    scale (2 * l) (fracArea (n + 1) 1 j) ≤ add (scale (l * l) (fracArea n 1 j)) (fracArea (n + 2) 1 j) := by
  have hX := natEnd_nonneg (α := α) j
  refine yield_cross_moment_bound_by_completed_square hX (fun _ => 1) (fun u => u)
    (fun u _ => scale (u ^ n) (exp (-(u ^ (1 + 1))))) (fun u hu => zero_le_scale (pow_between hu.1 hu.2 n).1
      (exp_neg_between_zero_and_two_over _ (pow_between hu.1 hu.2 (1 + 1)).1).1)
    (fracCurve n 1 (1 + (j : α)) hX) (fracCurve (n + 1) 1 (1 + (j : α)) hX) (fracCurve (n + 2) 1 (1 + (j : α)) hX)
    (fun u hu => equal_trans (fracCurve_value n 1 _ hX u hu) (by bracket_ring))
    (fun u hu => equal_trans (fracCurve_value (n + 1) 1 _ hX u hu) (by rw [OrderedFieldFacts.pow_succ]; bracket_ring))
    (fun u hu => equal_trans (fracCurve_value (n + 2) 1 _ hX u hu)
      (by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]; bracket_ring)) l

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- An inequality c · B(j) ≤ d · A(j) + C(j) at every end carries over to the areas out to infinity, once the tails,
    weighted the same way, get as small as you like. -/
theorem le_to_infinity_of_le_at_ends (A B C : OutwardAreas α) {c d : α} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ j, scale c (B.area j) ≤ add (scale d (A.area j)) (C.area j))
    (hsmall : ∀ ε, 0 < ε → ∃ j, c * B.tail j + d * A.tail j + C.tail j ≤ ε) :
    scale c B.toInfinity ≤ add (scale d A.toInfinity) C.toInfinity := by
  -- the order at every end, carried out to infinity by the one shared step
  refine le_of_le_at_ends_within_tails (fun j => scale c (B.area j)) (fun j => add (scale d (A.area j)) (C.area j))
    (fun j => c * B.tail j) (fun j => d * A.tail j + C.tail j) (fun j => ?_) h (fun j => ?_) (fun ε hε => ?_)
  · have s1 := scale_le_scale_of_nonneg hc (yield_area_to_end_within_tail_bound_of_area_to_infinity B j).2
    have e1 : scale c (add (B.area j) (ofRat (B.tail j))) ≈ add (scale c (B.area j)) (ofRat (c * B.tail j)) := by
      bracket_ring
    exact le_trans s1 e1.1
  · have s3 := add_le_add (scale_le_scale_of_nonneg hd (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).1)
      (yield_area_to_end_within_tail_bound_of_area_to_infinity C j).1
    have e2 : add (scale d (add A.toInfinity (ofRat (A.tail j)))) (add C.toInfinity (ofRat (C.tail j))) ≈
        add (add (scale d A.toInfinity) C.toInfinity) (ofRat (d * A.tail j + C.tail j)) := by
      bracket_ring
    exact le_trans s3 e2.1
  · obtain ⟨j, hj⟩ := hsmall ε hε
    exact ⟨j, by constructive_linarith⟩

/-- The tail of the area under u^m e^(−u²) past 1 + j. -/
theorem fracOutward_tail (m Q j : Nat) : (fracOutward (α := α) m Q).tail j = 2 * overOnePlus (gammaConst m) j := rfl

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-! ## The same bound on Γ at the half steps -/

/-- 2λ · Γ((n + 2)/2) ≤ λ² · Γ((n + 1)/2) + Γ((n + 3)/2) for every fraction λ ≥ 0. -/
theorem gamma_half_midpoint (n : Nat) {l : α} (hl : 0 ≤ l) :
    scale (2 * l) (gammaAtFraction (n + 1) 1) ≤
      add (scale (l * l) (gammaAtFraction n 1)) (gammaAtFraction (n + 2) 1) := by
  -- the bell's recipe of yield cross moment bound by completed square, carried out to infinity
  have h2l : 0 ≤ 2 * l := by constructive_linarith
  have hll : 0 ≤ l * l := OrderedFieldFacts.mul_self_nonneg l
  have M : scale (2 * l) (fracOutward (n + 1) 1).toInfinity ≤
      add (scale (l * l) (fracOutward n 1).toInfinity) (fracOutward (n + 2) 1).toInfinity := by
    refine le_to_infinity_of_le_at_ends _ _ _ h2l hll (fun j => midpoint_at_end n l j) ?_
    intro ε hε
    obtain ⟨j, hj⟩ := overOnePlus_small (2 * l * gammaConst (n + 1) + l * l * gammaConst n + gammaConst (n + 2)) ε hε
    refine ⟨j, ?_⟩
    rw [fracOutward_tail, fracOutward_tail, fracOutward_tail]
    unfold overOnePlus at hj ⊢
    generalize (1 + (j : α))⁻¹ = w at hj ⊢
    have : 2 * l * (2 * (gammaConst (n + 1) * w)) + l * l * (2 * (gammaConst n * w)) + 2 * (gammaConst (n + 2) * w) =
        2 * ((2 * l * gammaConst (n + 1) + l * l * gammaConst n + gammaConst (n + 2)) * w) := by constructive_linarith
    constructive_linarith
  have h := scale_le_scale_of_nonneg (show (0 : α) ≤ ((1 : Nat) : α) + 1 by rw [Lean.Grind.Semiring.natCast_one]; constructive_linarith) M
  unfold gammaAtFraction
  have e1 : scale (2 * l) (scale (((1 : Nat) : α) + 1) (fracOutward (n + 1) 1).toInfinity) ≈
      scale (((1 : Nat) : α) + 1) (scale (2 * l) (fracOutward (n + 1) 1).toInfinity) := by bracket_ring
  have e2 : scale (((1 : Nat) : α) + 1)
      (add (scale (l * l) (fracOutward n 1).toInfinity) (fracOutward (n + 2) 1).toInfinity) ≈
      add (scale (l * l) (scale (((1 : Nat) : α) + 1) (fracOutward n 1).toInfinity))
        (scale (((1 : Nat) : α) + 1) (fracOutward (n + 2) 1).toInfinity) := by bracket_ring
  exact le_trans e1.1 (le_trans h e2.1)

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Γ(1) = 1, read at the half steps: Γ(2/2) is Γ(1/1). -/
theorem gamma_half_at_one : gammaAtFraction 1 1 ≈ ofRat (1 : α) := by
  have h := equal_trans (gamma_at_fraction_depends_only_on_fraction (α := α) 0 0 1)
    (gamma_at_fraction_over_one_equal_factorial 0)
  rwa [show ((fact 0 : Nat) : α) = 1 from Semiring.natCast_one] at h

/-- The half-step factor: Γ((m + 3)/2) = ((m + 1)/2) · Γ((m + 1)/2). -/
theorem frac_half (m : Nat) : frac m 1 = ((m : α) + 1) * (1 / 2) := by
  simp only [frac, overQ]
  rw [Lean.Grind.Semiring.natCast_one, show (1 : α) + 1 = 2 by constructive_ring]; constructive_linarith

/-- **Γ at the odd half steps**: Γ(N + 1) = N!, walked up two half steps at a time from Γ(1) = 1. -/
theorem gamma_half_odd : ∀ N : Nat, gammaAtFraction (2 * N + 1) 1 ≈ ofRat (fact N : α)
  | 0 => by rw [show ((fact 0 : Nat) : α) = 1 from Semiring.natCast_one]; exact gamma_half_at_one
  | N + 1 => by
    have h := gamma_at_fraction_plus_one_equal_fraction_times_gamma (α := α) (2 * N + 1) 1
    rw [show 2 * N + 1 + 1 + 1 = 2 * (N + 1) + 1 by constructive_linarith] at h
    refine equal_trans h (equal_trans (scale_congr_of_nonneg (frac_nonneg _ _) (gamma_half_odd N))
      (equal_trans (scale_ofRat_equal _ _) ?_))
    have e : frac (2 * N + 1) 1 * (fact N : α) = (fact (N + 1) : α) := by
      rw [frac_half]; simp only [fact, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, natCast_ofNat]
      generalize (fact N : α) = F; constructive_linarith
    rw [e]; exact equal_refl _

/-- **Γ at the even half steps**: Γ(n + 1/2) = (the middle binomial share) · n! · Γ(1/2), walked up from Γ(1/2). -/
theorem gamma_half_even : ∀ n : Nat,
    gammaAtFraction (2 * n) 1 ≈ scale (middleShare n * (fact n : α)) (gammaAtFraction 0 1)
  | 0 => by
    have e : middleShare 0 * (fact 0 : α) = 1 := by
      show (1 : α) * ((1 : Nat) : α) = 1; rw [Lean.Grind.Semiring.natCast_one]; constructive_ring
    rw [e]; exact equal_symm (scale_one_equal _)
  | n + 1 => by
    have h := gamma_at_fraction_plus_one_equal_fraction_times_gamma (α := α) (2 * n) 1
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by constructive_linarith] at h
    refine equal_trans h (equal_trans (scale_congr_of_nonneg (frac_nonneg _ _) (gamma_half_even n))
      (equal_trans (scale_scale _ _ _) ?_))
    have m := middleShare_succ_mul (α := α) n
    have e : frac (2 * n) 1 * (middleShare n * (fact n : α)) = middleShare (n + 1) * (fact (n + 1) : α) := by
      rw [frac_half]; simp only [fact, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, natCast_ofNat]
      generalize (fact n : α) = F
      generalize (middleShare (n + 1) : α) = c' at m ⊢
      generalize (middleShare n : α) = c at m ⊢
      have m' : (2 * (n : α) + 2) * c' * (F * (1 / 2)) = (2 * (n : α) + 1) * c * (F * (1 / 2)) := by rw [m]
      constructive_linarith
    rw [e]; exact equal_refl _

end Generic

/-! ## The squeeze on π -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem equal_scale_inv_scale {a : α} (ha : 0 < a) (X : Bracket α) : X ≈ scale a⁻¹ (scale a X) := by
  refine equal_symm (equal_trans (scale_scale _ _ _) ?_)
  rw [show a⁻¹ * a = 1 from (OrderedFieldFacts.mul_comm _ _).trans (OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith)))]
  exact scale_one_equal _

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


theorem le_ofRat_of_scale_le {a b : α} {X : Bracket α} (ha : 0 < a) (h : scale a X ≤ ofRat b) :
    X ≤ ofRat (a⁻¹ * b) :=
  le_trans (equal_scale_inv_scale ha X).1 (scale_le_ofRat (by have := OrderedFieldFacts.inv_pos.mpr ha; constructive_linarith) h)

theorem ofRat_le_of_le_scale {a b : α} {X : Bracket α} (ha : 0 < a) (h : ofRat b ≤ scale a X) :
    ofRat (a⁻¹ * b) ≤ X :=
  le_trans (ofRat_le_scale (by have := OrderedFieldFacts.inv_pos.mpr ha; constructive_linarith) h) (equal_scale_inv_scale ha X).2

end GenericNumber3
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- w ≤ y once x · w = 1 and x · y ≥ 1, for w ≥ 0. -/
theorem le_of_mul_eq_one_le {x w y : α} (hw : 0 ≤ w) (hx : x * w = 1) (h : 1 ≤ x * y) : w ≤ y := by
  have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left h hw
  have : w * (x * y) = (x * w) * y := by constructive_ring
  rw [this, hx] at m; constructive_linarith


end Generic
section GenericNumber4
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **π ≤ w(n)** when n = κ²: the bound at the middle of Γ(n), Γ(n + 1/2), Γ(n + 1) with λ = κ. -/
theorem pi_le_centralBinomialRatio (N : Nat) {k : α} (hk : 0 ≤ k) (hsq : k * k = (N : α) + 1) :
    (pi (α := α)) ≤ ofRat (centralBinomialRatio (N + 1)) := by
  have h2k : 0 ≤ 2 * k := by constructive_linarith
  have hkk : 0 ≤ k * k := OrderedFieldFacts.mul_self_nonneg k
  have hkpos : 0 < k := OrderedFieldFacts.lt_of_le_imp_false fun hk0 => by
    have : (0 : α) ≤ (N : α) := OrderedFieldFacts.natCast_nonneg
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk0 hk
    constructive_linarith
  have Y := gamma_half_midpoint (2 * N + 1) hk
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by constructive_linarith, show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by constructive_linarith] at Y
  have L : scale (2 * k) (scale (middleShare (N + 1) * (fact (N + 1) : α)) (gammaAtFraction 0 1)) ≤
      add (scale (k * k) (ofRat (fact N : α))) (ofRat (fact (N + 1) : α)) :=
    le_trans (scale_congr_of_nonneg h2k (gamma_half_even (N + 1))).2
      (le_trans Y (add_le_add (scale_le_scale_of_nonneg hkk (gamma_half_odd N).1) (gamma_half_odd (N + 1)).1))
  have e1 : scale (2 * k) (scale (middleShare (N + 1) * (fact (N + 1) : α)) (gammaAtFraction 0 1)) ≈
      scale (2 * k * (middleShare (N + 1) * (fact (N + 1) : α))) (gammaAtFraction 0 1) := scale_scale _ _ _
  have e2 : add (scale (k * k) (ofRat (fact N : α))) (ofRat (fact (N + 1) : α)) ≈
      ofRat (k * k * (fact N : α) + (fact (N + 1) : α)) := by bracket_ring
  have hc := middleShare_pos (α := α) (N + 1)
  have hF := fact_cast_pos (α := α) (N + 1)
  have ha : 0 < 2 * k * (middleShare (N + 1) * (fact (N + 1) : α)) :=
    OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.mul_pos hc hF)
  have G := le_ofRat_of_scale_le ha (le_trans e1.2 (le_trans L e2.1))
  generalize hr : (2 * k * (middleShare (N + 1) * (fact (N + 1) : α)))⁻¹ *
    (k * k * (fact N : α) + (fact (N + 1) : α)) = r at G
  have sq := bracket_mul_le_mul_of_nonneg gamma_half_nonneg gamma_half_nonneg G G
  refine le_trans (gamma_half_squared_equal_pi).2 (le_trans sq (le_trans (mul_ofRat_equal r r).1 (ofRat_le_ofRat ?_)))
  -- r · (k · middle share) = 1, so r² = 1/(n · middle share²) = w(n)
  have rk : (k * middleShare (N + 1)) * r = 1 := by
    rw [← hr]
    have fs : (fact (N + 1) : α) = ((N : α) + 1) * (fact N : α) := by
      simp only [fact, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, natCast_ofNat]
    rw [fs] at ha ⊢; rw [hsq]
    generalize (fact N : α) = F at ha ⊢
    generalize (middleShare (N + 1) : α) = c at ha ⊢
    have i := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt ha)
    generalize (2 * k * (c * (((N : α) + 1) * F)))⁻¹ = v at i ⊢
    constructive_linarith
  have W := centralBinomialRatio_mul_middle (α := α) (N + 1) (Nat.succ_pos N)
  have one : ((N + 1 : Nat) : α) * middleShare (N + 1) * middleShare (N + 1) * (r * r) = 1 := by
    have cN : ((N + 1 : Nat) : α) = k * k := by rw [hsq]; exact Lean.Grind.Semiring.natCast_succ N
    rw [cN]
    generalize (middleShare (N + 1) : α) = c at rk ⊢
    have : k * k * c * c * (r * r) = (k * c * r) * (k * c * r) := by constructive_ring
    rw [this, rk]; constructive_ring
  rw [OrderedFieldFacts.eq_of_mul_eq_one ((OrderedFieldFacts.mul_comm _ _).trans one)
    ((OrderedFieldFacts.mul_comm _ _).trans W)]; exact OrderedFieldFacts.le_refl

/-- **w(n) ≤ (1 + 1/κ) · π** when n = κ² and κ ≥ 1: the bound at the middle of Γ(n + 1/2), Γ(n + 1), Γ(n + 3/2)
    with λ = κ. -/
theorem centralBinomialRatio_le (N : Nat) {k : α} (hk : 1 ≤ k) (hsq : k * k = (N : α) + 1) :
    ofRat (centralBinomialRatio (N + 1)) ≤ scale (1 + k⁻¹) (pi (α := α)) := by
  have h2k : 0 ≤ 2 * k := by constructive_linarith
  have hkk : 0 ≤ k * k := OrderedFieldFacts.mul_self_nonneg k
  have Y := gamma_half_midpoint (2 * (N + 1)) (show 0 ≤ k by constructive_linarith)
  rw [show 2 * (N + 1) + 2 = 2 * (N + 2) by constructive_linarith] at Y
  have L : ofRat (2 * k * (fact (N + 1) : α)) ≤
      add (scale (k * k) (scale (middleShare (N + 1) * (fact (N + 1) : α)) (gammaAtFraction 0 1)))
        (scale (middleShare (N + 2) * (fact (N + 2) : α)) (gammaAtFraction 0 1)) :=
    le_trans (ofRat_le_scale h2k (gamma_half_odd (N + 1)).2)
      (le_trans Y (add_le_add (scale_le_scale_of_nonneg hkk (gamma_half_even (N + 1)).1) (gamma_half_even (N + 2)).1))
  have e : add (scale (k * k) (scale (middleShare (N + 1) * (fact (N + 1) : α)) (gammaAtFraction 0 1)))
        (scale (middleShare (N + 2) * (fact (N + 2) : α)) (gammaAtFraction 0 1)) ≈
      scale (k * k * (middleShare (N + 1) * (fact (N + 1) : α)) + middleShare (N + 2) * (fact (N + 2) : α))
        (gammaAtFraction 0 1) := by bracket_ring
  -- the coefficient: (the middle share) · (N + 1)! · (2n + 1/2), n = N + 1
  have m := middleShare_succ_mul (α := α) (N + 1)
  have fs : (fact (N + 2) : α) = ((N : α) + 2) * (fact (N + 1) : α) := by
    simp only [fact, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, natCast_ofNat]; constructive_ring
  have hc := middleShare_pos (α := α) (N + 1)
  have hF := fact_cast_pos (α := α) (N + 1)
  have ea : k * k * (middleShare (N + 1) * (fact (N + 1) : α)) + middleShare (N + 2) * (fact (N + 2) : α) =
      middleShare (N + 1) * (fact (N + 1) : α) * (2 * ((N : α) + 1) + 1 / 2) := by
    rw [fs, hsq]
    have c2 : ((N + 1 : Nat) : α) = (N : α) + 1 := Lean.Grind.Semiring.natCast_succ N
    rw [c2] at m
    generalize (fact (N + 1) : α) = F
    generalize (middleShare (N + 2) : α) = c' at m ⊢
    generalize (middleShare (N + 1) : α) = c at m ⊢
    have m' : (2 * ((N : α) + 1) + 2) * c' * (F * (1 / 2)) = (2 * ((N : α) + 1) + 1) * c * (F * (1 / 2)) := by
      rw [m]
    constructive_linarith
  rw [ea] at e
  generalize hP : middleShare (N + 1) * (fact (N + 1) : α) = P at e hc hF L
  have hP0 : 0 < P := by rw [← hP]; exact OrderedFieldFacts.mul_pos hc hF
  have hd : (0 : α) < 2 * ((N : α) + 1) + 1 / 2 := by have : (0 : α) ≤ (N : α) := OrderedFieldFacts.natCast_nonneg; constructive_linarith
  have ha : 0 < P * (2 * ((N : α) + 1) + 1 / 2) := OrderedFieldFacts.mul_pos hP0 hd
  have G := ofRat_le_of_le_scale ha (le_trans L e.1)
  generalize hr : (P * (2 * ((N : α) + 1) + 1 / 2))⁻¹ * (2 * k * (fact (N + 1) : α)) = r at G
  have hr0 : 0 ≤ r := by
    rw [← hr]
    exact yield_product_keeps_sign_above_zero .weak (by have := OrderedFieldFacts.inv_pos.mpr ha; constructive_linarith)
      (yield_product_keeps_sign_above_zero .weak h2k (by constructive_linarith))
  have sq := le_trans (ofRat_mul_le hr0 hr0 G G) (gamma_half_squared_equal_pi).1
  have ht : 0 ≤ 1 + k⁻¹ := by have := OrderedFieldFacts.inv_pos.mpr (show (0 : α) < k by constructive_linarith); constructive_linarith
  refine le_trans (ofRat_le_ofRat ?_) (ofRat_le_scale ht sq)
  -- w(n) ≤ (1 + 1/κ) · r²: with n = κ², this is (2n + 1/2)² ≤ 4n(n + κ)
  have W := centralBinomialRatio_mul_middle (α := α) (N + 1) (Nat.succ_pos N)
  have cN : ((N + 1 : Nat) : α) = k * k := by rw [hsq]; exact Lean.Grind.Semiring.natCast_succ N
  rw [cN] at W
  have hw0 : (0 : α) ≤ centralBinomialRatio (N + 1) := OrderedFieldFacts.le_of_lt (centralBinomialRatio_pos N)
  refine le_of_mul_eq_one_le hw0 W ?_
  -- r · (P · (2n + 1/2)) = 2κ · (N + 1)!, and P = (the middle share) · (N + 1)!
  have ri : r * (P * (2 * ((N : α) + 1) + 1 / 2)) = 2 * k * (fact (N + 1) : α) := by
    rw [← hr]
    have i := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt ha)
    generalize (P * (2 * ((N : α) + 1) + 1 / 2))⁻¹ = v at i ⊢
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (2 * k * (fact (N + 1) : α)) i (by constructive_ring)
  have kk : k * k⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  rw [← hP] at ri
  rw [← hsq] at ri
  generalize (fact (N + 1) : α) = F at ri hF
  generalize (middleShare (N + 1) : α) = c at ri hc W ⊢
  generalize k⁻¹ = ki at kk ⊢
  -- r · c · (2κ² + 1/2) = 2κ, so (k c r)² · (1 + 1/κ) = 4κ²(κ² + κ)/(2κ² + 1/2)² ≥ 1
  have rc : r * c * (2 * (k * k) + 1 / 2) = 2 * k := by
    have : r * (c * F * (2 * (k * k) + 1 / 2)) = (r * c * (2 * (k * k) + 1 / 2)) * F := by constructive_ring
    rw [this] at ri
    have hFi := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hF)
    have : r * c * (2 * (k * k) + 1 / 2) * F * F⁻¹ = 2 * k * F * F⁻¹ := by rw [ri]
    generalize F⁻¹ = Fi at this hFi
    calc r * c * (2 * (k * k) + 1 / 2) = r * c * (2 * (k * k) + 1 / 2) * F * Fi :=
          Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-(r * c * (2 * (k * k) + 1 / 2))) hFi (by constructive_ring)
      _ = 2 * k * F * Fi := this
      _ = 2 * k := Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (2 * k) hFi (by constructive_ring)
  generalize hq : r * c = q at rc ⊢
  have goal : k * k * c * c * ((1 + ki) * (r * r)) = (q * q) * (k * k + k) := by
    rw [← hq]
    have : k * k * ki = k := by rw [OrderedFieldFacts.mul_assoc, kk, OrderedFieldFacts.mul_one]
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (c * c * (r * r)) this (by constructive_ring)
  rw [goal]
  -- q · (2κ² + 1/2) = 2κ, so q² (κ² + κ) ≥ 1 ⇔ (2κ² + 1/2)² ≤ 4κ²(κ² + κ)
  have k2 : 1 ≤ k * k := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk (show (0 : α) ≤ k by constructive_linarith)
    constructive_linarith
  have k3 : k * k ≤ k * k * k := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk (show (0 : α) ≤ k * k by constructive_linarith)
    constructive_linarith
  have poly : (2 * (k * k) + 1 / 2) * (2 * (k * k) + 1 / 2) ≤ 4 * (k * k) * (k * k + k) := by
    have : 4 * (k * k) * (k * k + k) = 4 * (k * k) * (k * k) + 4 * (k * k * k) := by constructive_ring
    rw [this]; constructive_linarith
  have hD : 0 ≤ (2 * (k * k) + 1 / 2) * (2 * (k * k) + 1 / 2) := OrderedFieldFacts.mul_self_nonneg _
  have hqq : 0 ≤ q * q := OrderedFieldFacts.mul_self_nonneg q
  have m1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left poly hqq
  have sqe : q * q * ((2 * (k * k) + 1 / 2) * (2 * (k * k) + 1 / 2)) = 4 * (k * k) := by
    have : q * q * ((2 * (k * k) + 1 / 2) * (2 * (k * k) + 1 / 2)) =
        (q * (2 * (k * k) + 1 / 2)) * (q * (2 * (k * k) + 1 / 2)) := by constructive_ring
    rw [this, show q * (2 * (k * k) + 1 / 2) = 2 * k by rw [← rc]]
    constructive_ring
  rw [sqe] at m1
  -- 4κ² ≤ q² · 4κ²(κ² + κ), so 1 ≤ q²(κ² + κ)
  have h4 : 0 < 4 * (k * k) := by constructive_linarith
  have := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt h4)
  have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left m1 (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr h4))
  generalize (4 * (k * k))⁻¹ = v at this m2
  have t2 : v * (q * q * (4 * (k * k) * (k * k + k))) = q * q * (k * k + k) :=
    Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (q * q * (k * k + k)) this (by constructive_ring)
  constructive_linarith

/-! ## e^(2C) = 2π through Γ at the half steps -/

/-- **e^(2C) = 2π through Γ at the half steps**, so C = log √(2π): the squeeze on π at n = (k + 1)², handed to the
    shared end on page 9.2.5.4.43. -/
theorem exp_of_twice_stirling_constant_equal_two_pi_through_half_gamma :
    expOfNumber (scale 2 logFactorialConstant) ≈ scale 2 (pi (α := α)) := by
  have cast : ∀ k : Nat, ((k : α) + 1) * ((k : α) + 1) = ((k * k + 2 * k : Nat) : α) + 1 := fun k => by
    simp only [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, natCast_ofNat]; constructive_ring
  have hk1 : ∀ k : Nat, (1 : α) ≤ (k : α) + 1 := fun k => by have : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg; constructive_linarith
  refine exp_of_twice_stirling_constant_equal_two_pi (fun k => k * k + 2 * k + 1) (fun k => by constructive_linarith)
    (fun k => pi_le_centralBinomialRatio (k * k + 2 * k) (by have := hk1 k; constructive_linarith) (cast k))
    (fun k => centralBinomialRatio_le (k * k + 2 * k) (hk1 k) (cast k))

end GenericNumber4
end Moves.Limits.GammaHalfSteps
