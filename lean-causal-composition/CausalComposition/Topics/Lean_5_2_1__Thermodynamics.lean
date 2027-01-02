/-
  Thermodynamics in Fused Hyperoperation Algebra
  ==============================================

  Companion page: ../index.html.  Numbers: ../checks.py (55 checks).

  STATUS: core Lean 4 only (no mathlib), no `sorry`, written for the shared
  library (`import FusedAlgebra.Lean_0_1__Base`, Lean 4.37.0-rc1) in the style of its
  compiled topics (`Moves.Fraction`, `constructive_arith`, `OrderedFieldFacts.mul_nonneg`, `OrderedFieldFacts.mul_pos`).
  NOT YET COMPILED where it was written: Lean is not installed in that
  workspace.  Every ring identity here was also checked with sympy.
  To compile: copy to lean-causal-composition/CausalComposition/Topics/Lean_5_2_1__Thermodynamics.lean,
  add it to FusedAlgebra.lean's imports, run bash build.sh.

  LIBRARY NOTE: copied from thermodynamics/lean/ThermoFused.lean (Nov 25) as
  Topics/Lean_5_2_1__Thermodynamics and compiled here with core Lean 4.37.0-rc1.

  The circle operation (called mult-add before 1.0) a ◯ b = a + b + ab, its lift 1 + (a ◯ b) = (1 + a)(1 + b), the
  weighted family circK k a b = a + b + k·ab with 1 + k(a ◯[k] b) = (1+ka)(1+kb),
  the inverse −u/(1+u), list folds and the cube's corners all come from Base.

  What Lean does not check here: anything needing real exp, log, sqrt or
  real powers (Boltzmann factors, tanh, x^q, √(Tc/Th)).  Those enter as
  abstract quantities with the one property the proof needs (for example
  "s·s = Tc/Th", or "f(xy) = f(x)f(y)").  The physics models themselves
  (that a cascade is energy bookkeeping, that a spin sum is a partition
  function) are checked numerically in ../checks.py.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WrapAroundField
import FusedAlgebra.Topics.Lean_2_2_8__ShapeDependencies
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts

namespace ThermoFused

open CircleOp

/-! ## 0. Two small helpers -/

-- `sq_nonneg'`: same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- All products xᵢ·yⱼ: the states of two independent systems side by side. -/
def outer : List Moves.Fraction → List Moves.Fraction → List Moves.Fraction
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => x * y) ++ outer xs ys

theorem sumL_map_mul (x : Moves.Fraction) (ys : List Moves.Fraction) :
    sumL (ys.map (fun y => x * y)) = x * sumL ys :=
  (Moves.sumL_map_mul x (fun y => y) ys).trans (by rw [List.map_id'])

/-- A grid's total is its edges multiplied. -/
theorem outer_sum (xs ys : List Moves.Fraction) : sumL (outer xs ys) = sumL xs * sumL ys := by
  rw [Moves.list_sum_eq_aggregate (fun xs => sumL (outer xs ys)) (fun x => x * sumL ys) rfl
    (fun x xs => by rw [outer, sumL_append, sumL_map_mul]) xs, aggregate_zero_eq_sumL, Moves.sumL_map_mul_right (fun x => x), List.map_id']

/-! ## 1. Partition functions: the corner is "both excited" -/

/-- Independent systems: Z_AB = Z_A · Z_B, so Z − 1 composes by the circle operation. -/
theorem partition_square (ZA ZB : Moves.Fraction) : ZA * ZB - 1 = circ (ZA - 1) (ZB - 1) :=
  (circ_sub_one ZA ZB).symm

-- `partition_multiplies`: same statement as `ThermoFused.outer_sum`, kept there (one proof per fact, Dec 17, 2026).

/-- Put each ground state first with weight 1 (energies measured from it).
    Then the joint partition function is 1 + (zA ◯ zB), where z is the sum of
    the excited weights: zA is "A excited, B in its ground state", zB the
    reverse, and the corner zA·zB is "both excited". -/
theorem partition_excess (xs ys : List Moves.Fraction) :
    sumL (outer (1 :: xs) (1 :: ys)) = 1 + circ (sumL xs) (sumL ys) := by
  rw [outer_sum]; simp only [sumL]; rw [slope_of_circ_equal_product_of_slopes]

/-- Free energy (and any log) is the linear coordinate: it adds. -/
theorem free_energy_adds {G : Type} [Add G] (L : Moves.Fraction → G)
    (hL : ∀ x y, L (x * y) = L x + L y) (zA zB : Moves.Fraction) :
    L (1 + circ zA zB) = L (1 + zA) + L (1 + zB) := by
  rw [slope_of_circ_equal_product_of_slopes, hL]

/-! ## 2. The third law: the identity, and the wall you can't reach -/

/-- As T → 0 every excess goes to 0, the identity, and the identity composes
    to the identity: a composite's entropy also goes to 0. -/
theorem third_law_identity : circ (0 : Moves.Fraction) 0 = 0 := circ_zero 0

-- `residual_degeneracy` (Residual entropy): same statement as `ThermoFused.partition_square`, kept there (one proof per fact, Dec 17, 2026).

/-- Pauling's ice: W = (3/2)^N, so W − 1 is the circle power (1/2)^(◯N). -/
theorem pauling_ice (n : Nat) : 1 + mpow (1/2 : Moves.Fraction) n = (3/2) ^ n := by
  rw [slope_of_circ_power_equal_power_of_slope]
  have e : (1 + 1/2 : Moves.Fraction) = 3/2 := by constructive_linarith
  rw [e]

/-- Landauer: n bits have 2^n states, 2^n − 1 = 1^(◯n). -/
theorem landauer_states (n : Nat) : 1 + mpow (1 : Moves.Fraction) n = 2 ^ n := by
  rw [slope_of_circ_power_equal_power_of_slope]
  have e : (1 + 1 : Moves.Fraction) = 2 := by constructive_ring
  rw [e]

/-- One cooling step that keeps T above 0 (ratio 1 + a > 0), followed by
    another, still keeps T above 0. -/
theorem cooling_step_pos (a b : Moves.Fraction) (ha : 0 < 1 + a) (hb : 0 < 1 + b) :
    0 < 1 + circ a b := by
  rw [slope_of_circ_equal_product_of_slopes]; exact OrderedFieldFacts.mul_pos ha hb

/-- Unattainability: any finite list of cooling steps, each short of the wall,
    stays short of it. T = 0 is the wall −1, and the circle operation only reaches the
    wall if some step is already on it. -/
theorem unattainable (l : List Moves.Fraction) (h : ∀ x ∈ l, 0 < 1 + x) : 0 < 1 + foldCirc l := by
  rw [slope_of_circ_aggregate_equal_product_of_slopes]
  refine Moves.prodL_property (fun a : Moves.Fraction => 0 < a) OrderedFieldFacts.zero_lt_one (fun _ _ => OrderedFieldFacts.mul_pos) _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx

theorem never_the_wall (l : List Moves.Fraction) (h : ∀ x ∈ l, 0 < 1 + x) : foldCirc l ≠ -1 := by
  intro heq
  have := unattainable l h
  rw [heq] at this
  constructive_linarith

/-- Equipartition: n quadratic degrees of freedom are n half-steps of T.
    If s·s = T/T₀ then 1 + (s − 1)^(◯2m) = (T/T₀)^m. -/
theorem equipartition (s r : Moves.Fraction) (hs : s * s = r) (m : Nat) :
    1 + mpow (s - 1) (2 * m) = r ^ m := by
  rw [slope_of_circ_power_equal_power_of_slope]
  have e : (1 + (s - 1)) = s := by constructive_ring
  rw [e, ← pw_eq_pow, ← pw_eq_pow, pw_mul]
  have e2 : pw s 2 = r := by
    show pw s 0 * s * s = r
    simp only [pw]; constructive_linarith
  rw [e2]

/-! ## 3. Fermions are the cube; bosons are the way back -/

/-- Fermion grand partition function: each mode empty or full (Pauli), so
    Ξ = Π(1 + zᵢ) = 1 + (z₁ ◯ … ◯ zₙ). -/
theorem fermion_lift (l : List Moves.Fraction) : 1 + foldCirc l = prodL (l.map (fun x => 1 + x)) :=
  slope_of_circ_aggregate_equal_product_of_slopes l

/-- …and that is the sum over every corner of the cube: every many-fermion
    state is one corner (one subset of occupied modes). -/
theorem fermion_cube (l : List Moves.Fraction) : 1 + foldCirc l = sumL ((groups l).map prodL) :=
  one_add_foldCirc_eq_corners l

/-- A boson mode: Ξ_B = 1/(1 − z) = 1 + circInv(−z). The excess z/(1 − z)
    is the way back from a negative fermion. -/
theorem boson_mode (z : Moves.Fraction) (h : 1 + -z ≠ 0) : (1 + circInv (-z)) * (1 - z) = 1 := by
  unfold circInv; constructive_arith

/-- Boson–fermion duality, one mode: Ξ_B(z) · Ξ_F(−z) = 1. -/
theorem boson_fermion_dual (z : Moves.Fraction) (h : 1 + -z ≠ 0) :
    circ (circInv (-z)) (-z) = 0 := circInv_circ (-z) h

/-- Fermi function: with Boltzmann odds E = e^x the occupation is 1/(1 + E)
    and t = 1 − 2n = (E − 1)/(E + 1).  Adding energies multiplies odds, and
    then t composes by velocity addition: numerator… -/
theorem fermi_velocity_num (E1 E2 : Moves.Fraction) :
    (E1 - 1) * (E2 + 1) + (E1 + 1) * (E2 - 1) = 2 * (E1 * E2 - 1) := by constructive_ring

/-- …and denominator: (t₁ + t₂)/(1 + t₁t₂) = (E₁E₂ − 1)/(E₁E₂ + 1). -/
theorem fermi_velocity_den (E1 E2 : Moves.Fraction) :
    (E1 + 1) * (E2 + 1) + (E1 - 1) * (E2 - 1) = 2 * (E1 * E2 + 1) := by constructive_ring

/-- Velocity addition (the Fermi function, Ising bonds in parallel, boosts). -/
def vel (u v : Moves.Fraction) : Moves.Fraction := (u + v) / (1 + u * v)

/-- Velocity addition is composing on dials 0 and −1 (page 0.1.9). -/
theorem vel_eq_composeOnTwoDials (u v : Moves.Fraction) : vel u v = composeOnTwoDials 0 (-1) u v := by
  rw [composeOnTwoDials_eq_div, vel]; congr 1 <;> constructive_ring

/-- The two walls ±1 (n = 0 and n = 1, i.e. T = 0⁺ and T = 0⁻) absorb. -/
theorem vel_wall_pos (v : Moves.Fraction) (h : 1 + v ≠ 0) : vel 1 v = 1 := by
  unfold vel; constructive_arith

theorem vel_wall_neg (v : Moves.Fraction) (h : 1 - v ≠ 0) : vel (-1) v = -1 := by
  unfold vel; constructive_arith

/-- Infinite temperature (t = 0, n = 1/2) is the identity, not a wall. -/
theorem vel_identity (v : Moves.Fraction) : vel 0 v = v := by
  unfold vel; constructive_arith

/-! ## 4. Engines, fridges, heat pumps -/

/-- Two engines in series, the second running on the first's waste heat:
    total work / heat in = η₁ ◯[−1] η₂ (the failure-union rule). -/
theorem engine_cascade (Qh e1 e2 : Moves.Fraction) :
    e1 * Qh + e2 * (Qh - e1 * Qh) = circK (-1) e1 e2 * Qh := by
  unfold circK; constructive_ring

/-- Carnot: η(Th,Tc) = η(Th,Tm) ◯[−1] η(Tm,Tc); the lift 1 − η is Tc/Th. -/
theorem carnot_series (h m c : Moves.Fraction) (hm : m ≠ 0) :
    1 - c / h = circK (-1) (1 - m / h) (1 - c / m) := by
  rw [circK_neg_one_one_sub]; constructive_arith

/-- The k = −1 wall is the perfect engine: one perfect stage makes all perfect. -/
theorem perfect_stage (e : Moves.Fraction) : circK (-1) 1 e = 1 :=
  (Moves.yield_composition_with_absorbing_element_equal_absorbing_element
    (show 1 + -1 * 1 = (0 : Moves.Fraction) by constructive_ring) e).1

/-- Two fridges in cascade (the second pumps the first's rejected heat):
    work per unit of cold heat u = W/Qc composes by the plain circle operation. -/
theorem fridge_cascade (Qc u1 u2 : Moves.Fraction) :
    u1 * Qc + u2 * (Qc + u1 * Qc) = circ u1 u2 * Qc := by
  unfold circ; constructive_ring

/-- Running an engine backwards is the circle inverse:
    u = η/(1 − η) = circInv(−η). -/
theorem reverse_is_inverse (eta : Moves.Fraction) :
    eta / (1 - eta) = circInv (-eta) := by
  unfold circInv; constructive_arith

/-- …so 1 + u is the reciprocal of the engine's lift 1 − η. -/
theorem fridge_lift (eta : Moves.Fraction) (h : 1 - eta ≠ 0) :
    (1 + eta / (1 - eta)) * (1 - eta) = 1 := by constructive_arith

/-- Carnot fridge: 1 + u = Th/Tc. -/
theorem carnot_fridge (h c : Moves.Fraction) (hc : c ≠ 0) : 1 + (h - c) / c = h / c := by constructive_arith

/-- Curzon–Ahlborn (efficiency at maximum power): with s·s = Tc/Th,
    η_CA = 1 − s and η_C = 1 − s·s.  Two CA steps make one Carnot step:
    η_C = η_CA ◯[−1] η_CA.  CA is the half-step of the k = −1 climb. -/
theorem curzon_ahlborn_half (s : Moves.Fraction) : circK (-1) (1 - s) (1 - s) = 1 - s * s :=
  circK_neg_one_one_sub s s

-- `ratio_series`: same statement as `InfoFused.gini_simpson`, kept there (one proof per fact, Dec 17, 2026).

/-- The second law composes: stages below their Carnot bounds (1 − ηᵢ ≥ rᵢ,
    rᵢ = T_out/T_in ≥ 0) make a cascade below the overall bound 1 − r₁r₂. -/
theorem second_law_composes (e1 e2 r1 r2 : Moves.Fraction) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (b1 : r1 ≤ 1 - e1) (b2 : r2 ≤ 1 - e2) : circK (-1) e1 e2 ≤ 1 - r1 * r2 := by
  have h := Moves.Shortcuts.mul_le_mul' h1 h2 b1 b2
  rw [← one_sub_circK_neg_one] at h; constructive_linarith

/-! ## 5. Tsallis: the q-sum is the circle operation with k = 1 − q -/

theorem map_mul_map (f : Moves.Fraction → Moves.Fraction) (hf : ∀ u v, f (u * v) = f u * f v) (x : Moves.Fraction)
    (ys : List Moves.Fraction) :
    (ys.map (fun y => x * y)).map f = (ys.map f).map (fun y => f x * y) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons]; rw [hf, ih]

theorem outer_map (f : Moves.Fraction → Moves.Fraction) (hf : ∀ u v, f (u * v) = f u * f v) (xs ys : List Moves.Fraction) :
    (outer xs ys).map f = outer (xs.map f) (ys.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [outer, List.map_cons, List.map_append]; rw [map_mul_map f hf, ih]

/-- Power sums of independent sources multiply (f = x ↦ x^q is multiplicative). -/
theorem power_sum_multiplies (f : Moves.Fraction → Moves.Fraction) (hf : ∀ u v, f (u * v) = f u * f v)
    (xs ys : List Moves.Fraction) :
    sumL ((outer xs ys).map f) = sumL (xs.map f) * sumL (ys.map f) := by
  rw [outer_map f hf, outer_sum]

/-- Tsallis pseudo-additivity: if 1 + k·S is the power sum for A, for B and for
    the pair (whose power sum is the product), then S_AB = S_A ◯[k] S_B. -/
theorem tsallis_composes (k SA SB SAB PA PB : Moves.Fraction) (hk : k ≠ 0)
    (hA : 1 + k * SA = PA) (hB : 1 + k * SB = PB) (hAB : 1 + k * SAB = PA * PB) :
    SAB = circK k SA SB := by
  have := slope_of_circK_equal_product_of_slopes k SA SB
  have e : k * SAB = k * circK k SA SB := by constructive_arith
  have e2 : SAB = (k * SAB) / k := by constructive_arith
  rw [e2, e]; constructive_arith

/-- The q-logarithm ln_q u = (u^k − 1)/k obeys ln_q(uv) = ln_q u ◯[k] ln_q v. -/
theorem qlog_qsum (f : Moves.Fraction → Moves.Fraction) (hf : ∀ u v, f (u * v) = f u * f v) (k u v : Moves.Fraction)
    (hk : k ≠ 0) :
    (f (u * v) - 1) / k = circK k ((f u - 1) / k) ((f v - 1) / k) := by
  rw [hf]; unfold circK; constructive_arith

-- `renyi_adds` (Rényi entropy log(1 + k·S)/k adds): same statement as `InfoFused.linearize`, kept there (one proof per fact, Dec 17, 2026).

/-! ## 6. The Ising chain: series is parity, parallel is velocity, duality is the lens -/

/-- Summing out the middle spin of two bonds (X = e^{2K}): the "agree" weight
    minus the "disagree" weight is (X₁ − 1)(X₂ − 1)… -/
theorem decimation_num (X1 X2 : Moves.Fraction) : (X1 * X2 + 1) - (X1 + X2) = (X1 - 1) * (X2 - 1) := by
  constructive_ring

/-- …and their sum is (X₁ + 1)(X₂ + 1), so tanh K' = tanh K₁ · tanh K₂. -/
theorem decimation_den (X1 X2 : Moves.Fraction) : (X1 * X2 + 1) + (X1 + X2) = (X1 + 1) * (X2 + 1) := by
  constructive_ring

-- `ising_series`: same statement as `InfoFused.bsc_polarization`, kept there (one proof per fact, Dec 17, 2026).

/-- The lens of velocity addition, M(t) = (1 − t)/(1 + t). -/
def lens {K : Type} [Lean.Grind.Field K] (t : K) : K := (1 - t) / (1 + t)

/-- The lens turns velocity addition (bonds in parallel) into multiplication
    (bonds in series): polynomial form. -/
theorem lens_num (u v : Moves.Fraction) : (1 + u * v) - (u + v) = (1 - u) * (1 - v) := by constructive_ring
theorem lens_den (u v : Moves.Fraction) : (1 + u * v) + (u + v) = (1 + u) * (1 + v) := by constructive_ring

theorem lens_vel (u v : Moves.Fraction) (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) (huv : 1 + u * v ≠ 0) :
    lens (vel u v) = lens u * lens v := by
  unfold lens vel
  have e1 : 1 - (u + v) / (1 + u * v) = (1 - u) * (1 - v) / (1 + u * v) := by constructive_arith
  have e2 : 1 + (u + v) / (1 + u * v) = (1 + u) * (1 + v) / (1 + u * v) := by constructive_linarith
  rw [e1, e2]; constructive_arith

/-- Kramers–Wannier duality t ↦ e^{−2K} = M(tanh K) is an involution. -/
theorem lens_involution (t : Moves.Fraction) (h : 1 + t ≠ 0) : lens (lens t) = t := by
  unfold lens
  have e1 : 1 - (1 - t) / (1 + t) = 2 * t / (1 + t) := by constructive_arith
  have e2 : 1 + (1 - t) / (1 + t) = 2 / (1 + t) := by constructive_linarith
  rw [e1, e2]; constructive_arith

/-- The self-dual point (2D Ising critical point, tanh K_c = √2 − 1) is the
    fixed point of the lens: any t with t² + 2t − 1 = 0. Over any field, since no fraction solves it;
    `lens_fixed_point_witness` is a point that does. -/
theorem lens_fixed_point {K : Type} [Lean.Grind.Field K] (t : K) (h : 1 + t ≠ 0) (ht : t * t + 2 * t - 1 = 0) :
    lens t = t := by
  unfold lens; constructive_arith

/-- **`lens_fixed_point` is not empty:** 16 among the whole numbers that wrap round 41 (16² + 2·16 = 1) is its own
    lens image. -/
theorem lens_fixed_point_witness : ∃ t : WrapAroundField.Wrap41, 1 + t ≠ 0 ∧ t * t + 2 * t - 1 = 0 ∧ lens t = t :=
  ⟨16, by decide, by decide, lens_fixed_point 16 (by decide) (by decide)⟩

/-- A Doppler factor D² = (1 + β)/(1 − β) is the reciprocal of the lens, so
    temperature ratios of boosted blackbody light multiply as boosts add. -/
theorem doppler_is_lens (bb : Moves.Fraction) (h1 : 1 + bb ≠ 0) (h2 : 1 - bb ≠ 0) :
    lens bb * ((1 + bb) / (1 - bb)) = 1 := by
  unfold lens; constructive_arith

/-! ## 7. Gray plates and Stokes' pile: a law on the border parabola -/

/-- Reflectance of two non-absorbing plates (Stokes 1862), equivalently
    1 − effective emissivity of two gray plates. -/
def stokes (a b : Moves.Fraction) : Moves.Fraction := (a + b - 2 * a * b) / (1 - a * b)

/-- Two plates compose on dials −2 and 1 (page 0.1.9). -/
theorem stokes_eq_composeOnTwoDials (a b : Moves.Fraction) : stokes a b = composeOnTwoDials (-2) 1 a b := by
  rw [composeOnTwoDials_eq_div, stokes]; congr 1 <;> constructive_ring

theorem stokes_identity (a : Moves.Fraction) : stokes a 0 = a := by
  unfold stokes; constructive_arith

/-- A perfect mirror (R = 1) is the wall. -/
theorem stokes_wall (b : Moves.Fraction) (h : 1 - b ≠ 0) : stokes 1 b = 1 := by
  unfold stokes; constructive_arith

/-- The lens N(R) = R/(1 − R) = 1/ε − 1: polynomial pieces… -/
theorem stokes_num (a b : Moves.Fraction) : a * (1 - b) + b * (1 - a) = a + b - 2 * a * b := by constructive_ring
theorem stokes_den (a b : Moves.Fraction) : (1 - a * b) - (a + b - 2 * a * b) = (1 - a) * (1 - b) := by constructive_ring

/-- …so N turns the operation into plain addition (addition in disguise). -/
theorem stokes_additive (a b : Moves.Fraction) (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0) (hab : 1 - a * b ≠ 0) :
    stokes a b / (1 - stokes a b) = a / (1 - a) + b / (1 - b) := by
  unfold stokes
  have e : 1 - (a + b - 2 * a * b) / (1 - a * b) = (1 - a) * (1 - b) / (1 - a * b) := by constructive_arith
  rw [e]; constructive_arith

/-- The rate 1 + k·x + q·x² at (k, q) = (−2, 1) is (1 − x)²: one double wall. -/
theorem stokes_double_wall (x : Moves.Fraction) : 1 + (-2) * x + 1 * x * x = (1 - x) * (1 - x) := by constructive_ring

theorem stokes_on_border : (-2 : Moves.Fraction) * (-2) - 4 * 1 = 0 := by constructive_ring

/-- n identical plates: Rₙ = nR/(1 + (n − 1)R) has N(Rₙ) = n·N(R), so n
    radiation shields cut the heat by 1/(n + 1), not exponentially. -/
theorem shields (n r : Moves.Fraction) (h1 : 1 - r ≠ 0) (h2 : 1 + (n - 1) * r ≠ 0) :
    (n * r / (1 + (n - 1) * r)) / (1 - n * r / (1 + (n - 1) * r)) = n * (r / (1 - r)) := by
  have e : 1 - n * r / (1 + (n - 1) * r) = (1 - r) / (1 + (n - 1) * r) := by constructive_arith
  rw [e]; constructive_arith

/-! ## 8. Lee–Yang: bonds are circle-operation squares with dial k -/

/-- At infinite temperature (a = 1) a bond's Lee–Yang square is the plain
    circle-operation square. -/
theorem bond_infinite_T (x y : Moves.Fraction) : 1 + 1 * x + 1 * y + x * y = 1 + circ x y := by
  unfold circ; constructive_ring

/-- At zero temperature (a = 0) only the diagonal corners survive. -/
theorem bond_zero_T (x y : Moves.Fraction) : 1 + 0 * x + 0 * y + x * y = 1 + x * y := by constructive_ring

/-- Two spins, ferromagnetic (0 ≤ a < 1): Z = 1 + 2az + z² has no real zero. -/
theorem two_spin_no_real_zero (a z : Moves.Fraction) (h0 : 0 ≤ a) (h1 : a < 1) :
    0 < 1 + 2 * a * z + z * z := by
  have hs := OrderedFieldFacts.mul_self_nonneg (z + a)
  have hp := OrderedFieldFacts.mul_pos (show (0 : Moves.Fraction) < 1 - a by constructive_linarith) (show (0 : Moves.Fraction) < 1 + a by constructive_linarith)
  constructive_linarith

/-- Three spins in a chain with bond weights a, b (a = e^{−2βJ}), summed state
    by state (z counts up-spins).  The middle coefficients are a ◯ b. -/
def chain3 (a b z : Moves.Fraction) : Moves.Fraction :=
  1                                       -- no spin up
  + (a + a * b + b) * z                   -- {1}, {2}, {3}
  + (b + a + a * b) * (z * z)             -- {1,2}, {2,3}, {1,3}
  + z * z * z                             -- all up

theorem chain3_circ (a b z : Moves.Fraction) :
    chain3 a b z = 1 + circ a b * z + circ a b * (z * z) + z * z * z := by
  unfold chain3 circ; constructive_ring

/-- It factors as (1 + z)(1 + (m − 1)z + z²) with m = a ◯ b. -/
theorem chain3_factor (m z : Moves.Fraction) :
    1 + m * z + m * (z * z) + z * z * z = (1 + z) * (1 + (m - 1) * z + z * z) := by constructive_ring

/-- Ferromagnetic bonds (0 ≤ a, b ≤ 1) give 0 ≤ a ◯ b ≤ 3, so the quadratic's
    discriminant (m − 1)² − 4 = (m − 3)(m + 1) ≤ 0: its zeros lie on the unit
    circle (the turning country), as Lee–Yang says. -/
theorem chain3_ferro_bound (a b : Moves.Fraction) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ circ a b ∧ circ a b ≤ 3 := by
  have s := slope_of_circ_equal_product_of_slopes a b
  have low := Moves.Shortcuts.mul_le_mul' (show (0 : Moves.Fraction) ≤ 1 by constructive_linarith)
    (show (0 : Moves.Fraction) ≤ 1 by constructive_linarith) (show 1 ≤ 1 + a by constructive_linarith)
    (show 1 ≤ 1 + b by constructive_linarith)
  have high := Moves.Shortcuts.mul_le_mul' (show (0 : Moves.Fraction) ≤ 1 + a by constructive_linarith)
    (show (0 : Moves.Fraction) ≤ 1 + b by constructive_linarith) (show 1 + a ≤ 2 by constructive_linarith)
    (show 1 + b ≤ 2 by constructive_linarith)
  rw [← s] at low high
  constructor <;> constructive_linarith

theorem chain3_disc (a b : Moves.Fraction) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (circ a b - 1) * (circ a b - 1) - 4 ≤ 0 := by
  obtain ⟨l, u⟩ := chain3_ferro_bound a b ha0 ha1 hb0 hb1
  have h := OrderedFieldFacts.mul_nonneg (show (0 : Moves.Fraction) ≤ 3 - circ a b by constructive_linarith)
    (show (0 : Moves.Fraction) ≤ circ a b + 1 by constructive_linarith)
  constructive_linarith

/-! ## 9. Wick rotation is a change of units by i -/

/-- With i·i = −1, the operation at (k, q) read in units i·a is the operation at (i·k, −q):
    numerator…
    The identity holds for every i, so it takes no hypothesis on i (the Dec 8, 2026 review found the old
    i·i = −1 hypothesis vacuous over ℚ; dropped Dec 17, 2026, as the Mathlib copy does). -/
theorem wick_num (i k a b : Moves.Fraction) :
    i * a + i * b + k * (i * a) * (i * b) = i * (a + b + (i * k) * a * b) := by constructive_ring

-- …and denominator: `wick_den` (1 − q·(i·a)·(i·b) = 1 − (−q)·a·b when i·i = −1): same statement as
-- `ShapeDependencies.turn_den`, kept there (one proof per fact, Dec 25, 2026).
-- On the k = 0 axis thermal tanh addition (two walls) becomes quantum tan addition (a turn). It is stated over any
-- commutative ring, since no fraction i has i·i = −1; `wick_den_witness` is a number that does.

/-- **The denominator's condition can be met** (`ShapeDependencies.turn_den` is not empty): 9 among the whole numbers that wrap round 41 has 9·9 = −1, and the identity holds
    there for every q, a and b. -/
theorem wick_den_witness : ∃ i : WrapAroundField.Wrap41,
    i * i = -1 ∧ ∀ q a b, 1 - q * (i * a) * (i * b) = 1 - (-q) * a * b :=
  ⟨9, by decide, fun q a b => ShapeDependencies.turn_den 9 q a b (by decide)⟩

/-! ## 10. Fluctuation theorems and chemistry -/

/-- Jarzynski: for independent processes the averages ⟨e^{−βW}⟩ multiply
    (weights times probabilities form a grid), so ⟨e^{−βW}⟩ − 1 combines by the circle operation. -/
theorem jarzynski_composes (xs ys : List Moves.Fraction) :
    sumL (outer xs ys) - 1 = circ (sumL xs - 1) (sumL ys - 1) := by
  rw [outer_sum]; unfold circ; constructive_ring

-- `hess` (Hess's law): same statement as `ThermoFused.partition_square`, kept there (one proof per fact, Dec 17, 2026).

end ThermoFused
