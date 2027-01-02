/-
  Special relativity's velocity addition in Fused Hyperoperation Algebra
  ======================================================================

  Companion page and checks: ../index.html, ../checks.py (37 checks).
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base and
  Topics.Lean_5_2_1__Thermodynamics (reuses its `vel` and `lens`). Compiled against the
  shared library when it was written.

  LIBRARY NOTE: copied from relativity/lean/Relativity.lean (Nov 25). Four
  theorems stated exactly what a library theorem already states, so they were
  removed and a comment names the library theorem in each place: lift_num
  (ThermoFused.lens_den), lift_den (ThermoFused.lens_num), light_absorbs
  (ThermoFused.vel_wall_pos) and circ_wall (CircleOp.neg_one_absorbs). Nothing
  else changed.

  Speeds are in units of light (c = 1); `velC` keeps c and shows that is only
  a change of units. Velocity addition u ⊕ v = (u + v)/(1 + uv).

    1. The circle operation (called mult-add before 1.0) in disguise: with d(u) = 2u/(1 − u) (Doppler factor squared,
       minus 1), d(u ⊕ v) = d(u) ◯ d(v). The lift 1 + d is (1 + u)/(1 − u).
    2. Light is the wall: 1 ⊕ v = 1, and d sends −1 to the circle operation's wall −1.
       Below light stays below light.
    3. n equal kicks: 1 + d(u ⊕ … ⊕ u) = (1 + d(u))ⁿ, the circle power.
    4. The geometry: a boost [[1, u], [u, 1]] multiplies as boosts add; on the
       light-cone axes it is the squeeze (1 + u, 1 − u), whose ratio is the lift;
       it keeps the hyperbola T² − X² up to the factor 1 − u².
    5. The landscape: no corner (k = 0), third layer −1/c² (q), walls ±c.
    6. The rungs in natural units: rung s = t² sits at (2t, t² − 1), the
       parabola from velocity addition (t = 0) to the circle operation at k = 2 (t = 1).

  What Lean does not check: tanh, artanh and exp (rapidity). Rapidity enters
  as "the ruler that turns the lift's multiplication into addition"; the real
  identities are in ../checks.py.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import CausalComposition.Topics.Lean_5_2_1__Thermodynamics
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Relativity
open CircleOp ThermoFused

/-! ## 1. The circle operation in disguise -/

/-- The circle-operation variable of a speed: Doppler factor squared minus 1. -/
def dop (u : Moves.Fraction) : Moves.Fraction := 2 * u / (1 - u)

/-- Its lift is the Doppler factor squared (Bondi's k²). -/
theorem dop_lift (u : Moves.Fraction) (h : 1 - u ≠ 0) : 1 + dop u = (1 + u) / (1 - u) := by
  unfold dop; constructive_arith

/- Polynomial core: (1 + uv) + (u + v) = (1 + u)(1 + v) is ThermoFused.lens_den
   (was lift_num), and (1 + uv) − (u + v) = (1 − u)(1 − v) is ThermoFused.lens_num
   (was lift_den). -/

/-- **Velocity addition is the circle operation in disguise**: d(u ⊕ v) = d(u) ◯ d(v). -/
theorem velocity_addition_equal_composition_through_squared_light_shift (u v : Moves.Fraction) (hu : 1 - u ≠ 0) (hv : 1 - v ≠ 0) (huv : 1 + u * v ≠ 0) :
    dop (vel u v) = circ (dop u) (dop v) := by
  have e : 1 - vel u v = (1 - u) * (1 - v) / (1 + u * v) := by unfold vel; constructive_arith
  have e' : 1 + vel u v = (1 + u) * (1 + v) / (1 + u * v) := by unfold vel; constructive_arith
  have h : 1 - vel u v ≠ 0 := by
    rw [e, OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.mul_ne_zero hu hv) (OrderedFieldFacts.inv_ne_zero huv)
  apply eq_circ_of_one_add_eq_mul
  rw [dop_lift _ h, dop_lift u hu, dop_lift v hv, e, e']; constructive_field

/-- The way back: u = d/(2 + d). -/
theorem dop_back (u : Moves.Fraction) (h : 1 - u ≠ 0) : dop u / (2 + dop u) = u := by
  unfold dop
  have e : 2 + 2 * u / (1 - u) = 2 / (1 - u) := by constructive_arith
  rw [e]; constructive_arith

/-- c is only units: (u ⊕_c v)/c = (u/c) ⊕ (v/c). -/
def velC (c u v : Moves.Fraction) : Moves.Fraction := (u + v) / (1 + u * v / (c * c))

/-- In units where light goes at c, adding velocities is composing on dials 0 and −1/c² (page 0.1.9). -/
theorem velC_eq_composeOnTwoDials (c u v : Moves.Fraction) : velC c u v = composeOnTwoDials 0 (-1 / (c * c)) u v := by
  rw [composeOnTwoDials_eq_div, velC]; congr 1
  · constructive_ring
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring

theorem velC_units (c u v : Moves.Fraction) (hc : c ≠ 0) :
    velC c u v / c = vel (u / c) (v / c) := by
  unfold velC vel
  have e : u / c * (v / c) = u * v / (c * c) := by constructive_arith
  rw [e]; constructive_linarith

/-! ## 2. Light is the wall -/

/- Light absorbs, as −1 does in the circle operation: 1 ⊕ v = 1 is ThermoFused.vel_wall_pos
   (was light_absorbs), and −1 ◯ b = −1 is CircleOp.neg_one_absorbs (was
   circ_wall). -/

/-- d carries the light wall −1 onto the circle operation's wall −1. -/
theorem dop_wall : dop (-1) = -1 := by unfold dop; constructive_arith

/-- How far below light: 1 − u ⊕ v = (1 − u)(1 − v)/(1 + uv). -/
theorem gap_to_light (u v : Moves.Fraction) (h : 1 + u * v ≠ 0) :
    1 - vel u v = (1 - u) * (1 - v) / (1 + u * v) := by
  unfold vel; constructive_arith

/-- Two speeds under light, both forward, add to a speed under light. -/
theorem under_light (u v : Moves.Fraction) (hu0 : 0 ≤ u) (hu : u < 1) (hv0 : 0 ≤ v) (hv : v < 1) :
    vel u v < 1 := by
  have hd : 0 < 1 + u * v := by
    have := OrderedFieldFacts.mul_nonneg hu0 hv0; constructive_linarith
  have hn : 0 < (1 - u) * (1 - v) := OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)
  unfold vel
  exact OrderedFieldFacts.div_lt_of_lt_mul hd (by constructive_linarith)

/-! ## 3. n equal kicks: the circle power -/

/-- Kick n times with speed u. -/
def kicks : Nat → Moves.Fraction → Moves.Fraction
  | 0, _ => 0
  | n + 1, u => vel (kicks n u) u

mutual
/-- Numerator and denominator of n kicks. -/
def kN : Nat → Moves.Fraction → Moves.Fraction
  | 0, _ => 0
  | n + 1, u => kN n u + u * kD n u
def kD : Nat → Moves.Fraction → Moves.Fraction
  | 0, _ => 1
  | n + 1, u => kD n u + u * kN n u
end

/-- The lift of n kicks splits: D + N = (1 + u)ⁿ and D − N = (1 − u)ⁿ. -/
theorem kicks_plus (n : Nat) (u : Moves.Fraction) : kD n u + kN n u = (1 + u) ^ n := by
  induction n with
  | zero => simp only [kD, kN, OrderedFieldFacts.pow_zero]; constructive_ring
  | succ n ih => simp only [kD, kN, OrderedFieldFacts.pow_succ]; constructive_arith

theorem kicks_minus (n : Nat) (u : Moves.Fraction) : kD n u - kN n u = (1 - u) ^ n := by
  induction n with
  | zero => simp only [kD, kN, OrderedFieldFacts.pow_zero]; constructive_ring
  | succ n ih => simp only [kD, kN, OrderedFieldFacts.pow_succ]; constructive_arith

/-- One more kick in the numerator/denominator form is velocity addition. -/
theorem kick_step (n : Nat) (u : Moves.Fraction) (hD : kD n u ≠ 0) (h2 : kD n u + u * kN n u ≠ 0) :
    vel (kN n u / kD n u) u = kN (n + 1) u / kD (n + 1) u := by
  unfold vel; simp only [kN, kD]
  have e1 : kN n u / kD n u + u = (kN n u + u * kD n u) / kD n u := by constructive_arith
  have e2 : 1 + kN n u / kD n u * u = (kD n u + u * kN n u) / kD n u := by constructive_arith
  rw [e1, e2]
  constructive_arith

/-- **n kicks lift to the circle power**: (D + N)/(D − N) = ((1 + u)/(1 − u))ⁿ. -/
theorem kicks_lift (n : Nat) (u : Moves.Fraction) :
    (kD n u + kN n u) * (1 - u) ^ n = (kD n u - kN n u) * (1 + u) ^ n := by
  rw [kicks_plus, kicks_minus]; constructive_ring

/-! ## 4. The geometry: boosts, squeezes and the hyperbola -/

/-- Unnormalized boost [[1, u], [u, 1]]. -/
def boost (u : Moves.Fraction) : TwoByTwoMatrix Moves.Fraction := ⟨1, u, u, 1⟩

/-- The product of two boosts, entry by entry: 1 + uv on the diagonal and u + v off it. Where 1 + uv ≠ 0 this is
    (1 + uv)·B(u ⊕ v), so boosts multiply as speeds velocity-add. -/
theorem product_of_boosts_equal_matrix_with_entries_one_plus_product_and_sum (u v : Moves.Fraction) :
    TwoByTwoMatrix.mul (boost u) (boost v) = ⟨1 + u * v, u + v, u + v, 1 + u * v⟩ := by
  simp only [TwoByTwoMatrix.mul, boost, TwoByTwoMatrix.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

theorem boost_mul_vel (u v : Moves.Fraction) (h : 1 + u * v ≠ 0) :
    (1 + u * v) * vel u v = u + v := by unfold vel; constructive_arith

/-- On the light-cone axes P = T + X, M = T − X a boost is a squeeze. -/
theorem squeeze_plus (u T X : Moves.Fraction) : (T + u * X) + (X + u * T) = (1 + u) * (T + X) := by constructive_ring
theorem squeeze_minus (u T X : Moves.Fraction) : (T + u * X) - (X + u * T) = (1 - u) * (T - X) := by constructive_ring

/-- The squeeze ratio is the lift 1 + d. -/
theorem squeeze_ratio (u : Moves.Fraction) (h : 1 - u ≠ 0) : (1 + u) / (1 - u) = 1 + dop u :=
  (dop_lift u h).symm

/-- The hyperbola: T'² − X'² = (1 − u²)(T² − X²), and T² − X² = P·M. -/
theorem hyperbola (u T X : Moves.Fraction) :
    (T + u * X) * (T + u * X) - (X + u * T) * (X + u * T)
      = (1 - u * u) * (T * T - X * X) := by constructive_ring

theorem hyperbola_cone (T X : Moves.Fraction) : T * T - X * X = (T + X) * (T - X) := by constructive_ring

/-- The light cone is fixed: a ray with T = X (or T = −X) stays one. -/
theorem cone_fixed (u T X : Moves.Fraction) (h : T - X = 0) : (T + u * X) - (X + u * T) = 0 := by
  rw [squeeze_minus, h]; constructive_ring

theorem cone_fixed' (u T X : Moves.Fraction) (h : T + X = 0) : (T + u * X) + (X + u * T) = 0 := by
  rw [squeeze_plus, h]; constructive_ring

/-! ## 5. The landscape: no corner, a bent third layer, walls at ±c -/

/-- The landscape law (a + b + k·ab)/(1 − q·ab) at k = 0, q = −1/c² is velocity addition. -/
theorem landscape_point (c a b : Moves.Fraction) :
    (a + b + 0 * a * b) / (1 - (-(1 / (c * c))) * a * b) = (a + b) / (1 + a * b / (c * c)) := by
  rw [show (a + b + 0 * a * b) = a + b by constructive_ring,
    show 1 - (-(1 / (c * c))) * a * b = 1 + a * b / (c * c) by
      simp only [OrderedFieldFacts.div_def]; constructive_ring]

/-- Its walls 1 + k·a + q·a² = (1 − a/c)(1 + a/c): the light cone. -/
theorem landscape_walls (c a : Moves.Fraction) (hc : c ≠ 0) :
    1 + 0 * a + (-(1 / (c * c))) * a * a = (1 - a / c) * (1 + a / c) := by constructive_arith

/-- The corner tax: w = u ⊕ v satisfies w = u + v − u·v·w. -/
theorem corner_tax (u v : Moves.Fraction) (h : 1 + u * v ≠ 0) :
    vel u v = u + v - u * v * vel u v := by
  unfold vel; constructive_arith

/-! ## 6. The rungs in natural units -/

/-- Rung s's third-layer dot is (s, s(s − 1)/4). In units λ the dot moves to
    (λk, λ²q). With s = t² and λ = 2/t it lands at (2t, t² − 1). -/
theorem rung_natural_k (t : Moves.Fraction) (ht : t ≠ 0) : (2 / t) * (t * t) = 2 * t := by constructive_arith

theorem rung_natural_q (t : Moves.Fraction) (ht : t ≠ 0) :
    (2 / t) * (2 / t) * ((t * t) * (t * t - 1) / 4) = t * t - 1 := by constructive_arith

/-- That curve is the border parabola moved down by 1: q = k²/4 − 1. -/
theorem rung_parabola (t : Moves.Fraction) : (2 * t) * (2 * t) / 4 - 1 = t * t - 1 := by constructive_linarith

/-- Its walls factor: 1 + 2t·a + (t² − 1)a² = (1 + (1 + t)a)(1 − (1 − t)a). -/
theorem rung_walls (t a : Moves.Fraction) :
    1 + 2 * t * a + (t * t - 1) * a * a = (1 + (1 + t) * a) * (1 - (1 - t) * a) := by constructive_ring

/-- t = 0: walls ±1, velocity addition. -/
theorem rung_zero_is_velocity (a : Moves.Fraction) :
    1 + 2 * 0 * a + (0 * 0 - 1) * a * a = (1 + a) * (1 - a) := by constructive_ring

/-- t = 1: one wall at −1/2, the other at infinity: the circle operation at weight 2. -/
theorem rung_one_is_multadd (a : Moves.Fraction) :
    1 + 2 * 1 * a + (1 * 1 - 1) * a * a = 1 + 2 * a := by constructive_ring

/-- In raw units rung s = t² has walls −2/(t(1 + t)) and 2/(t(1 − t)): a speed
    limit near 2/√s as s → 0, light speed growing to infinity at plain addition. -/
theorem rung_raw_walls (t a : Moves.Fraction) :
    4 * (1 + (t * t) * a + (t * t) * (t * t - 1) / 4 * a * a)
      = (2 + t * (1 + t) * a) * (2 - t * (1 - t) * a) := by constructive_linarith

end Relativity
