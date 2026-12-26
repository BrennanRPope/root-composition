/-
  1.2.5 The growth dial
  =====================

  Companion: topics/1__dials/1_2_5__growth-dial/README.md, checks.py and figures.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `constructive_ring` does the ring arithmetic.

  The question this page takes up: exponential growth, and dials that show different functions as
  they turn; zero, one, infinity and time on one dial. The growth curve at dial k is
  Z_k(t) = (1 + k·t)^(1/k): a line at k = 1, a polynomial of degree m at k = 1/m, e^t at k = 0, and a
  curve that blows up in finite time for k < 0. What is proved here, over any commutative ring
  (the wall statement over a field):

    1. Geometry, one step (`stretch_about_wall`): every step of the operation is a stretch about the wall
       w = −1/k (k·w = −1) by the factor 1 + k·a. At k = 0 the factor is 1 and the step is a
       translation (`translate_at_zero`): the centre has run off to infinity.
    2. Dynamics, many steps (`wpow_from_wall`): n steps of the same a stretch the distance from the
       wall by (1 + k·a)^n, which is compounding. At k = 0, n steps add n·a (`wpow_at_zero`): linear.
    3. The curve's own clock (`clock_pow`, `periods_pow`): for k = 1/m, Z = (1 + k·t)^m, and
       Z(s ∘ₖ t) = Z(s)·Z(t); n periods of a give Z(a)^n. Each curve is exponential in a clock
       whose ticks combine by the operation; only k = 0 is exponential in a clock whose ticks add.
    4. The wall is where size reaches zero (`size_zero_at_wall`), or, on the blow-up side where
       Z = 1/(1 + |k|t)^m, where size has no finite value (`no_size_at_wall`).
    5. The rungs at t = 0 (`rung`): the n-th derivative of Z_k at 0 is ∏_{j<n} (1 − j·k). Every
       rung is 1 at k = 0 (`rung_at_zero`, e^t); the line stops after its slope at k = 1
       (`rung_line_stops`); at k = −1 the rungs are n! (`rung_at_neg_one`, the geometric series
       1/(1 − t)). The same factor 1 − n·k is what one more derivative of the flow y′ = y^(1 − k)
       brings down; that step is checked symbolically in checks.py, not here.

  What is not proved here: real powers and limits (core Lean has no real numbers): the curve for
  k not of the form ±1/m, e^t as the k → 0 limit, the continuous-compounding limit, the radius of
  convergence, the flow itself and every numerical claim. Those are checked in checks.py.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace GrowthDial

open Lean.Grind
open CircleOp

set_option linter.unusedSectionVars false

section Ring
variable {R : Type} [CommRing R]

/-- One step of the operation is a stretch about the wall w (k·w = −1) by the factor 1 + k·a. -/
theorem stretch_about_wall (k a x w : R) (hw : k * w = -1) :
    circK k a x - w = (1 + k * a) * (x - w) := by
  have wall : circK k a w = w :=
    (Moves.yield_composition_with_absorbing_element_equal_absorbing_element
      (show 1 + k * w = 0 by rw [hw]; constructive_ring) a).2
  calc circK k a x - w = circK k a x - circK k a w := by rw [wall]
    _ = ((1 + k * a) * x + a) - ((1 + k * a) * w + a) := by
      rw [Moves.compose_apply k a x, Moves.compose_apply k a w]; rfl
    _ = (1 + k * a) * (x - w) := by constructive_ring

/-- At k = 0 every step moves every point by the same amount a: a translation. -/
theorem translate_at_zero (a x : R) : circK 0 a x - x = a := by
  unfold circK; constructive_ring

/-- n steps of a, measured from the wall, stretch by (1 + k·a)^n: compounding. -/
theorem wpow_from_wall (k a w : R) (hw : k * w = -1) (n : Nat) :
    wpow k a n - w = (1 + k * a) ^ n * (0 - w) := by
  rw [← slope_of_circK_power_equal_power_of_slope]
  calc wpow k a n - w = 0 - w - -1 * wpow k a n := by constructive_ring
    _ = 0 - w - k * w * wpow k a n := by rw [hw]
    _ = _ := by constructive_ring

/-- The whole number n as an element of the ring: 1 + 1 + … + 1. -/
def natR : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

/-- At k = 0, n steps of a add up to n·a: the line. -/
theorem wpow_at_zero (a : R) (n : Nat) : wpow 0 a n = natR n * a := by
  have t := Moves.running_sum_telescopes 1 (wpow 0 a) (fun n => a) (fun n => natR n * a) rfl (fun _ => circK_weight_zero _ _)
    (fun n => by simp only [natR]; constructive_ring) n
  simp only [natR] at t; rw [← t]; constructive_ring

-- `mul_pow'` (Powers spread over a product): same statement as `OrderedFieldFacts.mul_pow`, kept there (one proof per fact, Dec 17, 2026).

/-- The curve's own clock (k = 1/m, Z(t) = (1 + k·t)^m): Z(s ∘ₖ t) = Z(s)·Z(t). -/
theorem clock_pow (k s t : R) (m : Nat) :
    (1 + k * circK k s t) ^ m = (1 + k * s) ^ m * (1 + k * t) ^ m := by
  rw [slope_of_circK_equal_product_of_slopes, OrderedFieldFacts.mul_pow]

/-- n periods of a multiply the size by Z(a) each time: Z(a^(∘ₖ n)) = Z(a)^n. -/
theorem periods_pow (k a : R) (m n : Nat) :
    (1 + k * wpow k a n) ^ m = ((1 + k * a) ^ m) ^ n := by
  rw [slope_of_circK_power_equal_power_of_slope]
  exact Moves.map_pow (fun x => x ^ m) (OrderedFieldFacts.one_pow m) (fun x y => OrderedFieldFacts.mul_pow x y m) _ n

/-- At the wall the base 1 + k·w is 0, so the size (1 + k·w)^(m+1) is zero. -/
theorem size_zero_at_wall (k w : R) (hw : k * w = -1) (m : Nat) :
    (1 + k * w) ^ (m + 1) = 0 := by
  have h : 1 + k * w = 0 := by rw [hw]; constructive_ring
  rw [Semiring.pow_succ, h]
  constructive_ring

/-- ∏_{j<n} (1 − j·k): the n-th rung (derivative) of the growth curve at t = 0. -/
def rung (k : R) : Nat → R
  | 0 => 1
  | n + 1 => rung k n * (1 - natR n * k)

/-- n! as an element of the ring. -/
def factR : Nat → R
  | 0 => 1
  | n + 1 => factR n * (natR n + 1)

/-- At k = 0 every rung is 1: the Taylor series of e^t. -/
theorem rung_at_zero (n : Nat) : rung (0 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rung]; rw [ih]; constructive_ring

/-- At k = 1 the curve is the line 1 + t: every rung past the slope is 0. -/
theorem rung_line_stops (n : Nat) : rung (1 : R) (n + 2) = 0 := by
  induction n with
  | zero => simp only [rung, natR]; constructive_ring
  | succ n ih => simp only [rung] at ih ⊢; rw [ih]; constructive_ring

/-- At k = −1 the rungs are n!: the geometric series 1/(1 − t) = 1 + t + t² + …. -/
theorem rung_at_neg_one (n : Nat) : rung (-1 : R) n = factR n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rung, factR]; rw [ih]; constructive_ring

end Ring

section Field
variable {K : Type} [Field K]

/-- On the blow-up side the size is 1/(1 + k·t)^(m+1); at the wall no finite size exists. -/
theorem no_size_at_wall (k w : K) (hw : k * w = -1) (m : Nat) (y : K) :
    (1 + k * w) ^ (m + 1) * y ≠ 1 := by
  rw [size_zero_at_wall k w hw m, Semiring.zero_mul]
  exact Field.zero_ne_one

end Field

end GrowthDial
