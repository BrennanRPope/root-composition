/-
  4.4.29.37 Knots in a smooth soup: the twist cost is the operation's order gap
  ==========================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_37__smooth-soup-knots/README.md. Core Lean only (no mathlib),
  no `sorry`.

  In a smooth field each cell's value is a lift u = 1 + k·a, and the field's change along one direction is a small
  step. Two steps taken from one point, in the two orders, differ by the order gap of their lifts. This file proves
  the algebra the page leans on:
    1. two lifts u = 1 + k·a and v = 1 + k·b differ in the two orders by k²·(ab − ba)  (`lift_order_gap_sq`);
    2. so when values commute (real or complex cells) that gap is zero: the twist cost, the square of the order
       gap, vanishes identically and only the stretch cost is left  (`commuting_no_twist`);
    3. Derrick's balance in whole numbers: with a stretch part that grows with size (l·e2) and a twist part that
       shrinks with it (e4/l), l times the energy is l²·e2 + e4, and that is never below 2·l·√(e2·e4); stated without
       roots: 4·(l²·e2)·e4 ≤ (l²·e2 + e4)², with equality exactly when l²·e2 = e4, the virial point where the two
       costs are equal  (`derrick_balance`, `derrick_equal_iff`);
    4. with no twist part, a smaller size always costs less: the knot has no size of its own  (`no_twist_shrinks`).
  The continuum statements (the Skyrme and Faddeev terms as the square of the commutator of the currents, the
  scaling of each term) are known math (Skyrme 1961; Faddeev–Niemi 1997; Derrick 1964) and are not formalised here.
-/
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
import FusedAlgebra.Topics.Lean_7_1_4__Clifford
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
namespace CircleOp.TwistCost
open Lean.Grind

section General
variable {R : Type} [Ring R]

/-- Two lifts taken in the two orders differ by k² times the commutator of the values. -/
theorem lift_order_gap_sq (k a b : R) (hk : ∀ x : R, k * x = x * k) :
    (1 + k * a) * (1 + k * b) - (1 + k * b) * (1 + k * a) = k * k * (a * b - b * a) := by
  have e1 : (1 + k * a) * (1 + k * b) = 1 + k * b + k * a + k * a * (k * b) := by
    rw [Semiring.right_distrib, Semiring.one_mul, Semiring.left_distrib, Semiring.mul_one]; constructive_arith
  have e2 : (1 + k * b) * (1 + k * a) = 1 + k * a + k * b + k * b * (k * a) := by
    rw [Semiring.right_distrib, Semiring.one_mul, Semiring.left_distrib, Semiring.mul_one]; constructive_arith
  have m1 : k * a * (k * b) = k * k * (a * b) := by
    rw [Semiring.mul_assoc k a, ← Semiring.mul_assoc a k b, ← hk a]; simp only [Semiring.mul_assoc]
  have m2 : k * b * (k * a) = k * k * (b * a) := by
    rw [Semiring.mul_assoc k b, ← Semiring.mul_assoc b k a, ← hk b]; simp only [Semiring.mul_assoc]
  rw [e1, e2, m1, m2, Ring.sub_eq_add_neg (a * b), Semiring.left_distrib, OrderedFieldFacts.mul_neg]; constructive_arith

/-- When the values commute, the order gap of two lifts is zero, so the twist cost has nothing to charge. -/
theorem commuting_no_twist (k a b : R) (hk : ∀ x : R, k * x = x * k) (hab : a * b = b * a) :
    (1 + k * a) * (1 + k * b) - (1 + k * b) * (1 + k * a) = 0 := by
  rw [lift_order_gap_sq k a b hk, hab, Ring.sub_eq_add_neg (b * a), Semiring.left_distrib, OrderedFieldFacts.mul_neg]
  constructive_arith

end General

-- `sq_nonneg'` (The square of a difference is never negative (core Lean has no `Int.mul_self_nonneg`)): same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- 4ab ≤ (a + b)², with the gap exactly (a − b)². -/
theorem four_times_product_at_most_square_of_sum (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h := OrderedFieldFacts.mul_self_nonneg (a - b)
  have e : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by constructive_ring
  constructive_linarith

/-- Derrick's balance without roots: l·E = l²·e2 + e4 satisfies 4·(l²·e2)·e4 ≤ (l²·e2 + e4)². -/
theorem derrick_balance (e2 e4 l : Int) :
    4 * ((l * l * e2) * e4) ≤ (l * l * e2 + e4) * (l * l * e2 + e4) :=
  four_times_product_at_most_square_of_sum (l * l * e2) e4

-- `sq_eq_zero'` (A square is zero only at zero): same statement as `CliffordW.sq_eq_zero'`, kept there (one proof per fact, Dec 17, 2026).

/-- The balance is tight exactly at the virial point, where the stretch and twist costs are equal. -/
theorem derrick_equal_iff (e2 e4 l : Int) :
    4 * ((l * l * e2) * e4) = (l * l * e2 + e4) * (l * l * e2 + e4) ↔ l * l * e2 = e4 := by
  have e : (l * l * e2 + e4) * (l * l * e2 + e4)
      = (l * l * e2 - e4) * (l * l * e2 - e4) + 4 * ((l * l * e2) * e4) := by constructive_ring
  constructor
  · intro h
    have z : (l * l * e2 - e4) * (l * l * e2 - e4) = 0 := by constructive_linarith
    have := CliffordW.sq_eq_zero' _ z
    constructive_linarith
  · intro h
    rw [h]; constructive_ring

/-- With no twist part the energy is l·e2, so for a positive stretch cost every smaller size costs less. -/
theorem no_twist_shrinks (e2 l l' : Int) (he : 0 < e2) (hl : l' < l) : l' * e2 < l * e2 := by
  have p : 0 < (l - l') * e2 := Int.mul_pos (by constructive_linarith) he
  have e : (l - l') * e2 = l * e2 - l' * e2 := by constructive_ring
  constructive_linarith

/-! ## On a finite grid (Dec 15, 2026): the grid spacing is Derrick's dilation

  Axiom 2a (finitely many points) makes the smooth soup a limit of grids. On a cubic grid of spacing h, the page's
  costs are sums over links and squares: a link's change d is read per unit length (d/h), a square's twist w (the
  solid angle the field sweeps over it) per unit area (w/h²), and each is counted over a cell's volume h³. So the same
  lattice data, read at spacing h, costs h·S + T/h, where S and T are pure sums over the grid with no h in them. That
  is exactly the size dependence Derrick's argument needs (l above is the spacing), with no limit taken: shrinking
  the spacing shrinks the knot, and the balance and the no-twist collapse hold on every grid. -/

/-- On a grid of spacing h, one link's stretch cost, (d/h)² over a cell of volume h³, is h·d². -/
theorem stretch_cost_scales_with_grid_spacing (d h : Moves.Fraction) (hh : h ≠ 0) :
    (d / h) * (d / h) * (h * h * h) = h * (d * d) := by
  constructive_arith

/-- On a grid of spacing h, one square's twist cost, (w/h²)² over a cell of volume h³, is w²/h. -/
theorem twist_cost_scales_inverse_with_grid_spacing (w h : Moves.Fraction) (hh : h ≠ 0) :
    (w / (h * h)) * (w / (h * h)) * (h * h * h) = w * w / h := by
  constructive_arith

/-- So fixed lattice data read at spacing h costs h·S + T/h, and h times that is h²·S + T: Derrick's form with the
    grid spacing as the size (`derrick_balance`, `no_twist_shrinks` then hold on every grid). -/
theorem grid_spacing_is_dilation (S T h : Moves.Fraction) (hh : h ≠ 0) :
    h * (h * S + T / h) = h * h * S + T := by
  constructive_arith

end CircleOp.TwistCost
