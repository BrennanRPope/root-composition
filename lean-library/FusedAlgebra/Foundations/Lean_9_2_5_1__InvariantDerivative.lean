/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative: the operation's invariant derivative, a candidate field
  (tree 9.2.5.1; first used by 7.4.2.1, Tate's uniformisation)
  ====================================================================================================================

  Plain picture. Take a number a and compose it with a tiny step ε, a number so small that ε·ε = 0 (a dual number).
  On dial k the result is a + (1 + k·a)·ε: the point a, moving with speed 1 + k·a. That speed is the slope of a's line
  (`slope_view_as_affine_map`), so the operation's own way of differentiating is "slope times d/da":

      invariant derivative of f at a = (1 + k·a) · f'(a)        (`invariant_derivative_equal_slope_times_derivative`)

  It is the derivative the operation itself sees. Because a tiny step taken before composing with b lands on the same
  point, moving at the same speed, as a tiny step taken after (`tiny_step_commutes_with_composition`, which is the
  rule that slopes multiply), the invariant derivative of a ↦ f(a ∘ₖ b) is the invariant derivative of f, read at
  a ∘ₖ b (`invariant_derivative_commutes_with_composition`). One identity, every polynomial, every dial, no cases.

  On dial 1 with u = 1 + a (the slope), it is u·d/du, the Euler (theta) operator that step 1 of Tate's uniformisation
  used: the Tate curve's invariant differential pulls back to du/u = da/(1 + a)
  (`TateDifferential.scaling_derivative_on_period_curve_coefficient`, page 7.4.2.1).

  Candidate field (Brennan, Dec 14, 2026: "first check to see whether it could be done as a field"). It is not a new
  stored part: it is read off the existing field `Aff.slope` and the dual number's `tangent` field, and is written so
  a proof reads it like a field. Added as a candidate on the coordinator's word (Dec 15, 2026), with 0 uses outside
  page 7.4.2.1, for Brennan's review; nothing here is promoted.

  Standard terms: left-invariant vector field, the invariant derivation of a one-dimensional Lie group (Lie theory);
  the Euler or theta operator u·d/du (number theory, q-series); the homogeneity operator (algebra); forward-mode
  automatic differentiation with dual numbers (computer science; the tangent is the "dual part"); an instantaneous
  velocity in a moving frame (physics). Mathlib: `DualNumber`, `Polynomial.derivative`; Mathlib has no invariant
  derivative of a formal group or of this operation.

  Known math, restated through the operation: the invariant vector field of the group (1 + k·a) is classical.
  Polynomials are coefficient lists, constant first. Generic commutative semiring R, so no real numbers.
  Core Lean 4 only (no mathlib, no `sorry`). UNBUILT when written (Dec 15, 2026): the first build is on the Mac.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.InvariantDerivative

open CircleOp SlopeIntercept Lean.Grind Moves

set_option linter.unusedSectionVars false

variable {R : Type} [CommSemiring R]

/-- A dual number x + v·ε with ε·ε = 0: a value with a tangent (a point with a velocity).
    Standard terms: dual number (mathematics; Mathlib `DualNumber`); primal and tangent (forward-mode automatic
    differentiation); position and velocity (physics). -/
structure DualNumber (R : Type) where
  /-- The value x of x + v·ε. -/
  value : R
  /-- The tangent v of x + v·ε: how fast the value moves per tiny step. -/
  tangent : R

namespace DualNumber

omit [CommSemiring R] in
theorem ext' {x y : DualNumber R} (hv : x.value = y.value) (ht : x.tangent = y.tangent) : x = y := by
  cases x; cases y; cases hv; cases ht; rfl

/-- (x + vε) + (y + wε) = (x + y) + (v + w)ε. -/
def add (x y : DualNumber R) : DualNumber R := ⟨x.value + y.value, x.tangent + y.tangent⟩

/-- (x + vε)(y + wε) = xy + (xw + vy)ε, since ε·ε = 0. -/
def mul (x y : DualNumber R) : DualNumber R := ⟨x.value * y.value, x.value * y.tangent + x.tangent * y.value⟩

/-- A plain number c, standing still: c + 0·ε. -/
def const (c : R) : DualNumber R := ⟨c, 0⟩

/-- The operation on dual numbers, dial k: x ∘ₖ y = x + y + k·x·y. -/
def compose (k : R) (x y : DualNumber R) : DualNumber R := add (add x y) (mul (const k) (mul x y))

end DualNumber

/-- The tiny step squared is zero: ε·ε = 0. -/
theorem tiny_step_squared_equal_zero : DualNumber.mul (⟨0, 1⟩ : DualNumber R) ⟨0, 1⟩ = ⟨0, 0⟩ := by
  apply DualNumber.ext' <;> simp only [DualNumber.mul] <;> constructive_ring

/-- A polynomial's value by Horner: the list [c₀, c₁, c₂, …] is c₀ + a·(c₁ + a·(c₂ + …)). -/
def evaluate_polynomial : List R → R → R
  | [], _ => 0
  | c :: p, a => c + a * evaluate_polynomial p a

/-- The same polynomial evaluated at a dual number, by the same Horner steps. -/
def evaluate_polynomial_at_dual_number : List R → DualNumber R → DualNumber R
  | [], _ => ⟨0, 0⟩
  | c :: p, x => DualNumber.add (DualNumber.const c) (DualNumber.mul x (evaluate_polynomial_at_dual_number p x))

/-- A polynomial's ordinary derivative by Horner: (c + a·P)' = P + a·P'. A helper, not a move (the move
    differentiate was dropped Dec 12, 2026, as a copy of Mathlib's `Polynomial.derivative`). -/
def polynomial_derivative : List R → R → R
  | [], _ => 0
  | _ :: p, a => evaluate_polynomial p a + a * polynomial_derivative p a

/-- First-order Taylor: a polynomial at a + v·ε is its value plus v times its derivative, times ε.
    Standard terms: forward-mode automatic differentiation (computer science); the derivative as the ε-part
    (dual numbers). -/
theorem evaluate_polynomial_at_dual_number_equal_value_and_tangent (p : List R) (a v : R) :
    evaluate_polynomial_at_dual_number p ⟨a, v⟩ = ⟨evaluate_polynomial p a, v * polynomial_derivative p a⟩ := by
  induction p with
  | nil =>
    apply DualNumber.ext' <;>
      simp only [evaluate_polynomial_at_dual_number, evaluate_polynomial, polynomial_derivative] <;> constructive_ring
  | cons c p ih =>
    apply DualNumber.ext' <;>
      simp only [evaluate_polynomial_at_dual_number, evaluate_polynomial, polynomial_derivative, ih,
        DualNumber.add, DualNumber.mul, DualNumber.const] <;> constructive_ring

/-- **A number composed with the tiny step** moves at its slope: a ∘ₖ ε = a + (1 + k·a)·ε. -/
theorem compose_tiny_step (k a : R) :
    DualNumber.compose k ⟨a, 0⟩ ⟨0, 1⟩ = ⟨a, 1 + k * a⟩ := by
  apply DualNumber.ext' <;>
    simp only [DualNumber.compose, DualNumber.add, DualNumber.mul, DualNumber.const] <;> constructive_ring

/-- **tiny step commutes with composition**: a tiny step taken before composing with b, or after, gives the same
    point moving at the same speed: (a ∘ₖ ε) ∘ₖ b = (a ∘ₖ b) ∘ₖ ε. It is the rule that slopes multiply,
    (1 + k·a)(1 + k·b) = 1 + k·(a ∘ₖ b), seen on the dual numbers. -/
theorem tiny_step_commutes_with_composition (k a b : R) :
    DualNumber.compose k (DualNumber.compose k ⟨a, 0⟩ ⟨0, 1⟩) ⟨b, 0⟩
      = DualNumber.compose k ⟨circK k a b, 0⟩ ⟨0, 1⟩ := by
  rw [compose_tiny_step, compose_tiny_step]
  apply DualNumber.ext' <;>
    simp only [DualNumber.compose, DualNumber.add, DualNumber.mul, DualNumber.const, circK] <;> constructive_ring

/-- **invariant derivative** (candidate field, 0 uses outside page 7.4.2.1 when added, Dec 15, 2026).
    Plain words: the ordinary derivative, scaled by the operation's slope 1 + k·a at that point; on dial 0 it is
    just the ordinary derivative. It is how fast a polynomial changes when its input is composed with a tiny step,
    the derivative the operation itself sees. "Invariant" means that composing the input with a fixed number b first
    leaves it unchanged: the rate of f(· ∘ₖ b) at a is the rate of f at a ∘ₖ b (the operation commutes, so composing
    on the left or the right is the same; `invariant_derivative_commutes_with_composition`).
    Formal: on dial k, D_k f(a) is the tangent of f(a ∘ₖ ε) with ε·ε = 0; it equals (1 + k·a)·f'(a), the slope of a's
    line times the ordinary derivative (`invariant_derivative_equal_slope_times_derivative`), and it commutes with
    composing by any b (`invariant_derivative_commutes_with_composition`).
    Example: on dial 1, f(a) = a² has D₁ f(a) = (1 + a)·2a; at a = 2 that is 12.
    Standard terms: left-invariant vector field (Lie theory); Euler or theta operator u·d/du, with u = 1 + a on dial 1
    (number theory); homogeneity operator (algebra); forward-mode automatic differentiation (computer science). -/
def invariant_derivative (k : R) (p : List R) (a : R) : R :=
  (evaluate_polynomial_at_dual_number p (DualNumber.compose k ⟨a, 0⟩ ⟨0, 1⟩)).tangent

/-- The invariant derivative is slope times d/da: D_k f(a) = (1 + k·a)·f'(a), the `Aff.slope` field of a's line times
    the ordinary derivative. -/
theorem invariant_derivative_equal_slope_times_derivative (k : R) (p : List R) (a : R) :
    invariant_derivative k p a = (view_as_affine_map k a).slope * polynomial_derivative p a := by
  simp only [invariant_derivative, compose_tiny_step, evaluate_polynomial_at_dual_number_equal_value_and_tangent,
    slope_view_as_affine_map]

/-- **The invariant derivative commutes with composition**: the invariant derivative of a ↦ f(a ∘ₖ b) is the
    invariant derivative of f read at a ∘ₖ b. The left side differentiates the moved polynomial the ordinary way
    (forward mode: evaluate at (a + ε) ∘ₖ b and read the tangent), then multiplies by a's slope.
    Formal: (1 + k·a)·(d/da) f(a ∘ₖ b) = D_k f(a ∘ₖ b). One identity, every polynomial, every dial.
    Standard terms: a left-invariant vector field is invariant under left translation (Lie theory); the Euler operator
    commutes with scaling u ↦ u·v (number theory). -/
theorem invariant_derivative_commutes_with_composition (k b : R) (p : List R) (a : R) :
    (view_as_affine_map k a).slope * (evaluate_polynomial_at_dual_number p (DualNumber.compose k ⟨a, 1⟩ ⟨b, 0⟩)).tangent
      = invariant_derivative k p (circK k a b) := by
  have hc : DualNumber.compose k ⟨a, 1⟩ ⟨b, 0⟩ = ⟨circK k a b, 1 + k * b⟩ := by
    apply DualNumber.ext' <;>
      simp only [DualNumber.compose, DualNumber.add, DualNumber.mul, DualNumber.const, circK] <;> constructive_ring
  rw [hc]
  simp only [evaluate_polynomial_at_dual_number_equal_value_and_tangent, invariant_derivative_equal_slope_times_derivative,
    slope_view_as_affine_map, CircleOp.slope_of_circK_equal_product_of_slopes]
  constructive_ring

/-- A checked value: on dial 1, f(a) = a² (the list [0, 0, 1]) has invariant derivative (1 + 2)·4 = 12 at a = 2. -/
theorem invariant_derivative_of_square_at_two : invariant_derivative (1 : Int) [0, 0, 1] 2 = 12 := by
  decide +kernel

end Moves.InvariantDerivative
