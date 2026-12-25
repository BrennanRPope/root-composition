/-
  Tree 7.4.2.1-W · Tate's uniformisation, step 1: the invariant differential.
  Core Lean 4 only (no Mathlib), no real numbers, no `sorry`.
  NOT YET COMPILED when written: Lean could not be installed where this was written, so the first
  build is the Mac build. Every identity here was also checked in sympy
  (topics/7__pure-math/7_4_2__elliptic/7_4_2_1__tate-uniformisation/checks.py).

  Tate's parametrisation sends a slope u to a point of his curve E_q : Y² + XY = X³ + a₄X + a₆,
    X(u) = u/(1−u)² + Σ_{n≥1} qⁿ Σ_{d∣n} d·(uᵈ + u⁻ᵈ − 2),
    Y(u) = u²/(1−u)³ + Σ_{n≥1} qⁿ Σ_{d∣n} (C(d,2)·uᵈ − C(d+1,2)·u⁻ᵈ + d)
  (the series of the Lean FLT project's `TateCurve.X`, `TateCurve.Y`; Silverman, Advanced Topics, V.1).
  The slope u is the operation's own coordinate: on dial 1 the element a is the map with slope
  u = 1 + a (`Moves.slope_view_as_affine_map`), and composing elements multiplies slopes
  (`CircleOp.slope_of_circK_equal_product_of_slopes`). The operator u·d/du is the candidate field
  `Moves.InvariantDerivative.invariant_derivative` on dial 1 (page 9.2.5.1).

  The statement (known math; Silverman, Advanced Topics, V.3; written in the FLT project as a remark,
  not proved there):
      u · dX/du = X + 2Y,
  so the curve's invariant differential dX/(2Y + X) pulls back to du/u = da/(1 + a), the circle
  operation's own invariant differential. The derivative u·d/du is the slope times d/da: the one
  derivative that every left translation b ↦ a ∘ b leaves alone.

  Why it is short: u·d/du multiplies the monomial uᵉ by its exponent e, so the identity is one
  identity per monomial, the same at every power of q. For each divisor d the three monomials
  uᵈ, u⁻ᵈ, u⁰ give d·d = d + 2·C(d,2), (−d)·d = d − 2·C(d+1,2) and 0 = −2d + 2d. The q⁰ term is the
  nodal cubic, where the same identity is u(1 + u) = u(1 − u) + 2u² over (1 − u)³.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace TateDifferential

/-! ### 1. C(d, 2) as a running sum -/

/-- `binomialTwo d = C(d, 2) = 0 + 1 + ⋯ + (d − 1)`, the number of pairs from d things. -/
def binomialTwo : Nat → Int
  | 0 => 0
  | n + 1 => binomialTwo n + n

/-- `binomialTwo` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem binomialTwo_eq_aggregate (n : Nat) : binomialTwo n = (CircleOp.chain 0 ((List.range n).map (fun i : Nat => (i : Int)))).aggregate :=
  Moves.running_sum_eq_aggregate binomialTwo _ rfl (fun _ => rfl) n

/-- `2·C(d, 2) = d² − d`. -/
theorem two_mul_binomialTwo : ∀ d : Nat, 2 * binomialTwo d = (d : Int) * d - d := fun d => by
  have t := Moves.running_sum_telescopes 2 binomialTwo (fun n => (n : Int)) (fun n => (n : Int) * n - n) rfl (fun _ => rfl)
    (fun n => by rw [Int.natCast_succ]; constructive_ring) d
  simpa only [Int.natCast_zero, Int.mul_zero, Int.sub_zero, Int.add_zero] using t

/-- `2·C(d + 1, 2) = d² + d`. -/
theorem two_mul_binomialTwo_succ (d : Nat) : 2 * binomialTwo (d + 1) = (d : Int) * d + d := by
  have h := two_mul_binomialTwo d
  simp only [binomialTwo]
  constructive_linarith

/-! ### 2. One divisor's share of a qⁿ coefficient

A coefficient of qⁿ is a Laurent polynomial in u. It is stored as the function sending an exponent e to
the coefficient of uᵉ. The derivative u·d/du sends that function f to e ↦ e·f(e). -/

/-- The divisor d's share of the qⁿ coefficient of X: d·(uᵈ + u⁻ᵈ − 2), read at the exponent e. -/
def xShare (d : Nat) (e : Int) : Int :=
  (if e = (d : Int) then (d : Int) else 0) + (if e = -(d : Int) then (d : Int) else 0) +
    (if e = 0 then -2 * (d : Int) else 0)

/-- The divisor d's share of the qⁿ coefficient of Y: C(d,2)·uᵈ − C(d+1,2)·u⁻ᵈ + d, read at the
    exponent e. -/
def yShare (d : Nat) (e : Int) : Int :=
  (if e = (d : Int) then binomialTwo d else 0) +
    (if e = -(d : Int) then -binomialTwo (d + 1) else 0) + (if e = 0 then (d : Int) else 0)

/-- **One divisor: u·d/du of its share of X is its share of X + 2Y.** At every exponent e,
    e·x(e) = x(e) + 2·y(e). The scaling derivative u·d/du is also called the Euler or theta operator (was
    `euler_operator_on_divisor_share`). -/
theorem scaling_derivative_on_divisor_share (d : Nat) (e : Int) :
    e * xShare d e = xShare d e + 2 * yShare d e := by
  have h1 := two_mul_binomialTwo d
  have h2 := two_mul_binomialTwo_succ d
  -- the three exponents d, −d and 0, one at a time
  have k1 : e * (if e = (d : Int) then (d : Int) else 0)
      = (if e = (d : Int) then (d : Int) else 0) + 2 * (if e = (d : Int) then binomialTwo d else 0) := by
    by_cases h : e = (d : Int)
    · subst h; simp only [↓reduceIte]; constructive_linarith
    · simp only [h, ↓reduceIte]; constructive_ring
  have k2 : e * (if e = -(d : Int) then (d : Int) else 0)
      = (if e = -(d : Int) then (d : Int) else 0) + 2 * (if e = -(d : Int) then -binomialTwo (d + 1) else 0) := by
    by_cases h : e = -(d : Int)
    · subst h; simp only [↓reduceIte]; constructive_linarith
    · simp only [h, ↓reduceIte]; constructive_ring
  have k3 : e * (if e = 0 then -2 * (d : Int) else 0)
      = (if e = 0 then -2 * (d : Int) else 0) + 2 * (if e = 0 then (d : Int) else 0) := by
    by_cases h : e = 0
    · subst h; simp only [↓reduceIte]; constructive_ring
    · simp only [h, ↓reduceIte]; constructive_ring
  unfold xShare yShare
  constructive_linarith

/-! ### 3. A whole qⁿ coefficient -/

/-- The qⁿ coefficient of X for a list D of divisors, read at the exponent e. -/
def xCoefficient (D : List Nat) (e : Int) : Int := (D.map fun d => xShare d e).sum

/-- The qⁿ coefficient of Y for a list D of divisors, read at the exponent e. -/
def yCoefficient (D : List Nat) (e : Int) : Int := (D.map fun d => yShare d e).sum

/-- **u·d/du X = X + 2Y at every power of q above the first.** The divisors play no part in the
    proof, so the statement holds for every list D, and so for the divisors of every n. Was
    `euler_operator_on_coefficient`. -/
theorem scaling_derivative_on_coefficient (D : List Nat) (e : Int) :
    e * xCoefficient D e = xCoefficient D e + 2 * yCoefficient D e := by
  induction D with
  | nil => simp [xCoefficient, yCoefficient]
  | cons d D ih =>
      have h := scaling_derivative_on_divisor_share d e
      simp only [xCoefficient, yCoefficient, List.map_cons, List.sum_cons] at ih ⊢
      constructive_arith

/-- The positive divisors of n, as a list. -/
def divisorList (n : Nat) : List Nat := (List.range (n + 1)).filter fun d => 0 < d && n % d == 0

/-- The qⁿ coefficients of the multiplicative period curve's X and Y (the Tate curve's; n ≥ 1) satisfy
    u·d/du X = X + 2Y. Was `tate_euler_operator_qn`. -/
theorem scaling_derivative_on_period_curve_coefficient (n : Nat) (e : Int) :
    e * xCoefficient (divisorList n) e =
      xCoefficient (divisorList n) e + 2 * yCoefficient (divisorList n) e :=
  scaling_derivative_on_coefficient (divisorList n) e

/-! ### 4. The q⁰ term: the nodal cubic

At q = 0, X₀ = u/(1 − u)² and Y₀ = u²/(1 − u)³ (the point of the node's curve Y² + XY = X³ with
slope u). Both are written over (1 − u)³: X₀ = u(1 − u)/(1 − u)³. -/

/-- The quotient rule for X₀ = u/(1 − u)²: numerator 1·(1 − u)² − u·(−2(1 − u)) = (1 − u)(1 + u),
    so dX₀/du = (1 + u)/(1 − u)³. -/
theorem nodal_x_quotient_rule (u : Int) :
    1 * ((1 - u) * (1 - u)) - u * (-2 * (1 - u)) = (1 - u) * (1 + u) := by constructive_ring

/-- **Nodal scaling derivative** u·dX₀/du = X₀ + 2Y₀. Also called the Euler operator on the nodal curve (the old name
    was `nodal_euler_operator`): over (1 − u)³ the numerators are u(1 + u) = u(1 − u) + 2u². -/
theorem nodal_scaling_derivative (u : Int) : u * (1 + u) = u * (1 - u) + 2 * (u * u) := by constructive_ring

/-- The same identity in the operation's coordinate a = u − 1, where u·d/du is (1 + a)·d/da:
    dX₀/da = −(a + 2)/a³ and X₀ + 2Y₀ = ((1 + a)·(−a) + 2(1 + a)²)/(−a)³, so the numerators over
    a³ are (1 + a)·(−(a + 2)) and −(1 + a)·(−a) − 2(1 + a)². -/
theorem nodal_scaling_derivative_in_operation_coordinate (a : Int) :
    (1 + a) * (-(a + 2)) = -((1 + a) * (-a)) - 2 * ((1 + a) * (1 + a)) := by constructive_ring

end TateDifferential
