/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__DividingOutAPoint: dividing a zero out of a polynomial (tree 9.2.5.1)
  ============================================================================================================

  A polynomial is its list of coefficients, constant first, read at x by `evaluatePolynomial`. Dividing out a point z writes
  p(x) = p(z) + (x − z)·q(x), with q one shorter and the same leading coefficient. When z is a zero, p is (x − z)·q, so a
  polynomial of degree n with n zeros that stand apart is its leading coefficient times the product of the x − z
  (`evaluatePolynomial_eq_leadingCoefficient_mul_prodL`). First used on page 7.2.12, to count the zeros of Chebyshev's polynomials.

  Known: synthetic division and the factor theorem. Mathlib: `Polynomial.divByMonic`, `Polynomial.leadingCoeff`,
  `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C`.
  Any commutative ring. Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative

namespace Moves.InvariantDerivative

open CircleOp Lean.Grind

variable {R : Type} [CommRing R]

/-- The coefficient of the highest power in a list of coefficients [c₀, c₁, …]: its last entry, and 0 for the empty list. -/
def leadingCoefficient : List R → R
  | [] => 0
  | [c] => c
  | _ :: c :: p => leadingCoefficient (c :: p)

/-- **Dividing out a point**: the coefficients of (p(x) − p(z))/(x − z). Standard terms: synthetic division, Horner's rule kept
    line by line. -/
def divideOutPoint (z : R) : List R → List R
  | [] => []
  | [_] => []
  | _ :: c :: p => evaluatePolynomial (c :: p) z :: divideOutPoint z (c :: p)

/-- p(x) = p(z) + (x − z)·(what is left after dividing z out). -/
theorem evaluatePolynomial_eq_add_sub_mul (x z : R) : ∀ p : List R,
    evaluatePolynomial p x = evaluatePolynomial p z + (x - z) * evaluatePolynomial (divideOutPoint z p) x
  | [] => by show (0 : R) = 0 + (x - z) * 0; constructive_ring
  | [c] => by show c + x * 0 = c + z * 0 + (x - z) * 0; constructive_ring
  | b :: c :: p => by
    show b + x * evaluatePolynomial (c :: p) x = b + z * evaluatePolynomial (c :: p) z +
      (x - z) * (evaluatePolynomial (c :: p) z + x * evaluatePolynomial (divideOutPoint z (c :: p)) x)
    rw [evaluatePolynomial_eq_add_sub_mul x z (c :: p)]; constructive_ring

theorem length_divideOutPoint (z c : R) : ∀ p : List R, (divideOutPoint z (c :: p)).length = p.length
  | [] => rfl
  | b :: p => congrArg (· + 1) (length_divideOutPoint z b p)

theorem leadingCoefficient_divideOutPoint (z : R) : ∀ (p : List R) (b c : R),
    leadingCoefficient (divideOutPoint z (b :: c :: p)) = leadingCoefficient (b :: c :: p)
  | [], b, c => by show c + z * 0 = c; constructive_ring
  | d :: p, b, c => leadingCoefficient_divideOutPoint z p c d

/-- **A polynomial of degree n with n zeros, none of whose differences kills anything, is its leading coefficient times the
    product of the x − z.**
    Plain words: divide out one zero at a time; the others stay zeros of what is left.
    Formal: over a commutative ring, for a list of n zeros whose differences are not zero divisors. Standard terms: the factor
    theorem, used once per zero. -/
theorem evaluatePolynomial_eq_leadingCoefficient_mul_prodL (x : R) : ∀ (zeros p : List R),
    p.length = zeros.length + 1 → (∀ z ∈ zeros, evaluatePolynomial p z = 0) →
    zeros.Pairwise (fun z w => ∀ y, (w - z) * y = 0 → y = 0) →
    evaluatePolynomial p x = leadingCoefficient p * prodL (zeros.map fun z => x - z)
  | [], [c], _, _, _ => by show c + x * 0 = c * 1; constructive_ring
  | z :: zeros, b :: c :: p, size, vanish, apart => by
    obtain ⟨others, rest⟩ := List.pairwise_cons.mp apart
    have at_z := vanish z List.mem_cons_self
    have left : ∀ y, evaluatePolynomial (b :: c :: p) y = (y - z) * evaluatePolynomial (divideOutPoint z (b :: c :: p)) y := fun y => by
      rw [evaluatePolynomial_eq_add_sub_mul y z, at_z]; constructive_ring
    have ih := evaluatePolynomial_eq_leadingCoefficient_mul_prodL x zeros (divideOutPoint z (b :: c :: p))
      ((length_divideOutPoint z b (c :: p)).trans (Nat.succ.inj size))
      (fun w hw => others w hw _ ((left w).symm.trans (vanish w (List.mem_cons_of_mem _ hw)))) rest
    rw [left, ih, leadingCoefficient_divideOutPoint]
    show _ = _ * ((x - z) * prodL (zeros.map fun z => x - z)); constructive_ring

/-- p − q, coefficient by coefficient. -/
def coefficientDifference : List R → List R → List R
  | p, [] => p
  | [], c :: q => -c :: coefficientDifference [] q
  | b :: p, c :: q => (b - c) :: coefficientDifference p q

theorem evaluatePolynomial_coefficientDifference (x : R) : ∀ p q : List R,
    evaluatePolynomial (coefficientDifference p q) x = evaluatePolynomial p x - evaluatePolynomial q x
  | [], [] => by show (0 : R) = 0 - 0; constructive_ring
  | b :: p, [] => by show _ = _ - (0 : R); unfold coefficientDifference; constructive_ring
  | [], c :: q => by
    show -c + x * evaluatePolynomial (coefficientDifference [] q) x = 0 - (c + x * evaluatePolynomial q x)
    rw [evaluatePolynomial_coefficientDifference x [] q]; show -c + x * (0 - _) = _; constructive_ring
  | b :: p, c :: q => by
    show b - c + x * evaluatePolynomial (coefficientDifference p q) x = b + x * evaluatePolynomial p x - (c + x * evaluatePolynomial q x)
    rw [evaluatePolynomial_coefficientDifference x p q]; constructive_ring

/-- Taking away a shorter polynomial doesn't change the length. -/
theorem length_coefficientDifference : ∀ {p q : List R}, q.length < p.length → (coefficientDifference p q).length = p.length
  | _ :: _, [], _ => rfl
  | _ :: d :: p, _ :: q, shorter => congrArg (· + 1) (length_coefficientDifference (p := d :: p) (q := q) (Nat.lt_of_succ_lt_succ shorter))
  | [_], _ :: _, shorter => absurd (Nat.lt_of_succ_lt_succ shorter) (Nat.not_lt_zero _)
  | [], _, shorter => absurd shorter (Nat.not_lt_zero _)

/-- Taking away a shorter polynomial doesn't change the leading coefficient. -/
theorem leadingCoefficient_coefficientDifference : ∀ {p q : List R}, q.length < p.length →
    leadingCoefficient (coefficientDifference p q) = leadingCoefficient p
  | _ :: _, [], _ => rfl
  | b :: d :: p, c :: q, shorter => by
    have shorter := Nat.lt_of_succ_lt_succ shorter
    show leadingCoefficient ((b - c) :: coefficientDifference (d :: p) q) = leadingCoefficient (d :: p)
    rw [← leadingCoefficient_coefficientDifference shorter]
    match coefficientDifference (d :: p) q, length_coefficientDifference shorter with
    | _ :: _, _ => rfl
  | [_], _ :: _, shorter => absurd (Nat.lt_of_succ_lt_succ shorter) (Nat.not_lt_zero _)
  | [], _, shorter => absurd shorter (Nat.not_lt_zero _)

end Moves.InvariantDerivative
