/-
  Fused Hyperoperation Algebra: linear algebra through the circle operation (called mult-add before 1.0).
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports the shared library's Base.

  LIBRARY NOTE: copied from linear-algebra/lean/LinearAlgebra.lean (Nov 25). It
  compiled against the library on its first build with no changes beyond this
  header note: no sorry, standard axioms only. (Its identities were also checked
  in linear-algebra/checks.py.)

  What is here (2×2 and 3×3 matrices written out as records, so a ring prover does the algebra; the 2×2 one is shared, in
  Foundations/Lean_7_1_2__TwoByTwoMatrix):
    1. The matrix circle operation A ◯ B = A + B + AB: the slope I + (A ◯ B) = (I + A)(I + B), the same
       on dial k, associativity, identity 0, and a 2×2 example where order matters.
    2. Determinants: det(I + kA) = 1 + k·e₁ + k²·e₂ + k³·e₃ (principal minors, counts 1,3,3,1),
       det(AB) = det A · det B, the box picture det(I + diag(a,b,c)), and for a triangular
       matrix det(I + A) − 1 = a₁₁ ◯ a₂₂ ◯ a₃₃ (the shifted determinant is the circle operation of the
       eigenvalues).
    3. The dial homomorphism D_k(A ◯[k] B) = D_k(A) ◯[k] D_k(B) with D_k = e₁ + k·e₂ + k²·e₃:
       k = 0 is "trace is additive", k = 1 is "det(I + A) is multiplicative".
    4. 2×2 coupling sets the dial: det(I + M) − 1 = m₁₁ ◯[w] m₂₂ when m₁₂m₂₁ = (1 − w)m₁₁m₂₂;
       diagonal gives w = 1 (the circle operation), rank one gives w = 0 (plain addition). The KdV
       two-soliton τ is the case w = ((k₁ − k₂)/(k₁ + k₂))².
    5. Rotations: (I + kX)ᵀ(I + kX) = I + k(Xᵀ ◯[k] X); for X = [[x, −y],[y, x]] the condition is
       2x + k(x² + y²) = 0, the circle through 0 centred at the weighted wall −1/k; at k = 0 it
       is the skew condition Xᵀ + X = 0.
    6. Inverses on a field: the circle inverse (I + A)⁻¹ − I, matrix circle-operation subtraction
       X ⊟ A = (X − A)(I + A)⁻¹ undoes ◯, and the Cayley transform of a 2×2 skew matrix is
       I + (Sᵀ ⊟ S), the rational point ((1 − s²)/(1 + s²), 2s/(1 + s²)) of the unit circle.
    7. Fused-linear maps (linear maps about the wall corner (−1, −1)): they fix the corner,
       respect the fused addition u + v + 1 and the circle-operation scaling c ◯ v.
    8. Rate space: monomial maps u ↦ (u₁^m₁₁ u₂^m₁₂, u₁^m₂₁ u₂^m₂₂) turn ◯ into ◯, and
       composing two of them multiplies their exponent matrices.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_8__Undo
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

set_option linter.unusedSectionVars false

/-! ## 0. Matrices as records

The 2×2 matrix is the shared `CircleOp.TwoByTwoMatrix`, with its operations; the 3×3 one is written out here. -/

namespace LinearAlgebraCirc
open CircleOp

/-- A 3×3 matrix with entries aᵢⱼ. -/
structure M3 (R : Type) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R

theorem M3.ext' {R : Type} {x y : M3 R} (h11 : x.a11 = y.a11) (h12 : x.a12 = y.a12)
    (h13 : x.a13 = y.a13) (h21 : x.a21 = y.a21) (h22 : x.a22 = y.a22) (h23 : x.a23 = y.a23)
    (h31 : x.a31 = y.a31) (h32 : x.a32 = y.a32) (h33 : x.a33 = y.a33) : x = y := by
  cases x; cases y
  dsimp only at h11 h12 h13 h21 h22 h23 h31 h32 h33
  subst h11; subst h12; subst h13; subst h21; subst h22; subst h23
  subst h31; subst h32; subst h33; rfl

end LinearAlgebraCirc

namespace CircleOp.TwoByTwoMatrix

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-- The dial invariant: D_k(A) = trace A + k·determinant A, so determinant(I + kA) = 1 + k·D_k(A). -/
def dialInvariant (k : R) (x : TwoByTwoMatrix R) : R := trace x + k * determinant x

/-- The 2×2 skew matrix [[0, −s], [s, 0]]. -/
def skew (s : R) : TwoByTwoMatrix R := ⟨0, -s, s, 0⟩

/-! ## 1. The slope of a composition is the product of the slopes: the matrix circle operation is matrix
multiplication through A ↦ I + A -/

theorem one_add_circ (x y : TwoByTwoMatrix R) : add one (circ x y) = mul (add one x) (add one y) :=
  CircleOp.slope_of_circ_equal_product_of_slopes x y

theorem one_add_smul_circK (k : R) (x y : TwoByTwoMatrix R) :
    add one (smul k (circK k x y)) = mul (add one (smul k x)) (add one (smul k y)) := by
  apply TwoByTwoMatrix.ext <;> simp only [circK_eq_add_add_smul_mul, add, mul, smul, one] <;> constructive_ring

/-- The operation on two-by-two matrices can be grouped either way: (x ∘ y) ∘ z = x ∘ (y ∘ z). -/
theorem circ_assoc (x y z : TwoByTwoMatrix R) : circ (circ x y) z = circ x (circ y z) := CircleOp.circ_assoc x y z

theorem circ_zero (x : TwoByTwoMatrix R) : circ x zero = x := CircleOp.circ_zero x

/-- Composing with the zero matrix on the left changes nothing: 0 ∘ x = x. -/
theorem zero_circ (x : TwoByTwoMatrix R) : circ zero x = x := CircleOp.zero_circ x

/-- Numbers come out in front of a product: (s·X)·(t·Y) = (s·t)·(X·Y). -/
theorem smul_mul_smul (s t : R) (x y : TwoByTwoMatrix R) : mul (smul s x) (smul t y) = smul (s * t) (mul x y) := by
  apply TwoByTwoMatrix.ext <;> simp only [smul, mul] <;> constructive_ring

/-- At weight 0 the corner is gone: plain matrix addition. -/
theorem circK_zero_eq_add (x y : TwoByTwoMatrix R) : circK 0 x y = add x y := by
  apply TwoByTwoMatrix.ext <;> simp only [circK_eq_add_add_smul_mul, add, mul, smul] <;> constructive_ring

/-! ## 2. Determinant and trace -/

/-- determinant(I + kA) = 1 + k·trace A + k²·determinant A. -/
theorem determinant_of_one_plus_multiple_equal_quadratic_in_dial (k : R) (x : TwoByTwoMatrix R) :
    determinant (add one (smul k x)) = 1 + k * trace x + k * k * determinant x := by
  simp only [determinant, trace, add, smul, one]; constructive_ring

theorem determinant_of_product_equal_product_of_determinants (x y : TwoByTwoMatrix R) :
    determinant (mul x y) = determinant x * determinant y := by
  simp only [determinant, mul]; constructive_ring

theorem trace_add (x y : TwoByTwoMatrix R) : trace (add x y) = trace x + trace y := by
  simp only [trace, add]; constructive_ring

/-- The commutator X·Y − Y·X has trace 0, so swapping the order of two maps never changes the trace of their product. -/
theorem trace_mul_sub_mul_eq_zero (x y : TwoByTwoMatrix R) : trace (sub (mul x y) (mul y x)) = 0 := by
  simp only [trace, sub, mul]; constructive_ring

/-- The dial homomorphism, for every weight k at once (any commutative ring). -/
theorem dialInvariant_circK (k : R) (x y : TwoByTwoMatrix R) :
    dialInvariant k (circK k x y) = CircleOp.circK k (dialInvariant k x) (dialInvariant k y) := by
  simp only [dialInvariant, trace, determinant, circK_eq_add_add_smul_mul, add, smul, mul, CircleOp.circK]; constructive_ring

/-- k = 1: the shifted determinant determinant(I + A) − 1 turns matrix ◯ into scalar ◯. -/
theorem determinant_one_add_circ_sub_one (x y : TwoByTwoMatrix R) :
    determinant (add one (circ x y)) - 1 = CircleOp.circ (determinant (add one x) - 1) (determinant (add one y) - 1) := by
  rw [one_add_circ, determinant_of_product_equal_product_of_determinants]; unfold CircleOp.circ; constructive_ring

/-! ## 3. The off-diagonal entries set the dial -/

/-- determinant(I + M) − 1 = m₁₁ ◯[k] m₂₂ whenever m₁₂·m₂₁ = (1 − k)·m₁₁·m₂₂. -/
theorem determinant_one_add_sub_one_eq_circK_of_coupling (k : R) (m : TwoByTwoMatrix R)
    (coupling : m.topRight * m.bottomLeft = (1 - k) * m.topLeft * m.bottomRight) :
    determinant (add one m) - 1 = CircleOp.circK k m.topLeft m.bottomRight := by
  simp only [determinant, add, one, CircleOp.circK]; constructive_arith

/-- No coupling (diagonal): the circle operation, weight 1. -/
theorem determinant_one_add_diagonal_sub_one (p q : R) :
    determinant (add one (diagonal p q)) - 1 = CircleOp.circ p q := by
  simp only [diagonal, determinant, add, one, CircleOp.circ]; constructive_ring

/-- Rank one (m₁₂m₂₁ = m₁₁m₂₂, determinant 0): plain addition, weight 0. -/
theorem determinant_one_add_sub_one_eq_add_of_singular (m : TwoByTwoMatrix R)
    (singular : m.topRight * m.bottomLeft = m.topLeft * m.bottomRight) :
    determinant (add one m) - 1 = m.topLeft + m.bottomRight := by
  simp only [determinant, add, one]; constructive_arith

/-- Two by two, a matrix never commutes for free: order matters for matrix ◯. -/
theorem circ_not_comm :
    circ (⟨0, 1, 0, 0⟩ : TwoByTwoMatrix Int) ⟨0, 0, 1, 0⟩ ≠ circ ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by
  intro h
  have h1 := congrArg TwoByTwoMatrix.topLeft h
  revert h1
  decide

/-! ## 4. Rotations: the orthogonal condition is Xᵀ ◯[k] X = 0 -/

theorem transpose_one_add_smul_mul_self (k : R) (x : TwoByTwoMatrix R) :
    mul (transpose (add one (smul k x))) (add one (smul k x))
      = add one (smul k (circK k (transpose x) x)) := by
  apply TwoByTwoMatrix.ext <;> simp only [transpose, circK_eq_add_add_smul_mul, add, mul, smul, one] <;> constructive_ring

/-- For X = x·I + S, with S the skew matrix of y, so X = [[x, −y], [y, x]]: Xᵀ ◯[k] X is (2x + k(x² + y²))·I. -/
theorem circK_transpose_smul_one_add_skew_self (k x y : R) :
    circK k (transpose (add (smul x one) (skew y))) (add (smul x one) (skew y))
      = smul (2 * x + k * (x * x + y * y)) one := by
  apply TwoByTwoMatrix.ext <;> simp only [transpose, circK_eq_add_add_smul_mul, add, mul, smul, one, skew] <;> constructive_ring

/-- k = 0 drops the corner: the condition becomes Xᵀ + X = 0 (skew, the Lie algebra). -/
theorem circK_zero_transpose_self (x : TwoByTwoMatrix R) : circK 0 (transpose x) x = add (transpose x) x :=
  circK_zero_eq_add _ _

end Ring

end CircleOp.TwoByTwoMatrix

namespace LinearAlgebraCirc
open CircleOp

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-! ## 5. Three by three -/

namespace M3

def one : M3 R := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def zero : M3 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def add (x y : M3 R) : M3 R :=
  ⟨x.a11 + y.a11, x.a12 + y.a12, x.a13 + y.a13,
   x.a21 + y.a21, x.a22 + y.a22, x.a23 + y.a23,
   x.a31 + y.a31, x.a32 + y.a32, x.a33 + y.a33⟩
def smul (k : R) (x : M3 R) : M3 R :=
  ⟨k * x.a11, k * x.a12, k * x.a13, k * x.a21, k * x.a22, k * x.a23,
   k * x.a31, k * x.a32, k * x.a33⟩
def mul (x y : M3 R) : M3 R :=
  ⟨x.a11 * y.a11 + x.a12 * y.a21 + x.a13 * y.a31,
   x.a11 * y.a12 + x.a12 * y.a22 + x.a13 * y.a32,
   x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33,
   x.a21 * y.a11 + x.a22 * y.a21 + x.a23 * y.a31,
   x.a21 * y.a12 + x.a22 * y.a22 + x.a23 * y.a32,
   x.a21 * y.a13 + x.a22 * y.a23 + x.a23 * y.a33,
   x.a31 * y.a11 + x.a32 * y.a21 + x.a33 * y.a31,
   x.a31 * y.a12 + x.a32 * y.a22 + x.a33 * y.a32,
   x.a31 * y.a13 + x.a32 * y.a23 + x.a33 * y.a33⟩
def transpose (x : M3 R) : M3 R :=
  ⟨x.a11, x.a21, x.a31, x.a12, x.a22, x.a32, x.a13, x.a23, x.a33⟩
/-- e₁: the trace (the 3 one-by-one principal minors). -/
def tr (x : M3 R) : R := x.a11 + x.a22 + x.a33
/-- e₂: the 3 two-by-two principal minors. -/
def e2 (x : M3 R) : R :=
  (x.a11 * x.a22 - x.a12 * x.a21) + (x.a11 * x.a33 - x.a13 * x.a31)
    + (x.a22 * x.a33 - x.a23 * x.a32)
/-- e₃: the determinant (the 1 three-by-three minor). -/
def det (x : M3 R) : R :=
  x.a11 * (x.a22 * x.a33 - x.a23 * x.a32) - x.a12 * (x.a21 * x.a33 - x.a23 * x.a31)
    + x.a13 * (x.a21 * x.a32 - x.a22 * x.a31)

instance : Add (M3 R) := ⟨add⟩

/-- The operation on 3 × 3 matrices, A + B + A·B: page 0.1's, with the product for its cross term. -/
def circ : M3 R → M3 R → M3 R := composeWithCrossTerm mul

/-- The operation on 3 × 3 matrices on a dial k that is a number, A + B + k·(A·B). -/
def circK (k : R) : M3 R → M3 R → M3 R := composeWithCrossTerm fun x y => smul k (mul x y)

/-- The operation in the named pieces of this page. -/
theorem circ_eq_add_add_mul (first second : M3 R) :
    circ first second = add (add first second) (mul first second) := rfl
/-- The same with a dial. -/
theorem circK_eq_add_add_smul_mul (k : R) (first second : M3 R) :
    circK k first second = add (add first second) (smul k (mul first second)) := rfl

/-- D_k(A) = e₁ + k·e₂ + k²·e₃, so det(I + kA) = 1 + k·D_k(A). -/
def Dk (k : R) (x : M3 R) : R := tr x + k * e2 x + k * k * det x

theorem lift (x y : M3 R) : add one (circ x y) = mul (add one x) (add one y) := by
  apply M3.ext' <;> simp only [circ_eq_add_add_mul, add, mul, one] <;> constructive_ring

theorem wlift (k : R) (x y : M3 R) :
    add one (smul k (circK k x y)) = mul (add one (smul k x)) (add one (smul k y)) := by
  apply M3.ext' <;> simp only [circK_eq_add_add_smul_mul, add, mul, smul, one] <;> constructive_ring

theorem circ_assoc (x y z : M3 R) : circ (circ x y) z = circ x (circ y z) := by
  apply M3.ext' <;> simp only [circ_eq_add_add_mul, add, mul] <;> constructive_ring

theorem circ_zero (x : M3 R) : circ x zero = x := by
  apply M3.ext' <;> simp only [circ_eq_add_add_mul, add, mul, zero] <;> constructive_ring

/-- The circle-operation cube of a matrix: det(I + kA) = 1 + k·e₁ + k²·e₂ + k³·e₃. -/
theorem determinant_of_one_plus_multiple_equal_cubic_in_dial (k : R) (x : M3 R) :
    det (add one (smul k x)) = 1 + k * tr x + k * k * e2 x + k * k * k * det x := by
  simp only [det, tr, e2, add, smul, one]; constructive_ring

/-- k = 1: det(I + A) = 1 + e₁ + e₂ + e₃. -/
theorem determinant_of_one_plus_matrix_equal_one_plus_sum_of_invariants (x : M3 R) : det (add one x) = 1 + tr x + e2 x + det x := by
  simp only [det, tr, e2, add, one]; constructive_ring

set_option maxHeartbeats 2000000 in
theorem det_mul (x y : M3 R) : det (mul x y) = det x * det y := by
  simp only [det, mul]; constructive_ring

/-- The box picture: stretching the unit cube to (1 + a)(1 + b)(1 + c) adds 3 slabs,
    3 beams and 1 corner block: 1, 3, 3, 1. -/
theorem box_cube (a b c : R) :
    det (add one ⟨a, 0, 0, 0, b, 0, 0, 0, c⟩)
      = 1 + (a + b + c) + (a * b + a * c + b * c) + a * b * c := by
  simp only [det, add, one]; constructive_ring

/-- For a triangular matrix (eigenvalues on the diagonal) the shifted determinant is the
    circle operation of the eigenvalues, as the trace is their sum. -/
theorem triangular_eigen (x : M3 R) (h21 : x.a21 = 0) (h31 : x.a31 = 0) (h32 : x.a32 = 0) :
    det (add one x) - 1 = foldCirc [x.a11, x.a22, x.a33] := by
  simp only [det, add, one, foldCirc, CircleOp.circ]; rw [h21, h31, h32]; constructive_ring

theorem tr_add (x y : M3 R) : tr (add x y) = tr x + tr y := by
  simp only [tr, add]; constructive_ring

theorem orth_lift (k : R) (x : M3 R) :
    mul (transpose (add one (smul k x))) (add one (smul k x))
      = add one (smul k (circK k (transpose x) x)) := by
  apply M3.ext' <;> simp only [transpose, circK_eq_add_add_smul_mul, add, mul, smul, one] <;> constructive_ring

/-- The 3×3 dial homomorphism for every weight k at once (any commutative ring): k = 0 is trace additivity, and
    k ≠ 0 is det(I + kA) multiplicative. One identity of polynomials covers every k, so no case split is needed. -/
theorem Dk_hom (k : R) (x y : M3 R) : Dk k (circK k x y) = CircleOp.circK k (Dk k x) (Dk k y) := by
  simp only [Dk, tr, e2, det, circK_eq_add_add_smul_mul, add, smul, mul, CircleOp.circK]; constructive_ring

end M3

end Ring

/-! ## 6. Fields: the dial homomorphism in 3×3, inverses, Cayley, the KdV pair -/

end LinearAlgebraCirc

namespace CircleOp.TwoByTwoMatrix

section Field
variable {K : Type} [Lean.Grind.Field K]

theorem mul_inv (w : TwoByTwoMatrix K) (determinant_nonzero : determinant w ≠ 0) : mul w (inv w) = one := by
  have hd : determinant w = w.topLeft * w.bottomRight - w.topRight * w.bottomLeft := rfl
  apply TwoByTwoMatrix.ext <;> simp only [mul, inv, one] <;> constructive_arith

theorem eq_zero_of_one_add_eq_one {w : TwoByTwoMatrix K} (one_add_eq_one : add one w = one) : w = zero := by
  have h1 := congrArg TwoByTwoMatrix.topLeft one_add_eq_one
  have h2 := congrArg TwoByTwoMatrix.topRight one_add_eq_one
  have h3 := congrArg TwoByTwoMatrix.bottomLeft one_add_eq_one
  have h4 := congrArg TwoByTwoMatrix.bottomRight one_add_eq_one
  simp only [add, one] at h1 h2 h3 h4
  apply TwoByTwoMatrix.ext <;> simp only [zero] <;> constructive_arith

/-- Off the wall (determinant(I + A) ≠ 0) every matrix has a circle inverse: (I + A)⁻¹ − I. -/
theorem circ_inv_one_add_sub_one (x : TwoByTwoMatrix K) (determinant_nonzero : determinant (add one x) ≠ 0) :
    circ x (sub (inv (add one x)) one) = zero := by
  have hl := one_add_circ x (sub (inv (add one x)) one)
  have hz : add one (sub (inv (add one x)) one) = inv (add one x) := by
    apply TwoByTwoMatrix.ext <;> simp only [add, sub, one] <;> constructive_ring
  rw [hz, mul_inv (add one x) determinant_nonzero] at hl
  exact eq_zero_of_one_add_eq_one hl

/-- The inverse of a 2×2 matrix works from the front too: W⁻¹·W = I when det W ≠ 0. -/
theorem inv_mul (w : TwoByTwoMatrix K) (determinant_nonzero : determinant w ≠ 0) : mul (inv w) w = one := by
  have hd : determinant w = w.topLeft * w.bottomRight - w.topRight * w.bottomLeft := rfl
  apply TwoByTwoMatrix.ext <;> simp only [mul, inv, one] <;> constructive_arith

/-- **Off the wall a matrix carries its undo, on any matrix dial**: −A·(I + K·A)⁻¹.
    Plain words: when the slope I + K·A can be turned over, A can be taken off again, from either side.
    Formal: determinant(I + K·A) ≠ 0 gives an undo of A for A ∘ B = A + B + A·K·B. It is the undo from a reciprocal slope
    (`InvertibleUnder.ofSlopeInverse`, page 0.1.8), order kept. -/
def invertibleOffWall (k x : TwoByTwoMatrix K) (determinant_nonzero : determinant (add one (mul k x)) ≠ 0) :
    InvertibleUnder (CircleOp.circK k) 0 x :=
  .ofSlopeInverse k x (inv (add one (mul k x))) (mul_inv _ determinant_nonzero) (inv_mul _ determinant_nonzero)

/-- Matrix circle-operation subtraction X ⊟ A = (X − A)(I + A)⁻¹. -/
def circDifference (x a : TwoByTwoMatrix K) : TwoByTwoMatrix K := mul (sub x a) (inv (add one a))

/-- The difference of two matrices is composing with an undo, as on a dial (`CircleOp.msub_eq_difference_on_dial_one`). -/
theorem circDifference_eq_circK_inverse (x a : TwoByTwoMatrix K) (determinant_nonzero : determinant (add one (mul one a)) ≠ 0) :
    circDifference x a = CircleOp.circK one x (invertibleOffWall one a determinant_nonzero).inverse := by
  have own : mul one a = a := Lean.Grind.Semiring.one_mul a
  show (x - a) * inv (add one a) = x + -(a * inv (add one (mul one a))) + x * 1 * -(a * inv (add one (mul one a)))
  rw [own] at determinant_nonzero ⊢
  have turned : (1 + a) * inv (add one a) = 1 := mul_inv _ determinant_nonzero
  generalize inv (add one a) = c at turned ⊢
  have corner : a * c = 1 - c := by rw [← turned]; constructive_noncomm_ring
  calc (x - a) * c = x * c - a * c := by constructive_noncomm_ring
    _ = x + -(a * c) + x * 1 * -(a * c) := by rw [corner]; constructive_noncomm_ring

/-- ⊟ undoes ◯: (X ⊟ A) ◯ A = X, off the wall. -/
theorem circDifference_circ_cancel (x a : TwoByTwoMatrix K) (determinant_nonzero : determinant (add one a) ≠ 0) :
    circ (circDifference x a) a = x := by
  have off_wall : determinant (add one (mul one a)) ≠ 0 := by rwa [show mul one a = a from Lean.Grind.Semiring.one_mul a]
  rw [circDifference_eq_circK_inverse x a off_wall]
  exact (CircleOp.circK_one _ a).symm.trans ((invertibleOffWall one a off_wall).inverse_comp_cancel_right x)

theorem circ_mul_inv_sub_one (x w : TwoByTwoMatrix K) (determinant_nonzero : determinant w ≠ 0) :
    circ (mul (sub x (sub w one)) (inv w)) (sub w one) = x := by
  have whole : add one (sub w one) = w := by
    apply TwoByTwoMatrix.ext <;> simp only [sub, add, one] <;> constructive_ring
  have h := circDifference_circ_cancel x (sub w one) (by rwa [whole])
  unfold circDifference at h; rwa [whole] at h

/-- The rational rotation of s: the Cayley transform (I + S)⁻¹(I − S) of the skew matrix S = [[0, −s], [s, 0]]. -/
def rationalRotation (s : K) : TwoByTwoMatrix K := mul (inv (add one (skew s))) (sub one (skew s))

theorem determinant_one_add_skew (s : K) : determinant (add one (skew s)) = 1 + s * s := by
  simp only [determinant, add, one, skew]; constructive_ring

/-- The Cayley transform of a skew matrix is the rational rotation
    [[p, q], [−q, p]] with p = (1 − s²)/(1 + s²), q = 2s/(1 + s²). -/
theorem rational_rotation_entries_equal_half_angle_fractions (s : K) :
    rationalRotation s = ⟨(1 - s * s) / (1 + s * s), 2 * s / (1 + s * s),
                -(2 * s) / (1 + s * s), (1 - s * s) / (1 + s * s)⟩ := by
  apply TwoByTwoMatrix.ext <;>
  · simp only [rationalRotation, mul, inv]
    rw [determinant_one_add_skew]
    simp only [add, sub, one, skew]
    constructive_arith

/-- The Cayley transform is circle-operation subtraction of S from its transpose: I + (Sᵀ ⊟ S). -/
theorem rationalRotation_eq_one_add_circDifference (s : K) (one_add_mul_self_nonzero : 1 + s * s ≠ 0) :
    rationalRotation s = add one (circDifference (transpose (skew s)) (skew s)) := by
  rw [rational_rotation_entries_equal_half_angle_fractions s]
  apply TwoByTwoMatrix.ext <;>
  · simp only [circDifference, mul, inv]
    rw [determinant_one_add_skew]
    simp only [add, sub, one, skew, transpose]
    constructive_arith

/-- The Cayley point lies on the unit circle (the matrix is a rotation). -/
theorem rational_rotation_on_unit_circle (s : K) (one_add_mul_self_nonzero : 1 + s * s ≠ 0) :
    ((1 - s * s) / (1 + s * s)) * ((1 - s * s) / (1 + s * s))
      + (2 * s / (1 + s * s)) * (2 * s / (1 + s * s)) = 1 := by
  constructive_arith

/-- The same point, shifted by −1, satisfies the k = 1 rotation condition 2x + x² + y² = 0:
    it lies on the circle centred at the wall −1. -/
theorem rationalRotation.two_mul_add_mul_self_add_mul_self_eq_zero (s : K)
    (one_add_mul_self_nonzero : 1 + s * s ≠ 0) :
    2 * ((1 - s * s) / (1 + s * s) - 1)
      + ((1 - s * s) / (1 + s * s) - 1) * ((1 - s * s) / (1 + s * s) - 1)
      + (2 * s / (1 + s * s)) * (2 * s / (1 + s * s)) = 0 := by
  constructive_arith

end Field

end CircleOp.TwoByTwoMatrix

namespace LinearAlgebraCirc
open CircleOp

section Field
variable {K : Type} [Lean.Grind.Field K]

/-- The weighted rotation condition is a circle through 0 centred at the weighted wall −1/k. -/
theorem rotation_circle (k x y : K) (hk : k ≠ 0) :
    2 * x + k * (x * x + y * y) = 0 ↔ (x + 1 / k) * (x + 1 / k) + y * y = (1 / k) * (1 / k) := by
  constructor
  · intro h; constructive_arith
  · intro h; constructive_arith

/-- The KdV two-soliton: with the Cauchy-type coupling m² = 4k₁k₂/(k₁ + k₂)²·E₁E₂,
    det(I + M) is Hirota's τ = 1 + E₁ + E₂ + ((k₁ − k₂)/(k₁ + k₂))²·E₁E₂. -/
theorem kdv_two_soliton (k1 k2 E1 E2 m : K) (hs : k1 + k2 ≠ 0)
    (hm : m * m = 4 * k1 * k2 / ((k1 + k2) * (k1 + k2)) * E1 * E2) :
    TwoByTwoMatrix.determinant (TwoByTwoMatrix.add TwoByTwoMatrix.one ⟨E1, m, m, E2⟩)
      = 1 + E1 + E2 + ((k1 - k2) / (k1 + k2)) * ((k1 - k2) / (k1 + k2)) * E1 * E2 := by
  simp only [TwoByTwoMatrix.determinant, TwoByTwoMatrix.add, TwoByTwoMatrix.one]; constructive_arith

end Field

/-! ## 7. Fused-linear maps: linear maps about the wall corner (−1, −1) -/

section Fused
variable {R : Type} [Lean.Grind.CommRing R]

/-- The fused addition (the rung below the circle operation): u + v + 1, zero −1.
  Lineage: one of five earlier names for the rung-1 "or"; the unified, standalone
    version is `RungOne.sadd` (Foundations.Lean_0_4_3__RungOneSemiring), and
    Foundations.Lean_0_4_3__RungOneLineage proves the two agree. Standard name: shifted add, the
    "or" of the ring (R, a+b+1, a+b+ab) obtained by transport along x ↦ x − 1. -/
def sadd (u v : R) : R := u + v + 1

/-- A fused-linear map: shift to the box corner, apply M, shift back. -/
def fl1 (m : TwoByTwoMatrix R) (v1 v2 : R) : R := -1 + (m.topLeft * (1 + v1) + m.topRight * (1 + v2))
def fl2 (m : TwoByTwoMatrix R) (v1 v2 : R) : R := -1 + (m.bottomLeft * (1 + v1) + m.bottomRight * (1 + v2))

theorem fl_fixes_wall (m : TwoByTwoMatrix R) : fl1 m (-1) (-1) = -1 ∧ fl2 m (-1) (-1) = -1 := by
  unfold fl1 fl2; constructor <;> constructive_ring

theorem fl_sadd (m : TwoByTwoMatrix R) (u1 u2 v1 v2 : R) :
    fl1 m (sadd u1 v1) (sadd u2 v2) = sadd (fl1 m u1 u2) (fl1 m v1 v2) ∧
    fl2 m (sadd u1 v1) (sadd u2 v2) = sadd (fl2 m u1 u2) (fl2 m v1 v2) := by
  unfold fl1 fl2 sadd; constructor <;> constructive_ring

theorem fl_scale (m : TwoByTwoMatrix R) (c v1 v2 : R) :
    fl1 m (circ c v1) (circ c v2) = circ c (fl1 m v1 v2) ∧
    fl2 m (circ c v1) (circ c v2) = circ c (fl2 m v1 v2) := by
  unfold fl1 fl2 circ; constructor <;> constructive_ring

/-- Combining with a by the circle operation is zooming by 1 + a about the wall −1. -/
theorem circ_is_zoom (a x : R) : circ a x - (-1) = (1 + a) * (x - (-1)) := by
  unfold circ; constructive_ring

end Fused

/-! ## 8. Rate space: monomial maps and exponent matrices -/

section Monomial
variable {R : Type} [Lean.Grind.CommRing R]

theorem pow_mul'' (a : R) (m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, ih, Nat.mul_succ, OrderedFieldFacts.pow_add]

/-- A monomial map, first coordinate, in circle-operation coordinates: (1 + x₁)^p (1 + x₂)^q − 1. -/
def mono (p q : Nat) (x1 x2 : R) : R := (1 + x1) ^ p * (1 + x2) ^ q - 1

/-- Monomial maps are the linear maps of rate space: they turn ◯ into ◯. -/
theorem mono_hom (p q : Nat) (x1 x2 y1 y2 : R) :
    mono p q (circ x1 y1) (circ x2 y2) = circ (mono p q x1 x2) (mono p q y1 y2) := by
  have s (x y : R) : 1 + mono p q x y = (1 + x) ^ p * (1 + y) ^ q := by unfold mono; constructive_ring
  apply eq_circ_of_one_add_eq_mul
  rw [s, s, s, slope_of_circ_equal_product_of_slopes, slope_of_circ_equal_product_of_slopes, OrderedFieldFacts.mul_pow, OrderedFieldFacts.mul_pow]; constructive_ring

/-- Composing monomial maps multiplies exponent matrices (first row shown; the second row is
    the same statement with the other row of exponents). -/
theorem mono_compose (u1 u2 : R) (a b c d e f : Nat) :
    (u1 ^ a * u2 ^ b) ^ c * (u1 ^ d * u2 ^ e) ^ f = u1 ^ (a * c + d * f) * u2 ^ (b * c + e * f) := by
  rw [OrderedFieldFacts.mul_pow, OrderedFieldFacts.mul_pow, pow_mul'', pow_mul'', pow_mul'', pow_mul'', OrderedFieldFacts.pow_add, OrderedFieldFacts.pow_add]
  generalize u1 ^ (a * c) = A1
  generalize u1 ^ (d * f) = A2
  generalize u2 ^ (b * c) = B1
  generalize u2 ^ (e * f) = B2
  constructive_ring

end Monomial

end LinearAlgebraCirc
