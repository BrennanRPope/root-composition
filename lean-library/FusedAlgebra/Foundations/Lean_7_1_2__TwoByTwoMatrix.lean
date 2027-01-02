/-
  FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix: the one two-by-two matrix of the library (tree 7.1.2)

  A 2×2 matrix written out as its four entries, over any commutative ring, with the usual operations: sum, difference,
  product, scaling, negative, transpose, trace, determinant and, over a field, the inverse. On top of them the operation at
  the level of matrices: A ∘ B = A + B + A·B and, on dial k, A ∘ₖ B = A + B + k·(A·B).

  **The picture.** The four entries say where the two unit arrows go, so a matrix moves a square to a parallelogram. The
  determinant is that parallelogram's signed area, and the trace is the first-order part of the area's change when the
  matrix is nearly the identity.

  **Why it is here.** Pages that need a 2×2 matrix use this one, so what is proved about it on one page can be used on
  every other. The facts are on the page they were proved for, `Topics/Lean_7_1_2__LinearAlgebra`, under this type's name.

  Known math throughout. Core Lean has no matrix type. Mathlib's `Matrix (Fin 2) (Fin 2) R` is the general one, and the
  Mathlib edition uses it; the core library doesn't import Mathlib, and with the entries written out a ring prover checks an
  identity of matrices entry by entry. Core Lean only: no `sorry`, no real numbers, no choice.
-/
import FusedAlgebra.Lean_0_1__Base

namespace CircleOp

/-- A 2×2 matrix, by its four entries: the top row, then the bottom row, so ⟨a, b, c, d⟩ is [[a, b], [c, d]]. -/
structure TwoByTwoMatrix (R : Type) where
  topLeft : R
  topRight : R
  bottomLeft : R
  bottomRight : R
deriving DecidableEq, Repr

namespace TwoByTwoMatrix

-- `ext` and `ext_iff` are written out here, not left to `@[ext]` on the structure, so that they stand in a file and a
-- repeat of them elsewhere can name them (docs/REVIEW.md). `iff := false` because `ext_iff` is stated below.
/-- Two matrices with the same four entries are equal. -/
@[ext (iff := false)] theorem ext {R : Type} {x y : TwoByTwoMatrix R} (topLeft : x.topLeft = y.topLeft) (topRight : x.topRight = y.topRight)
    (bottomLeft : x.bottomLeft = y.bottomLeft) (bottomRight : x.bottomRight = y.bottomRight) : x = y := by
  cases x; cases y; cases topLeft; cases topRight; cases bottomLeft; cases bottomRight; rfl

/-- Two matrices are equal exactly when their four entries are. -/
theorem ext_iff {R : Type} {x y : TwoByTwoMatrix R} :
    x = y ↔ x.topLeft = y.topLeft ∧ x.topRight = y.topRight ∧ x.bottomLeft = y.bottomLeft ∧ x.bottomRight = y.bottomRight :=
  ⟨fun same => same ▸ ⟨rfl, rfl, rfl, rfl⟩, fun same => ext same.1 same.2.1 same.2.2.1 same.2.2.2⟩

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-- The identity matrix, [[1, 0], [0, 1]]: it leaves every arrow where it is. -/
def one : TwoByTwoMatrix R := ⟨1, 0, 0, 1⟩

/-- The matrix of four 0s. -/
def zero : TwoByTwoMatrix R := ⟨0, 0, 0, 0⟩

/-- The matrix of the numbers p and q on the diagonal: it scales the first direction by p and the second by q. -/
def diagonal (p q : R) : TwoByTwoMatrix R := ⟨p, 0, 0, q⟩

/-- The number t as a matrix, t times the identity: it scales every direction by t. -/
def scalar (t : R) : TwoByTwoMatrix R := ⟨t, 0, 0, t⟩

/-- The sum, entry by entry. -/
def add (x y : TwoByTwoMatrix R) : TwoByTwoMatrix R :=
  ⟨x.topLeft + y.topLeft, x.topRight + y.topRight, x.bottomLeft + y.bottomLeft, x.bottomRight + y.bottomRight⟩

/-- The difference, entry by entry. -/
def sub (x y : TwoByTwoMatrix R) : TwoByTwoMatrix R :=
  ⟨x.topLeft - y.topLeft, x.topRight - y.topRight, x.bottomLeft - y.bottomLeft, x.bottomRight - y.bottomRight⟩

/-- The negative, entry by entry. -/
def neg (x : TwoByTwoMatrix R) : TwoByTwoMatrix R := ⟨-x.topLeft, -x.topRight, -x.bottomLeft, -x.bottomRight⟩

/-- The product, rows of x times columns of y: do y, then x. -/
def mul (x y : TwoByTwoMatrix R) : TwoByTwoMatrix R :=
  ⟨x.topLeft * y.topLeft + x.topRight * y.bottomLeft, x.topLeft * y.topRight + x.topRight * y.bottomRight,
   x.bottomLeft * y.topLeft + x.bottomRight * y.bottomLeft, x.bottomLeft * y.topRight + x.bottomRight * y.bottomRight⟩

/-- Every entry multiplied by the number c. -/
def smul (c : R) (x : TwoByTwoMatrix R) : TwoByTwoMatrix R :=
  ⟨c * x.topLeft, c * x.topRight, c * x.bottomLeft, c * x.bottomRight⟩

/-- The n-th power x·x·…·x, with the identity for n = 0: do x, n times. -/
def pow (x : TwoByTwoMatrix R) : Nat → TwoByTwoMatrix R
  | 0 => one
  | n + 1 => mul x (pow x n)

/-- The transpose: rows become columns. -/
def transpose (x : TwoByTwoMatrix R) : TwoByTwoMatrix R := ⟨x.topLeft, x.bottomLeft, x.topRight, x.bottomRight⟩

/-- The trace: the sum of the two entries on the diagonal. -/
def trace (x : TwoByTwoMatrix R) : R := x.topLeft + x.bottomRight

/-- The determinant ad − bc: the signed area of the parallelogram that the unit square becomes. -/
def determinant (x : TwoByTwoMatrix R) : R := x.topLeft * x.bottomRight - x.topRight * x.bottomLeft

/-! ## The signs `+`, `-` and `*`

The same three operations written with the usual signs, and each entry of a sum, a difference and a product. -/

instance : Add (TwoByTwoMatrix R) := ⟨add⟩
instance : Sub (TwoByTwoMatrix R) := ⟨sub⟩
instance : Mul (TwoByTwoMatrix R) := ⟨mul⟩

/-- The top left entry of a sum. -/
@[simp] theorem topLeft_add (x y : TwoByTwoMatrix R) : (x + y).topLeft = x.topLeft + y.topLeft := rfl
/-- The top right entry of a sum. -/
@[simp] theorem topRight_add (x y : TwoByTwoMatrix R) : (x + y).topRight = x.topRight + y.topRight := rfl
/-- The bottom left entry of a sum. -/
@[simp] theorem bottomLeft_add (x y : TwoByTwoMatrix R) : (x + y).bottomLeft = x.bottomLeft + y.bottomLeft := rfl
/-- The bottom right entry of a sum. -/
@[simp] theorem bottomRight_add (x y : TwoByTwoMatrix R) : (x + y).bottomRight = x.bottomRight + y.bottomRight := rfl
/-- The top left entry of a difference. -/
@[simp] theorem topLeft_sub (x y : TwoByTwoMatrix R) : (x - y).topLeft = x.topLeft - y.topLeft := rfl
/-- The top right entry of a difference. -/
@[simp] theorem topRight_sub (x y : TwoByTwoMatrix R) : (x - y).topRight = x.topRight - y.topRight := rfl
/-- The bottom left entry of a difference. -/
@[simp] theorem bottomLeft_sub (x y : TwoByTwoMatrix R) : (x - y).bottomLeft = x.bottomLeft - y.bottomLeft := rfl
/-- The bottom right entry of a difference. -/
@[simp] theorem bottomRight_sub (x y : TwoByTwoMatrix R) : (x - y).bottomRight = x.bottomRight - y.bottomRight := rfl
/-- The top left entry of a product. -/
@[simp] theorem topLeft_mul (x y : TwoByTwoMatrix R) : (x * y).topLeft = x.topLeft * y.topLeft + x.topRight * y.bottomLeft :=
  rfl
/-- The top right entry of a product. -/
@[simp] theorem topRight_mul (x y : TwoByTwoMatrix R) : (x * y).topRight = x.topLeft * y.topRight + x.topRight * y.bottomRight :=
  rfl
/-- The bottom left entry of a product. -/
@[simp] theorem bottomLeft_mul (x y : TwoByTwoMatrix R) : (x * y).bottomLeft = x.bottomLeft * y.topLeft + x.bottomRight * y.bottomLeft :=
  rfl
/-- The bottom right entry of a product. -/
@[simp] theorem bottomRight_mul (x y : TwoByTwoMatrix R) : (x * y).bottomRight = x.bottomLeft * y.topRight + x.bottomRight * y.bottomRight :=
  rfl

/-! ## A ring where order matters

With this the base facts of the operation (page 0.1), the moves on a chain (page 9.2.5.9) and the facts about loops (page
9.2.5.9.2) read on matrices as they stand, and no page has to check them entry by entry again. -/

open Lean.Grind in
attribute [local instance] Semiring.natCast Ring.intCast in
/-- **Two-by-two matrices are a ring** whenever their entries are a commutative one: every law is the entries' law. Products need not
    commute. -/
instance instRing : Ring (TwoByTwoMatrix R) where
  natCast := ⟨fun n => ⟨n, 0, 0, n⟩⟩
  intCast := ⟨fun i => ⟨i, 0, 0, i⟩⟩
  ofNat n := ⟨⟨OfNat.ofNat n, 0, 0, OfNat.ofNat n⟩⟩
  npow := ⟨fun x n => n.rec one fun _ power => mul power x⟩
  neg := neg
  nsmul := ⟨fun n x => mul ⟨n, 0, 0, n⟩ x⟩
  zsmul := ⟨fun i x => mul ⟨i, 0, 0, i⟩ x⟩
  add_zero x := by apply TwoByTwoMatrix.ext <;> exact AddCommMonoid.add_zero _
  add_comm x y := by apply TwoByTwoMatrix.ext <;> exact AddCommMonoid.add_comm _ _
  add_assoc x y z := by apply TwoByTwoMatrix.ext <;> exact AddCommMonoid.add_assoc _ _ _
  mul_assoc x y z := by
    show mul (mul x y) z = mul x (mul y z); apply TwoByTwoMatrix.ext <;> simp only [mul] <;> constructive_ring
  mul_one x := by show mul x ⟨1, 0, 0, 1⟩ = x; apply TwoByTwoMatrix.ext <;> simp only [mul] <;> constructive_ring
  one_mul x := by show mul ⟨1, 0, 0, 1⟩ x = x; apply TwoByTwoMatrix.ext <;> simp only [mul] <;> constructive_ring
  left_distrib x y z := by
    show mul x (add y z) = add (mul x y) (mul x z); apply TwoByTwoMatrix.ext <;> simp only [mul, add] <;> constructive_ring
  right_distrib x y z := by
    show mul (add x y) z = add (mul x z) (mul y z); apply TwoByTwoMatrix.ext <;> simp only [mul, add] <;> constructive_ring
  zero_mul x := by show mul ⟨0, 0, 0, 0⟩ x = ⟨0, 0, 0, 0⟩; apply TwoByTwoMatrix.ext <;> simp only [mul] <;> constructive_ring
  mul_zero x := by show mul x ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩; apply TwoByTwoMatrix.ext <;> simp only [mul] <;> constructive_ring
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply TwoByTwoMatrix.ext
    · exact Semiring.ofNat_succ n
    · exact (AddCommMonoid.add_zero (0 : R)).symm
    · exact (AddCommMonoid.add_zero (0 : R)).symm
    · exact Semiring.ofNat_succ n
  ofNat_eq_natCast n := by
    apply TwoByTwoMatrix.ext
    · exact Semiring.ofNat_eq_natCast n
    · rfl
    · rfl
    · exact Semiring.ofNat_eq_natCast n
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel x := by show add (neg x) x = ⟨0, 0, 0, 0⟩; apply TwoByTwoMatrix.ext <;> simp only [add, neg] <;> constructive_ring
  sub_eq_add_neg x y := by show sub x y = add x (neg y); apply TwoByTwoMatrix.ext <;> simp only [add, sub, neg] <;> constructive_ring
  neg_zsmul i x := by
    show mul ⟨((-i : Int) : R), 0, 0, ((-i : Int) : R)⟩ x = neg (mul ⟨(i : R), 0, 0, (i : R)⟩ x)
    rw [Ring.intCast_neg]; apply TwoByTwoMatrix.ext <;> simp only [mul, neg] <;> constructive_ring
  zsmul_natCast_eq_nsmul n x := by
    show mul ⟨((n : Int) : R), 0, 0, ((n : Int) : R)⟩ x = mul ⟨(n : R), 0, 0, (n : R)⟩ x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    apply TwoByTwoMatrix.ext
    · exact Ring.intCast_ofNat n
    · rfl
    · rfl
    · exact Ring.intCast_ofNat n
  intCast_neg i := by
    apply TwoByTwoMatrix.ext
    · exact Ring.intCast_neg i
    · show (0 : R) = -0; constructive_ring
    · show (0 : R) = -0; constructive_ring
    · exact Ring.intCast_neg i

/-! ## The operation on matrices

Matrices are a ring, so the operation on them is the one of page 0.1 and nothing new. Order matters, and the dial can itself be a
matrix, A ∘ₖ B = A + B + A·k·B. The two names here are its settings at dial 1 and at a dial that is a number. -/

/-- The circle operation on matrices: A ∘ B = A + B + A·B. It is page 0.1's, on the ring of matrices. -/
def circ : TwoByTwoMatrix R → TwoByTwoMatrix R → TwoByTwoMatrix R := CircleOp.circ

/-- The circle operation on matrices with dial k, a number: A ∘ₖ B = A + B + k·(A·B). It is page 0.1's, with the matrix k·1 on
    the dial. -/
def circK (k : R) : TwoByTwoMatrix R → TwoByTwoMatrix R → TwoByTwoMatrix R := CircleOp.circK (scalar k)

/-- The same operation in the named pieces of this page. -/
theorem circ_eq_add_add_mul (x y : TwoByTwoMatrix R) : circ x y = add (add x y) (mul x y) := rfl

/-- On a dial that is a number, the dial comes out in front: A + B + k·(A·B). -/
theorem circK_eq_add_add_smul_mul (k : R) (x y : TwoByTwoMatrix R) : circK k x y = add (add x y) (smul k (mul x y)) := by
  show add (add x y) (mul (mul x (scalar k)) y) = _
  apply TwoByTwoMatrix.ext <;> simp only [add, smul, mul, scalar] <;> constructive_ring

end Ring

section Field
variable {K : Type} [Lean.Grind.Field K]

/-- The inverse: swap the diagonal, negate the other two entries, divide by the determinant. Where the determinant is 0
there is no inverse, and this gives the matrix of 0s, since dividing by 0 gives 0 here. -/
def inv (x : TwoByTwoMatrix K) : TwoByTwoMatrix K :=
  ⟨x.bottomRight / determinant x, -x.topRight / determinant x, -x.bottomLeft / determinant x, x.topLeft / determinant x⟩

end Field

end TwoByTwoMatrix

end CircleOp
