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

/-- The circle operation on matrices: A ∘ B = A + B + A·B. -/
def circ (x y : TwoByTwoMatrix R) : TwoByTwoMatrix R := add (add x y) (mul x y)

/-- The circle operation on matrices with dial k, a number: A ∘ₖ B = A + B + k·(A·B). -/
def circK (k : R) (x y : TwoByTwoMatrix R) : TwoByTwoMatrix R := add (add x y) (smul k (mul x y))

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
