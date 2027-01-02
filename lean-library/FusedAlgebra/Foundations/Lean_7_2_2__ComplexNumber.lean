/-
  FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber: the one complex number of the library (tree 7.2.2)

  A complex number re + im·i written out as its two parts, over any commutative ring: whole numbers give the Gaussian
  integers, fractions the Gaussian rationals, constructive reals the constructive complex numbers (page 9.2.5.4.54), and
  complex numbers themselves the joint value of two cells (page 4.4.29.32). With the usual operations: sum, difference,
  product, powers, conjugate and squared norm. At the end, the unit circle: the complex numbers of length one, with
  multiplying.

  **The picture.** The two parts say where a point of the plane is. Multiplying by a number turns the plane and stretches
  it, i is the quarter turn, the conjugate is the mirror across the real line, and the squared norm is the squared distance
  from 0.

  **Why it is here.** Pages that need a complex number use this one, so what is proved about it on one page can be used on
  every other. Some older pages still write out their own; moving them here is future work. It is one case of the pair on
  two dials, `QuadraticNumber k d` (page 0.1.9), whose product is this one at k = 0, d = 1. The operation on the complex plane,
  seen from the wall, is on the page `Topics/Lean_7_2_2__ComplexAnalysis`.

  Known math throughout. Core Lean has no complex numbers. Mathlib's `Complex` is the case of real parts; the names `re` and
  `im` are Mathlib's. Core Lean only: no `sorry`, no real numbers, no choice.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CircleOp

/-- A complex number by its two parts: ⟨a, b⟩ is a + b·i. -/
structure ComplexNumber (R : Type) where
  /-- The real part. -/
  re : R
  /-- The imaginary part, the number in front of i. -/
  im : R
deriving DecidableEq, Repr

namespace ComplexNumber

-- `ext` and `ext_iff` are written out here, not left to `@[ext]` on the structure, so that they stand in a file and a
-- repeat of them elsewhere can name them (docs/REVIEW.md). `iff := false` because `ext_iff` is stated below.
/-- Two complex numbers with the same two parts are equal. -/
@[ext (iff := false)] theorem ext {R : Type} {x y : ComplexNumber R} (same_re : x.re = y.re) (same_im : x.im = y.im) : x = y := by
  cases x; cases y; dsimp only at same_re same_im; subst same_re; subst same_im; rfl

/-- Two complex numbers are equal exactly when both parts are. -/
theorem ext_iff {R : Type} {x y : ComplexNumber R} : x = y ↔ x.re = y.re ∧ x.im = y.im :=
  ⟨fun same => same ▸ ⟨rfl, rfl⟩, fun same => ext same.1 same.2⟩

variable {R : Type} [Lean.Grind.CommRing R]

/-! ## The operations -/

/-- The number 1. -/
def one : ComplexNumber R := ⟨1, 0⟩
/-- The number 0. -/
def zero : ComplexNumber R := ⟨0, 0⟩
/-- The wall of dial 1: the number −1. -/
def wall : ComplexNumber R := ⟨-1, 0⟩
/-- **The imaginary unit** i = ⟨0, 1⟩: the quarter turn's image of 1. -/
def imaginaryUnit : ComplexNumber R := ⟨0, 1⟩
/-- **The quarter step** i − 1 = ⟨−1, 1⟩: its slope 1 + (i − 1) is i, so combining with it by the operation is a quarter
turn about the wall −1. -/
def quarterStep : ComplexNumber R := ⟨-1, 1⟩
/-- The sum, part by part. -/
def add (z w : ComplexNumber R) : ComplexNumber R := ⟨z.re + w.re, z.im + w.im⟩
/-- The difference, part by part. -/
def sub (z w : ComplexNumber R) : ComplexNumber R := ⟨z.re - w.re, z.im - w.im⟩
/-- The product, from i·i = −1: sizes multiply and turns add. -/
def mul (z w : ComplexNumber R) : ComplexNumber R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
/-- **Squared norm**, the squared length |z|² = re² + im². -/
def squaredNorm (z : ComplexNumber R) : R := z.re * z.re + z.im * z.im

/-! ## Two first facts -/

/-- i · i = −1 with the wall written out: the quarter turn twice is the half turn. -/
theorem mul_imaginaryUnit_imaginaryUnit_eq_wall : mul (imaginaryUnit : ComplexNumber R) imaginaryUnit = wall := by
  apply ComplexNumber.ext <;> simp only [mul, imaginaryUnit, wall] <;> constructive_ring

/-- Lengths multiply (Brahmagupta–Fibonacci two-square identity). -/
theorem squared_norm_of_product_equal_product_of_squared_norms (z w : ComplexNumber R) : squaredNorm (mul z w) = squaredNorm z * squaredNorm w := by
  simp only [squaredNorm, mul]; constructive_ring

/-! ## Complex numbers form a commutative ring

The sums and products, with negation, numerals and powers, satisfy every ring law, so `ComplexNumber R` is a
`Lean.Grind.CommRing` whenever `R` is: `z + w`, `z * w` and `constructive_ring` work on complex numbers as on any ring. Each
law is the matching law of the parts. -/

section Ring
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

instance : Add (ComplexNumber R) := ⟨add⟩
instance : Mul (ComplexNumber R) := ⟨mul⟩
instance : Neg (ComplexNumber R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (ComplexNumber R) := ⟨sub⟩
instance : NatCast (ComplexNumber R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (ComplexNumber R) := ⟨fun i => ⟨i, 0⟩⟩
instance (n : Nat) : OfNat (ComplexNumber R) n := ⟨⟨OfNat.ofNat n, 0⟩⟩
/-- Whole powers by repeated products. -/
def pow (z : ComplexNumber R) : Nat → ComplexNumber R
  | 0 => one
  | n + 1 => mul (pow z n) z
instance : HPow (ComplexNumber R) Nat (ComplexNumber R) := ⟨pow⟩
instance : SMul Nat (ComplexNumber R) := ⟨fun n z => mul (n : ComplexNumber R) z⟩
instance : SMul Int (ComplexNumber R) := ⟨fun i z => mul (i : ComplexNumber R) z⟩

/-- The real part of a sum. -/
@[simp] theorem re_add (z w : ComplexNumber R) : (z + w).re = z.re + w.re := rfl
/-- The imaginary part of a sum. -/
@[simp] theorem im_add (z w : ComplexNumber R) : (z + w).im = z.im + w.im := rfl
/-- The real part of a difference. -/
@[simp] theorem re_sub (z w : ComplexNumber R) : (z - w).re = z.re - w.re := rfl
/-- The imaginary part of a difference. -/
@[simp] theorem im_sub (z w : ComplexNumber R) : (z - w).im = z.im - w.im := rfl
/-- The real part of a product. -/
@[simp] theorem re_mul (z w : ComplexNumber R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
/-- The imaginary part of a product. -/
@[simp] theorem im_mul (z w : ComplexNumber R) : (z * w).im = z.re * w.im + z.im * w.re := rfl
/-- The real part of 0 is 0. -/
@[simp] theorem re_zero : (0 : ComplexNumber R).re = 0 := rfl
/-- The imaginary part of 0 is 0. -/
@[simp] theorem im_zero : (0 : ComplexNumber R).im = 0 := rfl
/-- The real part of 1 is 1. -/
@[simp] theorem re_one : (1 : ComplexNumber R).re = 1 := rfl
/-- The imaginary part of 1 is 0. -/
@[simp] theorem im_one : (1 : ComplexNumber R).im = 0 := rfl

/-- **Complex numbers are a commutative ring** whenever their parts are: every law is the parts' law. -/
instance instCommutativeRing : CommRing (ComplexNumber R) where
  add_zero z := ComplexNumber.ext (by show z.re + 0 = z.re; constructive_ring) (by show z.im + 0 = z.im; constructive_ring)
  add_comm z w := ComplexNumber.ext (by show z.re + w.re = w.re + z.re; constructive_ring) (by show z.im + w.im = w.im + z.im; constructive_ring)
  add_assoc z w u := ComplexNumber.ext (by show z.re + w.re + u.re = z.re + (w.re + u.re); constructive_ring)
    (by show z.im + w.im + u.im = z.im + (w.im + u.im); constructive_ring)
  mul_assoc z w u := ComplexNumber.ext
    (by show (z.re * w.re - z.im * w.im) * u.re - (z.re * w.im + z.im * w.re) * u.im =
          z.re * (w.re * u.re - w.im * u.im) - z.im * (w.re * u.im + w.im * u.re); constructive_ring)
    (by show (z.re * w.re - z.im * w.im) * u.im + (z.re * w.im + z.im * w.re) * u.re =
          z.re * (w.re * u.im + w.im * u.re) + z.im * (w.re * u.re - w.im * u.im); constructive_ring)
  mul_one z := ComplexNumber.ext (by show z.re * 1 - z.im * 0 = z.re; constructive_ring) (by show z.re * 0 + z.im * 1 = z.im; constructive_ring)
  one_mul z := ComplexNumber.ext (by show 1 * z.re - 0 * z.im = z.re; constructive_ring) (by show 1 * z.im + 0 * z.re = z.im; constructive_ring)
  left_distrib z w u := ComplexNumber.ext
    (by show z.re * (w.re + u.re) - z.im * (w.im + u.im) = (z.re * w.re - z.im * w.im) + (z.re * u.re - z.im * u.im); constructive_ring)
    (by show z.re * (w.im + u.im) + z.im * (w.re + u.re) = (z.re * w.im + z.im * w.re) + (z.re * u.im + z.im * u.re); constructive_ring)
  right_distrib z w u := ComplexNumber.ext
    (by show (z.re + w.re) * u.re - (z.im + w.im) * u.im = (z.re * u.re - z.im * u.im) + (w.re * u.re - w.im * u.im); constructive_ring)
    (by show (z.re + w.re) * u.im + (z.im + w.im) * u.re = (z.re * u.im + z.im * u.re) + (w.re * u.im + w.im * u.re); constructive_ring)
  zero_mul z := ComplexNumber.ext (by show 0 * z.re - 0 * z.im = 0; constructive_ring) (by show 0 * z.im + 0 * z.re = 0; constructive_ring)
  mul_zero z := ComplexNumber.ext (by show z.re * 0 - z.im * 0 = 0; constructive_ring) (by show z.re * 0 + z.im * 0 = 0; constructive_ring)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ComplexNumber.ext (Semiring.ofNat_succ n) (by show (0 : R) = 0 + 0; constructive_ring)
  neg_add_cancel z := ComplexNumber.ext (by show -z.re + z.re = 0; constructive_ring) (by show -z.im + z.im = 0; constructive_ring)
  sub_eq_add_neg z w := ComplexNumber.ext (by show z.re - w.re = z.re + -w.re; constructive_ring) (by show z.im - w.im = z.im + -w.im; constructive_ring)
  neg_zsmul i z := ComplexNumber.ext
    (by show ((-i : Int) : R) * z.re - 0 * z.im = -((i : R) * z.re - 0 * z.im); rw [Ring.intCast_neg]; constructive_ring)
    (by show ((-i : Int) : R) * z.im + 0 * z.re = -((i : R) * z.im + 0 * z.re); rw [Ring.intCast_neg]; constructive_ring)
  zsmul_natCast_eq_nsmul n z := ComplexNumber.ext
    (by show ((n : Int) : R) * z.re - 0 * z.im = (n : R) * z.re - 0 * z.im; rw [Ring.intCast_natCast])
    (by show ((n : Int) : R) * z.im + 0 * z.re = (n : R) * z.im + 0 * z.re; rw [Ring.intCast_natCast])
  intCast_ofNat n := ComplexNumber.ext (Ring.intCast_ofNat n) rfl
  intCast_neg i := ComplexNumber.ext (Ring.intCast_neg i) (by show (0 : R) = -0; constructive_ring)
  mul_comm z w := ComplexNumber.ext (by show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; constructive_ring)
    (by show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; constructive_ring)
  ofNat_eq_natCast n := ComplexNumber.ext (Semiring.ofNat_eq_natCast n) rfl

/-- **Complex conjugate**: the mirror across the real line, ⟨re, −im⟩.
    Plain words: flip the picture top to bottom; the real line stays put.
    Formal: conjugate ⟨a, b⟩ = ⟨a, −b⟩. Standard terms: complex conjugation (z̄, z*). -/
def conjugate (z : ComplexNumber R) : ComplexNumber R := ⟨z.re, -z.im⟩

/-- A real number as a complex number, ⟨r, 0⟩. -/
def ofReal (r : R) : ComplexNumber R := ⟨r, 0⟩

/-- A number times a complex number scales both parts. -/
theorem ofReal_mul_eq_re_im (r : R) (z : ComplexNumber R) : ofReal r * z = ⟨r * z.re, r * z.im⟩ :=
  ext (by show r * z.re - 0 * z.im = r * z.re; constructive_ring) (by show r * z.im + 0 * z.re = r * z.im; constructive_ring)

/-- A number times its mirror is its squared size, a real number: z·z̄ = |z|². -/
theorem mul_conjugate_eq_ofReal_squaredNorm (z : ComplexNumber R) : z * conjugate z = ofReal (squaredNorm z) := ComplexNumber.ext
  (by show z.re * z.re - z.im * -z.im = z.re * z.re + z.im * z.im; constructive_ring)
  (by show z.re * -z.im + z.im * z.re = 0; constructive_ring)

/-- Mirroring twice gives the number back. -/
theorem conjugate_conjugate (z : ComplexNumber R) : conjugate (conjugate z) = z := ComplexNumber.ext rfl (by show -(-z.im) = z.im; constructive_ring)

/-- The mirror keeps the length: |z̄|² = |z|². -/
theorem squaredNorm_conjugate (z : ComplexNumber R) : squaredNorm (conjugate z) = squaredNorm z := by
  show z.re * z.re + -z.im * -z.im = z.re * z.re + z.im * z.im; constructive_ring

/-- The squared length of a power is the power of the squared length: |zⁿ|² = (|z|²)ⁿ. -/
theorem squaredNorm_pow (z : ComplexNumber R) (n : Nat) : squaredNorm (z ^ n) = squaredNorm z ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; show (1 : R) * 1 + 0 * 0 = 1; constructive_ring
  | succ n known => rw [Semiring.pow_succ, Semiring.pow_succ, ← known]; exact squared_norm_of_product_equal_product_of_squared_norms _ _

/-- The mirror of a product is the product of the mirrors. -/
theorem conjugate_mul (z w : ComplexNumber R) : conjugate (z * w) = conjugate z * conjugate w := ComplexNumber.ext
  (by show z.re * w.re - z.im * w.im = z.re * w.re - -z.im * -w.im; constructive_ring)
  (by show -(z.re * w.im + z.im * w.re) = z.re * -w.im + -z.im * w.re; constructive_ring)

/-- The mirror of a sum is the sum of the mirrors. -/
theorem conjugate_add (z w : ComplexNumber R) : conjugate (z + w) = conjugate z + conjugate w := ComplexNumber.ext rfl
  (by show -(z.im + w.im) = -z.im + -w.im; constructive_ring)

/-- The quarter turn squares to −1 in the ring's own notation: i·i = −1. -/
theorem imaginaryUnit_mul_self_eq_neg_one : (imaginaryUnit : ComplexNumber R) * imaginaryUnit = -1 := ComplexNumber.ext
  (by show (0 : R) * 0 - 1 * 1 = -1; constructive_ring) (by show (0 : R) * 1 + 1 * 0 = -0; constructive_ring)

/-- Every complex number is its real part plus i times its imaginary part: z = re + i·im. -/
theorem eq_ofReal_add_imaginaryUnit_mul (z : ComplexNumber R) : z = ofReal z.re + imaginaryUnit * ofReal z.im := ComplexNumber.ext
  (by show z.re = z.re + (0 * z.im - 1 * 0); constructive_ring)
  (by show z.im = 0 + (0 * 0 + 1 * z.im); constructive_ring)
end Ring

end ComplexNumber

/-! ## The unit circle

The complex values of length one, with multiplying: turns, and nothing else. -/

/-- **The unit circle**: the complex values of squared length one, over any commutative ring.
    Plain words: turns without a stretch. Multiplying two is one turn after another.
    Formal: {z : ComplexNumber R // |z|² = 1} with the product of `ComplexNumber R`. Standard terms: the circle group, U(1), unit complex numbers. -/
def UnitCircle (R : Type) [Lean.Grind.CommRing R] : Type := { z : ComplexNumber R // ComplexNumber.squaredNorm z = 1 }

namespace UnitCircle

variable {R : Type} [Lean.Grind.CommRing R]

/-- Two points of the unit circle with the same complex number are equal. -/
theorem ext {a b : UnitCircle R} (same : a.1 = b.1) : a = b := Subtype.ext same

/-- One turn after another. -/
instance : Mul (UnitCircle R) := ⟨fun a b => ⟨a.1 * b.1, (ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms a.1 b.1).trans (by rw [a.2, b.2]; constructive_ring)⟩⟩

/-- No turn. -/
instance : One (UnitCircle R) := ⟨⟨1, by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring⟩⟩

/-- The turn undone: the mirror image across the real line. -/
instance : Inv (UnitCircle R) := ⟨fun a => ⟨ComplexNumber.conjugate a.1, (ComplexNumber.squaredNorm_conjugate a.1).trans a.2⟩⟩

theorem mul_assoc (a b c : UnitCircle R) : a * b * c = a * (b * c) := ext (by show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1); constructive_ring)
theorem mul_comm (a b : UnitCircle R) : a * b = b * a := ext (by show a.1 * b.1 = b.1 * a.1; constructive_ring)
theorem mul_one (a : UnitCircle R) : a * 1 = a := ext (by show a.1 * 1 = a.1; constructive_ring)
theorem one_mul (a : UnitCircle R) : 1 * a = a := (mul_comm 1 a).trans (mul_one a)
theorem mul_inv_cancel (a : UnitCircle R) : a * a⁻¹ = 1 := ext (by show a.1 * ComplexNumber.conjugate a.1 = 1; rw [ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm, a.2]; rfl)
theorem inv_mul_cancel (a : UnitCircle R) : a⁻¹ * a = 1 := (mul_comm _ a).trans (mul_inv_cancel a)
theorem inv_one : (1 : UnitCircle R)⁻¹ = 1 := (one_mul _).symm.trans (mul_inv_cancel 1)
theorem inv_inv (a : UnitCircle R) : a⁻¹⁻¹ = a := ext (ComplexNumber.conjugate_conjugate a.1)
theorem mul_inv (a b : UnitCircle R) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := ext (ComplexNumber.conjugate_mul a.1 b.1)

/-- A turn and the same turn undone drop out. -/
theorem mul_inv_cancel_right (a b : UnitCircle R) : a * b * b⁻¹ = a := by rw [mul_assoc, mul_inv_cancel, mul_one]

theorem mul_right_cancel {a b : UnitCircle R} (c : UnitCircle R) (same : a * c = b * c) : a = b := by rw [← mul_inv_cancel_right a c, same, mul_inv_cancel_right]

/-- The quarter turn, i. -/
def quarterTurn : UnitCircle R := ⟨ComplexNumber.imaginaryUnit, by show (0 : R) * 0 + 1 * 1 = 1; constructive_ring⟩

end UnitCircle

end CircleOp
