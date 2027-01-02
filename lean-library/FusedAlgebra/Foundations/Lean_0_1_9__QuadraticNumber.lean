/-
  FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber: two dials pick a number system, and the operation runs on it (tree 0.1.9)
  ================================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/0__trunk/0_1_9__aggregate/README.md.
  Status: working, as its page says.

  **The question** (Jan 2, 2027). Many pages compose by (a + b + k·ab)/(1 − d·ab), with a second dial d under the line: velocities, tangents,
  stacked plates, nerve inputs. Is that a second operation?

  **The answer: no.** Two dials are the operation on dial 1, in the number system the two dials pick, followed by one reading-off. The number
  system is the one where ε·ε = k·ε − d. Carry a number a as the pair 1 + a·ε, and multiply:

      (1 + a·ε)·(1 + b·ε) = (1 − d·ab) + (a ∘ₖ b)·ε                                    (`product_of_values_equal_composition_beside_remainder`)

  The ε part is the operation on dial k, unchanged; d says how much falls back into the plain part. With 1 taken off each side, the same line is the
  operation on dial 1 of a·ε and b·ε (`circle_operation_on_two_dials_equal_composition_beside_remainder`). The value is read once, at the end: ε part over plain part (`finalize`).

  **The picture.** A pair is an arrow from the origin, and the value is where its line meets the upright line at 1. Multiplying arrows never
  divides, so there is always a product. Reading divides once.

  **Three places where something stops**, kept apart because they are different:
  1. a **pole**, 1 − d·ab = 0: the product points straight up and has no value. The pair is there, and multiplying goes on. Values stop grouping at a
     pole, which is why facts are proved on pairs (`composition_on_two_dials_groups_off_poles` says which poles it stays off);
  2. **no undo**: the norm 1 + k·a + d·a² has no reciprocal. Then nothing brings the number back to 1 (`norm_times_norm_of_inverse_equal_one`);
  3. the undo is there but **points at no number**: the slope 1 + k·a is 0, the wall of dial k. On d = 0 the norm is that slope, and 2 and 3 are one place.
  Where neither 2 nor 3 happens, the undo of a is −a/(1 + k·a), the same as on dial k: the second dial plays no part (`inverse_of_value_equal_inverse_on_first_dial`).

  Known mathematics: the quadratic algebra R[ε]/(ε² − kε + d) (Mathlib `QuadraticAlgebra R (-d) k`), its norm and conjugate, homogeneous
  coordinates, the rational formal group law. The arrangement is ours: one definition for the library to read from.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

namespace CircleOp

open Lean.Grind

/-! ## 1. The numbers that two dials pick -/

/-- **A number in the number system with ε² = k·ε − d**: the value re + im·ε.
    Plain words: two numbers carried together. An element x of the operation is carried as (1, x); combining
    elements multiplies the pairs, and the value is read at the end as the second number over the first.
    The two dials are written in the type, so numbers from two different systems can't be mixed by mistake.
    Formal: an element of the quadratic algebra R[ε]/(ε² − k·ε + d) (trace k, determinant d). Read as a point (re : im) of the projective
    line, it is homogeneous coordinates.
    Standard terms: quadratic algebra (algebra; Mathlib `QuadraticAlgebra R (-d) k`, fields `re`, `im`); complex,
    split-complex and dual numbers at (k, d) = (0, 1), (0, −1), (0, 0) (number systems); homogeneous coordinates
    (projective geometry, graphics); aggregate state (SQL `STYPE`, a Spark aggregation buffer); accumulator
    (computer science). -/
@[ext]
structure QuadraticNumber {R : Type} (k d : R) where
  /-- **re**: the plain part.
      Plain words: the first number of the pair; for a running aggregate it is the denominator read at the end.
      Formal: the coefficient of 1 in re + im·ε.
      Standard terms: real part (complex numbers; Mathlib `QuadraticAlgebra.re`); weight coordinate w (homogeneous
      coordinates); the count in SQL AVG's state. -/
  re : R
  /-- **im**: the ε part.
      Plain words: the second number of the pair; for a running aggregate it is the numerator read at the end.
      Formal: the coefficient of ε in re + im·ε.
      Standard terms: imaginary part (complex numbers; Mathlib `QuadraticAlgebra.im`); the sum in SQL AVG's state. -/
  im : R

namespace QuadraticNumber

section Ring
variable {R : Type} [CommRing R] {k d : R}
attribute [local instance] Semiring.natCast Ring.intCast

/-- **A bare pair read on dials k and d**: (x, y) is x + y·ε. Pages that write such numbers as plain pairs multiply them here. -/
def ofPair (x : R × R) : QuadraticNumber k d := ⟨x.1, x.2⟩

/-- The two parts as a bare pair. -/
def toPair (x : QuadraticNumber k d) : R × R := (x.re, x.im)

/-- A plain number, with nothing on ε. -/
def ofScalar (r : R) : QuadraticNumber k d := ⟨r, 0⟩

/-- **An element of the operation as a pair**: x becomes (1, x), the number 1 + x·ε.
    Plain words: one row entering the aggregate.
    Formal: x ↦ 1 + x·ε, the point (1 : x) of the projective line.
    Standard terms: homogeneous coordinates of an affine point (projective geometry, graphics); the transition input
    (SQL `SFUNC`). -/
def ofValue (x : R) : QuadraticNumber k d := ⟨1, x⟩

instance : Add (QuadraticNumber k d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub (QuadraticNumber k d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Neg (QuadraticNumber k d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
/-- **Multiply two numbers on dials k and d.**
    Plain words: multiply out (a + bε)(c + eε) and replace ε·ε by k·ε − d.
    Formal: (a, b)·(c, e) = (a·c − d·b·e, a·e + b·c + k·b·e).
    Standard terms: multiplication in the quadratic algebra (algebra); complex multiplication at (k, d) = (0, 1);
    the combine function of the aggregate (SQL `COMBINEFUNC`). -/
instance : Mul (QuadraticNumber k d) := ⟨fun x y => ⟨x.re * y.re - d * x.im * y.im, x.re * y.im + x.im * y.re + k * x.im * y.im⟩⟩
instance (n : Nat) : OfNat (QuadraticNumber k d) n := ⟨ofScalar (OfNat.ofNat n)⟩
instance : NatCast (QuadraticNumber k d) := ⟨fun n => ofScalar n⟩
instance : IntCast (QuadraticNumber k d) := ⟨fun n => ofScalar n⟩
/-- x multiplied by itself n times. -/
protected def pow (x : QuadraticNumber k d) : Nat → QuadraticNumber k d
  | 0 => 1
  | n + 1 => QuadraticNumber.pow x n * x
instance : HPow (QuadraticNumber k d) Nat (QuadraticNumber k d) := ⟨QuadraticNumber.pow⟩
instance : SMul Nat (QuadraticNumber k d) := ⟨fun n x => ⟨(n : R) * x.re, (n : R) * x.im⟩⟩
instance : SMul Int (QuadraticNumber k d) := ⟨fun n x => ⟨(n : R) * x.re, (n : R) * x.im⟩⟩

theorem mul_re (x y : QuadraticNumber k d) : (x * y).re = x.re * y.re - d * x.im * y.im := rfl
theorem mul_im (x y : QuadraticNumber k d) : (x * y).im = x.re * y.im + x.im * y.re + k * x.im * y.im := rfl

/-- The product of two bare pairs, part by part. -/
theorem toPair_ofPair_mul_ofPair (x y : R × R) : (ofPair x * ofPair y : QuadraticNumber k d).toPair
    = (x.1 * y.1 - d * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + k * x.2 * y.2) := rfl

/-- Multiplying groups either way. -/
protected theorem mul_assoc (x y z : QuadraticNumber k d) : x * y * z = x * (y * z) :=
  QuadraticNumber.ext (by simp only [mul_re, mul_im]; constructive_ring) (by simp only [mul_re, mul_im]; constructive_ring)

/-- Multiplying ignores order. -/
protected theorem mul_comm (x y : QuadraticNumber k d) : x * y = y * x :=
  QuadraticNumber.ext (by simp only [mul_re]; constructive_ring) (by simp only [mul_im]; constructive_ring)

/-- The number 1 changes nothing. -/
protected theorem one_mul (x : QuadraticNumber k d) : 1 * x = x :=
  QuadraticNumber.ext (by show 1 * x.re - d * 0 * x.im = x.re; constructive_ring) (by show 1 * x.im + 0 * x.re + k * 0 * x.im = x.im; constructive_ring)

/-- **One ring for every pair of dials.** So everything proved for the operation on any commutative ring holds for these numbers, and the ring
    prover runs on them. Complex, split, dual numbers and those of a triangle grid are among them.
    Standard terms: a commutative ring; for the aggregate, grouping any way and ignoring order is what lets a list be split and merged. -/
instance instCommutativeRing : CommRing (QuadraticNumber k d) where
  add_zero x := QuadraticNumber.ext (by show x.re + 0 = x.re; constructive_ring) (by show x.im + 0 = x.im; constructive_ring)
  add_comm x y := QuadraticNumber.ext (by show x.re + y.re = y.re + x.re; constructive_ring) (by show x.im + y.im = y.im + x.im; constructive_ring)
  add_assoc x y z := QuadraticNumber.ext (by show x.re + y.re + z.re = x.re + (y.re + z.re); constructive_ring) (by show x.im + y.im + z.im = x.im + (y.im + z.im); constructive_ring)
  mul_assoc := QuadraticNumber.mul_assoc
  mul_one x := (QuadraticNumber.mul_comm x 1).trans (QuadraticNumber.one_mul x)
  one_mul := QuadraticNumber.one_mul
  left_distrib x y z := QuadraticNumber.ext
    (by show x.re * (y.re + z.re) - d * x.im * (y.im + z.im) = (x.re * y.re - d * x.im * y.im) + (x.re * z.re - d * x.im * z.im); constructive_ring)
    (by show x.re * (y.im + z.im) + x.im * (y.re + z.re) + k * x.im * (y.im + z.im) =
          (x.re * y.im + x.im * y.re + k * x.im * y.im) + (x.re * z.im + x.im * z.re + k * x.im * z.im); constructive_ring)
  right_distrib x y z := QuadraticNumber.ext
    (by show (x.re + y.re) * z.re - d * (x.im + y.im) * z.im = (x.re * z.re - d * x.im * z.im) + (y.re * z.re - d * y.im * z.im); constructive_ring)
    (by show (x.re + y.re) * z.im + (x.im + y.im) * z.re + k * (x.im + y.im) * z.im =
          (x.re * z.im + x.im * z.re + k * x.im * z.im) + (y.re * z.im + y.im * z.re + k * y.im * z.im); constructive_ring)
  zero_mul x := QuadraticNumber.ext (by show 0 * x.re - d * 0 * x.im = 0; constructive_ring) (by show 0 * x.im + 0 * x.re + k * 0 * x.im = 0; constructive_ring)
  mul_zero x := QuadraticNumber.ext (by show x.re * 0 - d * x.im * 0 = 0; constructive_ring) (by show x.re * 0 + x.im * 0 + k * x.im * 0 = 0; constructive_ring)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := QuadraticNumber.ext (Semiring.ofNat_succ n) (by show (0 : R) = 0 + 0; constructive_ring)
  neg_add_cancel x := QuadraticNumber.ext (by show -x.re + x.re = 0; constructive_ring) (by show -x.im + x.im = 0; constructive_ring)
  sub_eq_add_neg x y := QuadraticNumber.ext (by show x.re - y.re = x.re + -y.re; constructive_ring) (by show x.im - y.im = x.im + -y.im; constructive_ring)
  neg_zsmul i x := QuadraticNumber.ext (by show ((-i : Int) : R) * x.re = -((i : R) * x.re); rw [Ring.intCast_neg]; constructive_ring)
    (by show ((-i : Int) : R) * x.im = -((i : R) * x.im); rw [Ring.intCast_neg]; constructive_ring)
  nsmul_eq_natCast_mul n x := QuadraticNumber.ext (by show (n : R) * x.re = (n : R) * x.re - d * 0 * x.im; constructive_ring)
    (by show (n : R) * x.im = (n : R) * x.im + 0 * x.re + k * 0 * x.im; constructive_ring)
  zsmul_natCast_eq_nsmul n x := QuadraticNumber.ext (by show ((n : Int) : R) * x.re = (n : R) * x.re; rw [Ring.intCast_natCast])
    (by show ((n : Int) : R) * x.im = (n : R) * x.im; rw [Ring.intCast_natCast])
  intCast_ofNat n := QuadraticNumber.ext (Ring.intCast_ofNat n) rfl
  intCast_neg i := QuadraticNumber.ext (Ring.intCast_neg i) (by show (0 : R) = -0; constructive_ring)
  mul_comm := QuadraticNumber.mul_comm
  ofNat_eq_natCast n := QuadraticNumber.ext (Semiring.ofNat_eq_natCast n) rfl

/-! ## 2. Nothing new is composed -/

/-- **Two elements multiply to the operation on dial k, and what falls back.**
    (1 + a·ε)(1 + b·ε) = (1 − d·ab) + (a ∘ₖ b)·ε. -/
theorem product_of_values_equal_composition_beside_remainder (a b : R) : ofValue a * (ofValue b : QuadraticNumber k d) = ⟨1 - d * a * b, circK k a b⟩ :=
  QuadraticNumber.ext (by show 1 * 1 - d * a * b = 1 - d * a * b; constructive_ring)
    (by rw [circK_eq_add_add_mul]; show 1 * b + a * 1 + k * a * b = a + b + k * a * b; constructive_ring)

/-- **Two dials are the operation on dial 1**, run on the numbers a·ε: a·ε ◯ b·ε = (a ∘ₖ b)·ε − d·ab. The first dial sits in the ε part. The second
    is what falls back into the plain part. -/
theorem circle_operation_on_two_dials_equal_composition_beside_remainder (a b : R) : circ ⟨0, a⟩ (⟨0, b⟩ : QuadraticNumber k d) = ⟨-(d * a * b), circK k a b⟩ :=
  QuadraticNumber.ext (by show 0 + 0 + (0 * 0 - d * a * b) = -(d * a * b); constructive_ring)
    (by rw [circK_eq_add_add_mul]; show a + b + (0 * b + a * 0 + k * a * b) = a + b + k * a * b; constructive_ring)

/-! ## 3. Putting a number in the place of ε -/

/-- **Put the number r in the place of ε**: re + im·ε becomes re + im·r.
    Plain words: turn a number on two dials back into a plain number.
    Formal: the evaluation re + im·ε ↦ re + im·r.
    Standard terms: evaluation at r (algebra; Mathlib `QuadraticAlgebra.lift`).
    Shape: slide the point (re, im) along the direction (−r, 1) to the plain axis. -/
def evaluateAt (r : R) (x : QuadraticNumber k d) : R := x.re + x.im * r

/-- **Evaluating keeps products exactly when r does what ε does**: r·r = k·r − d. -/
theorem evaluation_keeps_products_exactly_when_number_squares_as_unit_does (r : R) :
    (∀ x y : QuadraticNumber k d, (x * y).evaluateAt r = x.evaluateAt r * y.evaluateAt r) ↔ r * r = k * r - d := by
  constructor
  · intro keeps
    calc r * r = (0 + 1 * r) * (0 + 1 * r) := by constructive_ring
      _ = (0 * 0 - d * 1 * 1) + (0 * 1 + 1 * 0 + k * 1 * 1) * r := (keeps ⟨0, 1⟩ ⟨0, 1⟩).symm
      _ = k * r - d := by constructive_ring
  · intro squares x y
    simp only [evaluateAt, mul_re, mul_im]
    calc x.re * y.re - d * x.im * y.im + (x.re * y.im + x.im * y.re + k * x.im * y.im) * r
        = x.re * y.re + (x.re * y.im + x.im * y.re) * r + x.im * y.im * (k * r - d) := by constructive_ring
      _ = (x.re + x.im * r) * (y.re + y.im * r) := by rw [← squares]; constructive_ring

/-- **Each value with no undo splits a composition into a product.** On dials k = −(u + v) and d = u·v the norm of a value is
    (1 − u·a)(1 − v·a), so 1/u and 1/v are the values with no undo. Each factor alone keeps products: over the one bottom 1 − d·ab,
    1 − u·(a ∘ₖ b) is (1 − u·a)(1 − u·b).
    Plain words: how far a value is from one that can't be undone multiplies when values compose.
    Formal: evaluating the values' pairs at −u, one of the two numbers that square as ε does.
    Standard terms: the survival rule 1 − p (probability, u = 1 and v = 0); 1 − v/c (relativity, u = 1 and v = −1). -/
theorem distance_of_composition_from_value_without_undo_equal_product_of_distances (u v a b : R) :
    (1 - u * v * a * b) - u * circK (-(u + v)) a b = (1 - u * a) * (1 - u * b) := by
  have split := (evaluation_keeps_products_exactly_when_number_squares_as_unit_does (k := -(u + v)) (d := u * v) (-u)).2
    (by constructive_ring) (ofValue a) (ofValue b)
  rw [product_of_values_equal_composition_beside_remainder] at split
  calc _ = (1 - u * v * a * b) + circK (-(u + v)) a b * -u := by constructive_ring
    _ = (1 + a * -u) * (1 + b * -u) := split
    _ = _ := by constructive_ring

/-! ## 4. One norm, one conjugate, one undo -/

/-- **The norm on dials k and d.**
    Plain words: the one number a pair keeps when it is multiplied: norms multiply.
    Formal: N(re + im·ε) = re² + k·re·im + d·im², the product of re + im·ε and its conjugate (`mul_conjugate`).
    Standard terms: norm form (algebra; Mathlib `QuadraticAlgebra.norm`); the squared modulus at (k, d) = (0, 1);
    the Minkowski interval at (0, −1); the determinant of the 2 × 2 matrix of multiplication by the pair. -/
def norm (x : QuadraticNumber k d) : R := x.re * x.re + k * x.re * x.im + d * x.im * x.im

/-- **Norms multiply** (the Brahmagupta–Fibonacci identity in general form). -/
theorem norm_of_product_equal_product_of_norms (x y : QuadraticNumber k d) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_re, mul_im]; constructive_ring

/-- **The norm of an element's pair is the operation's generator**: N(1 + x·ε) = 1 + k·x + d·x². -/
theorem norm_of_value_equal_generator (x : R) : (ofValue x : QuadraticNumber k d).norm = 1 + k * x + d * x * x := by
  show 1 * 1 + k * 1 * x + d * x * x = _; constructive_ring

/-- **The conjugate**: the other root of ε² = k·ε − d, k − ε, put in the place of ε.
    Plain words: the mirror image that turns a number's turn back; number times mirror image has no ε part left.
    Formal: re + im·ε ↦ (re + k·im) − im·ε.
    Standard terms: conjugate (complex numbers at (0, 1); Mathlib's `star` on `QuadraticAlgebra`); reversed motion (physics). -/
def conjugate (x : QuadraticNumber k d) : QuadraticNumber k d := ⟨x.re + k * x.im, -x.im⟩

/-- A number times its conjugate is its norm, a plain number. -/
theorem mul_conjugate (x : QuadraticNumber k d) : x * x.conjugate = ofScalar x.norm :=
  QuadraticNumber.ext
    (by show x.re * (x.re + k * x.im) - d * x.im * -x.im = x.re * x.re + k * x.re * x.im + d * x.im * x.im; constructive_ring)
    (by show x.re * -x.im + x.im * (x.re + k * x.im) + k * x.im * -x.im = 0; constructive_ring)

/-- **The undo on two dials**, where the norm has a reciprocal: the conjugate over the norm, from both sides.
    Plain words: turn it back, and take out the size.
    Formal: with c·N(x) = 1, the inverse of x is c times its conjugate. For 1 + a·ε that is c·((1 + k·a) − a·ε): the second dial is only in c. -/
def invertible (x : QuadraticNumber k d) (c : R) (norm_turned_over : x.norm * c = 1) :
    InvertibleUnder (fun a b : QuadraticNumber k d => a * b) 1 x :=
  have whole : x * (x.conjugate * ofScalar c) = 1 := by
    rw [← Semiring.mul_assoc, mul_conjugate]
    exact QuadraticNumber.ext (by show x.norm * c - d * 0 * 0 = 1; rw [norm_turned_over]; constructive_ring)
      (by show x.norm * 0 + 0 * c + k * 0 * 0 = 0; constructive_ring)
  ⟨x.conjugate * ofScalar c, whole, (CommSemiring.mul_comm _ _).trans whole⟩

/-- **Only there**: a number that has an undo has a norm with a reciprocal, the norm of its undo. At norm 0 nothing brings it back.
    Shape: on (0, −1) those are the numbers along the two edges of the light cone. -/
theorem norm_times_norm_of_inverse_equal_one {x : QuadraticNumber k d} (undone : InvertibleUnder (fun a b : QuadraticNumber k d => a * b) 1 x) :
    x.norm * undone.inverse.norm = 1 := by
  rw [← norm_of_product_equal_product_of_norms, show x * undone.inverse = 1 from undone.comp_inverse]
  show 1 * 1 + k * 1 * 0 + d * 0 * 0 = (1 : R); constructive_ring

end Ring

/-! ## 5. Read as one value -/

section Field
variable {K : Type} [Field K] {k d : K}

/-- **Read a pair as one value**: the ε part over the plain part.
    Plain words: the one division, done at the end.
    Formal: (re : im) ↦ im / re, the affine reading of a point of the projective line.
    Standard terms: dehomogenisation, the perspective divide (projective geometry, graphics); the final function
    (SQL `FINALFUNC`, as AVG divides sum by count). -/
def finalize (x : QuadraticNumber k d) : K := x.im / x.re

end Field
end QuadraticNumber

open QuadraticNumber

section Values
variable {K : Type} [Field K]

/-- **Composing two values on dials k and d**: (a + b + k·ab)/(1 − d·ab).
    Plain words: compose on dial k, and divide by what is left of 1 after d·ab is taken off.
    Formal: (a ∘ₖ b)/(1 − d·ab). It is what you read off the product of the two pairs (`composeOnTwoDials_eq_finalize`), so it is no second operation.
    At a pole, 1 − d·ab = 0, there is no value; Lean's convention that t/0 = 0 answers 0 there, and grouping fails with it. Compose more than two
    on pairs, and read once.
    Recipes: velocities in units of the speed of light are (0, −1), tangents (0, 1), map distances in genetics (0, −4), stacked plates and nerve
    inputs (−2, 1), and d = 0 is the operation on dial k (`composeOnTwoDials_zero_eq_circK`).
    Standard terms: rational formal group law (algebra); velocity addition (physics); tangent addition (trigonometry); the perspective divide after a
    matrix product (graphics). -/
def composeOnTwoDials (k d a b : K) : K := circK k a b / (1 - d * a * b)

theorem composeOnTwoDials_eq_div (k d a b : K) : composeOnTwoDials k d a b = (a + b + k * a * b) / (1 - d * a * b) := by
  rw [composeOnTwoDials, circK_eq_add_add_mul]

/-- Composing two values is reading the product of their pairs. -/
theorem composeOnTwoDials_eq_finalize (k d a b : K) :
    composeOnTwoDials k d a b = (ofValue a * (ofValue b : QuadraticNumber k d)).finalize := by
  rw [product_of_values_equal_composition_beside_remainder]; rfl

/-- **With no second dial it is the operation on dial k**, and nothing is divided. -/
theorem composeOnTwoDials_zero_eq_circK (k a b : K) : composeOnTwoDials k 0 a b = circK k a b := by
  unfold composeOnTwoDials; rw [show (1 : K) - 0 * a * b = 1 by constructive_ring, OrderedFieldFacts.div_def, OrderedFieldFacts.inv_one]; constructive_ring

theorem QuadraticNumber.finalize_ofValue (k d a : K) : (ofValue a : QuadraticNumber k d).finalize = a := by
  show a / 1 = a; rw [OrderedFieldFacts.div_def, OrderedFieldFacts.inv_one]; constructive_ring

/-- **Multiply pairs, and their slopes compose on the two dials**: read each pair as im/re, and the product reads
    (u + v + k·u·v)/(1 − d·u·v).
    Plain words: do the division before or after multiplying the pairs; composing on two dials is what makes both come out the same.
    Formal: for x.re, y.re ≠ 0. When the product's plain part is 0, both sides are 0 by the convention t/0 = 0.
    Shape: two arrows from the origin, turned one onto the other; composing on two dials is what their slopes do. -/
theorem QuadraticNumber.finalize_mul [DecidableEq K] {k d : K} {x y : QuadraticNumber k d} (left_re_nonzero : x.re ≠ 0) (right_re_nonzero : y.re ≠ 0) :
    (x * y).finalize = composeOnTwoDials k d x.finalize y.finalize := by
  rw [composeOnTwoDials, circK_eq_add_add_mul]
  have hxi := OrderedFieldFacts.mul_inv_cancel _ left_re_nonzero
  have hyi := OrderedFieldFacts.mul_inv_cancel _ right_re_nonzero
  have hw : x.re⁻¹ * y.re⁻¹ ≠ 0 := OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.inv_ne_zero left_re_nonzero) (OrderedFieldFacts.inv_ne_zero right_re_nonzero)
  have en : finalize x + finalize y + k * finalize x * finalize y =
      (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re⁻¹ * y.re⁻¹) := by
    simp only [finalize, OrderedFieldFacts.div_def]
    calc x.im * x.re⁻¹ + y.im * y.re⁻¹ + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹)
        = x.im * x.re⁻¹ * 1 + 1 * (y.im * y.re⁻¹) + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by constructive_ring
      _ = x.im * x.re⁻¹ * (y.re * y.re⁻¹) + (x.re * x.re⁻¹) * (y.im * y.re⁻¹)
            + k * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by rw [hxi, hyi]
      _ = _ := by constructive_ring
  have ed : 1 - d * finalize x * finalize y = (x.re * y.re - d * x.im * y.im) * (x.re⁻¹ * y.re⁻¹) := by
    simp only [finalize, OrderedFieldFacts.div_def]
    calc 1 - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹)
        = 1 * 1 - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by constructive_ring
      _ = (x.re * x.re⁻¹) * (y.re * y.re⁻¹) - d * (x.im * x.re⁻¹) * (y.im * y.re⁻¹) := by rw [hxi, hyi]
      _ = _ := by constructive_ring
  rw [en, ed]
  show (x.re * y.im + x.im * y.re + k * x.im * y.im) / (x.re * y.re - d * x.im * y.im) = _
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.inv_mul_rev]
  generalize x.re⁻¹ * y.re⁻¹ = w at hw
  calc _ = (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re * y.re - d * x.im * y.im)⁻¹ * 1 := by constructive_ring
    _ = (x.re * y.im + x.im * y.re + k * x.im * y.im) * (x.re * y.re - d * x.im * y.im)⁻¹ * (w * w⁻¹) := by
        rw [OrderedFieldFacts.mul_inv_cancel _ hw]
    _ = _ := by constructive_ring

/-- **Values group where no bracket on the way is at a pole.**
    Plain words: the pairs always group; values do as long as both inner products point at a number. -/
theorem composition_on_two_dials_groups_off_poles [DecidableEq K] (k d a b c : K) (first_bracket_off_pole : 1 - d * a * b ≠ 0) (last_bracket_off_pole : 1 - d * b * c ≠ 0) :
    composeOnTwoDials k d (composeOnTwoDials k d a b) c = composeOnTwoDials k d a (composeOnTwoDials k d b c) := by
  have one : (1 : K) ≠ 0 := fun e => Field.zero_ne_one e.symm
  have left := finalize_mul (x := ofValue a * (ofValue b : QuadraticNumber k d)) (y := ofValue c) (by rw [product_of_values_equal_composition_beside_remainder]; exact first_bracket_off_pole) one
  have right := finalize_mul (x := (ofValue a : QuadraticNumber k d)) (y := ofValue b * ofValue c) one (by rw [product_of_values_equal_composition_beside_remainder]; exact last_bracket_off_pole)
  rw [← composeOnTwoDials_eq_finalize, finalize_ofValue] at left right
  rw [← left, ← right, Semiring.mul_assoc]

/-- **The undo of a value is free of the second dial**: where 1 + a·ε has an undo, that undo points at −a/(1 + k·a), the same as on dial k.
    Two things are asked and each rules out something else. The norm 1 + k·a + d·a² has a reciprocal, or there is no undo at all. The slope
    1 + k·a isn't 0, or the undo is there and points at no number. -/
theorem QuadraticNumber.inverse_of_value_equal_inverse_on_first_dial (k d a c : K) (norm_turned_over : (ofValue a : QuadraticNumber k d).norm * c = 1) (slope_nonzero : 1 + k * a ≠ 0) :
    (invertible (ofValue a : QuadraticNumber k d) c norm_turned_over).inverse.finalize = inverseOnDial k a := by
  have c_nonzero : c ≠ 0 := fun h => Field.zero_ne_one (by rw [← norm_turned_over, h]; constructive_ring)
  have bottom_nonzero : (1 + k * a) * c ≠ 0 := fun h => slope_nonzero (by
    calc 1 + k * a = (1 + k * a) * c * c⁻¹ := by rw [Semiring.mul_assoc, Field.mul_inv_cancel c_nonzero]; constructive_ring
      _ = 0 := by rw [h]; constructive_ring)
  show ((1 + k * a) * 0 + -a * c + k * -a * 0) / ((1 + k * a) * c - d * -a * 0) = -a / (1 + k * a)
  rw [show (1 + k * a) * 0 + -a * c + k * -a * 0 = -a * c by constructive_ring, show (1 + k * a) * c - d * -a * 0 = (1 + k * a) * c by constructive_ring]
  constructive_field

end Values

end CircleOp
