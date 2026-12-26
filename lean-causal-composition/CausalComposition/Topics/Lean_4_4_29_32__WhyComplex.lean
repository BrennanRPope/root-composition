/-
  4.4.29.32 Why complex: the rungs ruled out, in Lean, over the constructive reals
  ===============================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md and
  checks.py (W1 to W4). Core Lean only (no Mathlib), no `sorry`, and nothing here reaches `Classical.choice`.

  The numbers are the constructive reals of page 9.2.5.4.54 (brackets of the choice-free fractions of page 9.2.5.7,
  glued), and every algebraic fact is proved once for any commutative ring in which 2 has a half, so it holds for
  them, for the fractions and for every rung's parts alike. No real-number type is used.

  The claim (C82, core result 2.9): with turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b) and core results 2.13 to 2.15 (axiom 7 until Dec 18, 2026),
  axioms 1 to 3 pick complex values. The rungs to beat are real, quaternion and octonion. This file proves:

    W1 octonions break the operation's grouping (axiom 1): `NumberJobs.oct_not_grouped` (0.4.4.1).

    W3 the shared quarter turn. The clock axioms give each system a quarter turn J with J·J = −1, and sync asks two
       cells to share it, so it sits in their joint values and is untouched by every turn made at either cell.
         reals: no constructive real squares to −1 (`real_no_turn`, from page 9.2.5.4.54);
         quaternions: a quaternion that commutes with i and j is a plain number (`quat_central`), and so is a joint
           value of two quaternion cells that commutes with i and j at each cell (`pair_central`), so no quarter
           turn can be shared (`quat_pair_no_shared`);
         complex: i at either cell commutes with every joint value of two complex cells and squares to −1
           (`complex_pair_shared`).

    W2 what local reads see.
         reals hide a record: for two real cells the joint value Y⊗Y (Y the real quarter turn) is symmetric and
           nonzero, yet every product of symmetric local reads weighs it zero (`rebit_hidden`);
         over the complex numbers that direction is a product of local reads (`hidden_is_local_over_complex`);
         complex cells hide nothing: a joint value of two complex cells that every product of local reads (the 16
           products of the Pauli reads 1, σx, σy, σz at each cell) weighs zero is zero
           (`local_reads_see_every_joint_value`). So the 16 numbers those reads return fix the joint value, which
           for a Hermitian joint value is exactly its 16 real parameters: local tomography, 16 of 16.

    W4 the survivor gives one time and three space directions: `OneDial` (C47, 0.4.4 G3).

  `rungs_picked` gathers W1 and W3 over the constructive reals.

  Assumptions: the quarter turn J with J·J = −1 is the clock axioms' reading (3.1.8, C70), taken as given here;
  "untouched by every local turn" is sync (axiom 3b) read as exact agreement of neighbouring quarter turns, which
  docs/AXIOMS.md section 5 lists as open; the joint is core results 2.13 to 2.15's product. Only i and j are used as
  local turns (k = i·j follows), which makes the theorems stronger.

  Known vs new: the rung results are known (Frobenius 1878; Stueckelberg 1960; Wootters 1990; Hardy 2001;
  Baez 2012); local tomography for complex quantum theory is known (Hardy 2001; Masanes and Müller 2011); the
  reading that the clock axioms plus sync supply the shared quarter turn is ours.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals

namespace WhyComplex

open Lean.Grind CircleOp Moves.Limits.ComplexFromConstructiveReals
open TwoByTwoMatrix (one zero smul transpose)

/-- **Reals: no quarter turn.** No constructive real squares to −1, so a cell of plain numbers has no J. -/
theorem real_no_turn (c : ConstructiveReal) : c * c ≠ -1 := mul_self_ne_neg_one c

/-! ## Quaternions over any commutative ring -/

section Quaternions
variable {R : Type} [CommRing R]

/-- A quaternion w + x·i + y·j + z·k with parts in R. -/
structure Q (R : Type) where
  w : R
  x : R
  y : R
  z : R

namespace Q

omit [CommRing R] in
@[ext] theorem ext {a b : Q R} (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by cases a; cases b; cases hw; cases hx; cases hy; cases hz; rfl

instance : Add (Q R) := ⟨fun a b => ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub (Q R) := ⟨fun a b => ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
/-- Hamilton's product. -/
instance : Mul (Q R) := ⟨fun a b =>
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩⟩

/-- A plain number as a quaternion. -/
def num (r : R) : Q R := ⟨r, 0, 0, 0⟩
/-- The quaternion 1. -/
def one : Q R := num 1
/-- The quaternion 0. -/
def zero : Q R := num 0
/-- The unit i. -/
def qi : Q R := ⟨0, 1, 0, 0⟩
/-- The unit j. -/
def qj : Q R := ⟨0, 0, 1, 0⟩

theorem add_w (a b : Q R) : (a + b).w = a.w + b.w := rfl
theorem add_x (a b : Q R) : (a + b).x = a.x + b.x := rfl
theorem add_y (a b : Q R) : (a + b).y = a.y + b.y := rfl
theorem add_z (a b : Q R) : (a + b).z = a.z + b.z := rfl
theorem sub_w (a b : Q R) : (a - b).w = a.w - b.w := rfl
theorem sub_x (a b : Q R) : (a - b).x = a.x - b.x := rfl
theorem sub_y (a b : Q R) : (a - b).y = a.y - b.y := rfl
theorem sub_z (a b : Q R) : (a - b).z = a.z - b.z := rfl
theorem mul_w (a b : Q R) : (a * b).w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z := rfl
theorem mul_x (a b : Q R) : (a * b).x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y := rfl
theorem mul_y (a b : Q R) : (a * b).y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x := rfl
theorem mul_z (a b : Q R) : (a * b).z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w := rfl

end Q

open Q

/-- **A quaternion that commutes with i and j is a plain number.** The centre of the quaternions is the line of
plain numbers. Needs only that 2 has a half. -/
theorem quat_central {h : R} (h2 : 2 * h = 1) (q : Q R) (hi : q * qi = qi * q) (hj : q * qj = qj * q) :
    q = num q.w := by
  have fx : q.x = 0 := eq_zero_of_sub_eq_two_mul h2 (congrArg Q.z hj)
    (by simp only [Q.mul_z, Q.qj]; constructive_ring)
  have fy : q.y = 0 := eq_zero_of_sub_eq_two_mul h2 (congrArg Q.z hi).symm
    (by simp only [Q.mul_z, Q.qi]; constructive_ring)
  have fz : q.z = 0 := eq_zero_of_sub_eq_two_mul h2 (congrArg Q.y hi)
    (by simp only [Q.mul_y, Q.qi]; constructive_ring)
  exact Q.ext rfl fx fy fz

/-! ## Two quaternion cells

A joint value of two quaternion cells is written with the first cell's units 1, i, j, k and a quaternion
coefficient for the second cell: X = 1⊗X.w + i⊗X.x + j⊗X.y + k⊗X.z. Units of the two cells commute with each
other, so the product follows Hamilton's table on the first cell's units and multiplies the coefficients in
order. This is the real tensor product of core results 2.13 to 2.15. -/

/-- A joint value of two quaternion cells. -/
structure QQ (R : Type) where
  w : Q R
  x : Q R
  y : Q R
  z : Q R

namespace QQ

omit [CommRing R] in
@[ext] theorem ext {a b : QQ R} (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by cases a; cases b; cases hw; cases hx; cases hy; cases hz; rfl

/-- The product of two joint values. -/
instance : Mul (QQ R) := ⟨fun a b =>
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩⟩

theorem mul_w (a b : QQ R) : (a * b).w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z := rfl
theorem mul_x (a b : QQ R) : (a * b).x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y := rfl
theorem mul_y (a b : QQ R) : (a * b).y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x := rfl
theorem mul_z (a b : QQ R) : (a * b).z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w := rfl

/-- i at the first cell (i⊗1). -/
def iA : QQ R := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩
/-- j at the first cell (j⊗1). -/
def jA : QQ R := ⟨Q.zero, Q.zero, Q.one, Q.zero⟩
/-- i at the second cell (1⊗i). -/
def iB : QQ R := ⟨Q.qi, Q.zero, Q.zero, Q.zero⟩
/-- j at the second cell (1⊗j). -/
def jB : QQ R := ⟨Q.qj, Q.zero, Q.zero, Q.zero⟩
/-- A plain number r as a joint value (r·1⊗1). -/
def num (r : R) : QQ R := ⟨Q.num r, Q.zero, Q.zero, Q.zero⟩

end QQ

open QQ

/-- **A joint value of two quaternion cells that commutes with i and j at each cell is a plain number.** The
centre of the quaternion pair is the line of plain numbers. Each of the fifteen other parts is forced to 0 by one
of the four commuting conditions, read at one place, where its two sides differ by twice that part. -/
theorem pair_central {h : R} (half : 2 * h = 1) (X : QQ R) (h1 : X * iA = iA * X) (h2 : X * jA = jA * X)
    (h3 : X * iB = iB * X) (h4 : X * jB = jB * X) : X = QQ.num X.w.w := by
  have fwx : X.w.x = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.w.z) h4) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fwy : X.w.y = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.w.z) h3).symm (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fwz : X.w.z = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.w.y) h3) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fxw : X.x.w = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.w) h2) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fxx : X.x.x = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.x) h2) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fxy : X.x.y = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.y) h2) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fxz : X.x.z = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.z) h2) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fyw : X.y.w = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.w) h1).symm (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fyx : X.y.x = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.x) h1).symm (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fyy : X.y.y = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.y) h1).symm (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fyz : X.y.z = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.z.z) h1).symm (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fzw : X.z.w = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.y.w) h1) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fzx : X.z.x = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.y.x) h1) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fzy : X.z.y = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.y.y) h1) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)
  have fzz : X.z.z = 0 := eq_zero_of_sub_eq_two_mul half (congrArg (fun Y : QQ R => Y.y.z) h1) (by simp only [QQ.mul_w, QQ.mul_x, QQ.mul_y, QQ.mul_z, Q.mul_w, Q.mul_x, Q.mul_y, Q.mul_z, Q.sub_w, Q.sub_x, Q.sub_y, Q.sub_z, Q.add_w, Q.add_x, Q.add_y, Q.add_z, QQ.iA, QQ.jA, QQ.iB, QQ.jB, Q.zero, Q.one, Q.num, Q.qi, Q.qj]; constructive_ring)

  exact QQ.ext (Q.ext rfl fwx fwy fwz) (Q.ext fxw fxx fxy fxz) (Q.ext fyw fyx fyy fyz) (Q.ext fzw fzx fzy fzz)

/-- **Quaternion cells can't share a quarter turn.** Where no plain number squares to −1, no joint value of two
quaternion cells that is untouched by the turns i and j at either cell squares to −1. -/
theorem quat_pair_no_shared {h : R} (h2 : 2 * h = 1) (hR : ∀ c : R, c * c ≠ -1) (J : QQ R)
    (h1 : J * iA = iA * J) (h2' : J * jA = jA * J) (h3 : J * iB = iB * J) (h4 : J * jB = jB * J) :
    J * J ≠ QQ.num (-1) := by
  intro hJ
  have hc := pair_central h2 J h1 h2' h3 h4
  rw [hc] at hJ
  have e := congrArg (fun X : QQ R => X.w.w) hJ
  simp only [QQ.mul_w, Q.mul_w, Q.sub_w, QQ.num, Q.num, Q.zero] at e
  exact hR J.w.w (by rw [← e]; constructive_ring)

end Quaternions

/-! ## Two complex cells

A joint value of two complex cells is a complex number whose parts are complex numbers, X = 1⊗X.re + i⊗X.im,
with the second cell's values as coefficients: `ComplexNumber (ComplexNumber R)`, a commutative ring (page 7.2.2), the real tensor
product of core results 2.13 to 2.15. -/

section ComplexPair
variable {R : Type} [CommRing R]

/-- i at the first cell, i⊗1. -/
def iA : ComplexNumber (ComplexNumber R) := ComplexNumber.imaginaryUnit
/-- i at the second cell, 1⊗i. -/
def iB : ComplexNumber (ComplexNumber R) := ComplexNumber.ofReal ComplexNumber.imaginaryUnit

/-- **Complex cells can share a quarter turn.** The turn i at the first cell commutes with every joint value of two
complex cells and squares to −1; so does i at the second cell. Sync (axiom 3b) then makes the two one. -/
theorem complex_pair_shared :
    (∀ X : ComplexNumber (ComplexNumber R), X * iA = iA * X) ∧ (iA : ComplexNumber (ComplexNumber R)) * iA = -1 ∧
    (∀ X : ComplexNumber (ComplexNumber R), X * iB = iB * X) ∧ (iB : ComplexNumber (ComplexNumber R)) * iB = -1 := by
  refine ⟨fun X => by constructive_ring, ComplexNumber.imaginaryUnit_mul_self_eq_neg_one, fun X => by constructive_ring, ?_⟩
  apply ComplexNumber.ext
  · show ComplexNumber.imaginaryUnit * ComplexNumber.imaginaryUnit - 0 * 0 = -1
    rw [ComplexNumber.imaginaryUnit_mul_self_eq_neg_one]; constructive_ring
  · show ComplexNumber.imaginaryUnit * 0 + 0 * ComplexNumber.imaginaryUnit = -0
    constructive_ring

end ComplexPair

/-! ## W2: what products of local reads see

A joint value of two cells is a 2×2 table of 2×2 blocks (`TwoByTwoMatrix (TwoByTwoMatrix S)`): block (i, j) belongs to
the first cell's row i and column j, and the entry (k, l) inside it to the second cell's. A read at each cell
gives the joint read `kron A B`, whose block (i, j) is A's entry (i, j) times B. A joint value P weighs a joint read E by the trace of
their product, Σ P(i, j, k, l)·E(j, i, l, k) (`trProd`). -/

section LocalReads
variable {S : Type} [CommRing S]

/-- The joint read of a read at each cell (the Kronecker product A ⊗ B). -/
def kron (A B : TwoByTwoMatrix S) : TwoByTwoMatrix (TwoByTwoMatrix S) :=
  ⟨smul A.topLeft B, smul A.topRight B,
   smul A.bottomLeft B, smul A.bottomRight B⟩

/-- The trace of a product of two 2×2 tables: tr(M·N). -/
def tdot (M N : TwoByTwoMatrix S) : S :=
  M.topLeft * N.topLeft + M.topRight * N.bottomLeft + M.bottomLeft * N.topRight + M.bottomRight * N.bottomRight

/-- **The weight a joint value gives a joint read**: the trace of their product, tr(P·E). -/
def trProd (P E : TwoByTwoMatrix (TwoByTwoMatrix S)) : S :=
  tdot P.topLeft E.topLeft + tdot P.topRight E.bottomLeft + tdot P.bottomLeft E.topRight + tdot P.bottomRight E.bottomRight

/-- The joint value that is 0 everywhere. -/
def jointZero : TwoByTwoMatrix (TwoByTwoMatrix S) :=
  ⟨zero, zero, zero, zero⟩

/-- A scale on the first cell's read comes out of the weight. -/
theorem trProd_kron_smul_left (P : TwoByTwoMatrix (TwoByTwoMatrix S)) (c : S) (A B : TwoByTwoMatrix S) :
    trProd P (kron (smul c A) B) = c * trProd P (kron A B) := by
  simp only [trProd, tdot, kron, smul]; constructive_ring

/-- A scale on the second cell's read comes out of the weight. -/
theorem trProd_kron_smul_right (P : TwoByTwoMatrix (TwoByTwoMatrix S)) (c : S) (A B : TwoByTwoMatrix S) :
    trProd P (kron A (smul c B)) = c * trProd P (kron A B) := by
  simp only [trProd, tdot, kron, smul]; constructive_ring

/-- The real reads at a cell: 1, σx, the real quarter turn Y = [[0, 1], [−1, 0]] and σz. -/
def readOne : TwoByTwoMatrix S := one
/-- σx = [[0, 1], [1, 0]]. -/
def readX : TwoByTwoMatrix S := ⟨0, 1, 1, 0⟩
/-- The real quarter turn Y = [[0, 1], [−1, 0]], Y·Y = −1. -/
def readY : TwoByTwoMatrix S := ⟨0, 1, -1, 0⟩
/-- σz = [[1, 0], [0, −1]]. -/
def readZ : TwoByTwoMatrix S := ⟨1, 0, 0, -1⟩

/-- **Two real cells hide a record (W2).** The joint value Y⊗Y is symmetric (its entry at (i, j, k, l) equals the one
at (j, i, l, k)) and nonzero wherever 1 ≠ 0, yet every product of symmetric local reads gives it weight zero:
adding it to a joint state changes no local read at all. -/
theorem rebit_hidden :
    (kron (readY : TwoByTwoMatrix S) readY).topLeft = (kron (readY : TwoByTwoMatrix S) readY).topLeft ∧
    (kron (readY : TwoByTwoMatrix S) readY).topRight = transpose (kron (readY : TwoByTwoMatrix S) readY).bottomLeft ∧
    (kron (readY : TwoByTwoMatrix S) readY).topRight.topRight = 1 ∧
    ∀ A B : TwoByTwoMatrix S, A.topRight = A.bottomLeft → B.topRight = B.bottomLeft →
      trProd (kron readY readY) (kron A B) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · apply TwoByTwoMatrix.ext <;> simp only [kron, smul, transpose, readY] <;> constructive_ring
  · show (1 : S) * 1 = 1; constructive_ring
  · intro A B hA hB
    simp only [trProd, tdot, kron, smul, readY]
    rw [hA, hB]; constructive_ring

end LocalReads

section ComplexReads
variable {R : Type} [CommRing R]

/-- **Over the complex numbers nothing hides there.** The same direction is a product of local reads:
with σ_y = −i·Y, Y⊗Y = (i·σ_y)⊗(i·σ_y) = −σ_y⊗σ_y, since i·i = −1. Stated on the scalars: for any entries a, b of
σ_y at A and B, (i·a)(i·b) = −(a·b). -/
theorem hidden_is_local_over_complex (a b : ComplexNumber R) : (ComplexNumber.imaginaryUnit * a) * (ComplexNumber.imaginaryUnit * b) = -(a * b) := by
  calc (ComplexNumber.imaginaryUnit * a) * (ComplexNumber.imaginaryUnit * b) = (ComplexNumber.imaginaryUnit * ComplexNumber.imaginaryUnit) * (a * b) := by constructive_ring
    _ = -(a * b) := by rw [ComplexNumber.imaginaryUnit_mul_self_eq_neg_one]; constructive_ring

/-- σy = [[0, −i], [i, 0]], the Hermitian read the real quarter turn becomes over the complex numbers. -/
def readSigmaY : TwoByTwoMatrix (ComplexNumber R) := ⟨0, -ComplexNumber.imaginaryUnit, ComplexNumber.imaginaryUnit, 0⟩

/-- **The Pauli reads** 1, σx, σy, σz at a cell: the Hermitian 2×2 reads. -/
def pauli : Fin 4 → TwoByTwoMatrix (ComplexNumber R)
  | ⟨0, _⟩ => readOne
  | ⟨1, _⟩ => readX
  | ⟨2, _⟩ => readSigmaY
  | _ => readZ

/-- The real quarter turn is i times σy: Y = i·σy. -/
theorem readY_eq : (readY : TwoByTwoMatrix (ComplexNumber R)) = smul ComplexNumber.imaginaryUnit readSigmaY := by
  apply TwoByTwoMatrix.ext
  · show (0 : ComplexNumber R) = ComplexNumber.imaginaryUnit * 0; constructive_ring
  · show (1 : ComplexNumber R) = ComplexNumber.imaginaryUnit * -ComplexNumber.imaginaryUnit
    calc (1 : ComplexNumber R) = -(ComplexNumber.imaginaryUnit * ComplexNumber.imaginaryUnit) := by rw [ComplexNumber.imaginaryUnit_mul_self_eq_neg_one]; constructive_ring
      _ = ComplexNumber.imaginaryUnit * -ComplexNumber.imaginaryUnit := by constructive_ring
  · show (-1 : ComplexNumber R) = ComplexNumber.imaginaryUnit * ComplexNumber.imaginaryUnit; rw [ComplexNumber.imaginaryUnit_mul_self_eq_neg_one]
  · show (0 : ComplexNumber R) = ComplexNumber.imaginaryUnit * 0; constructive_ring

/-- **Complex cells hide nothing (local tomography, 16 of 16).** A joint value of two complex cells that every
product of local Pauli reads weighs zero is zero. So the 16 weights of the 16 products of local reads fix a joint
value of two complex cells completely; for a Hermitian joint value they are its 16 real parameters, all reached.
Needs only that 2 has a half.
    Proof: each entry of the joint value, times 4, is a signed sum of four of the weights against products of the
real reads 1, σx, Y and σz (the reads form a basis whose traces are ±2), and Y = i·σy turns the σy weights into
these. -/
theorem local_reads_see_every_joint_value {h : R} (h2 : 2 * h = 1)
    (D : TwoByTwoMatrix (TwoByTwoMatrix (ComplexNumber R)))
    (hw : ∀ a b : Fin 4, trProd D (kron (pauli a) (pauli b)) = 0) : D = jointZero := by
  have h2c : (2 : ComplexNumber R) * ComplexNumber.ofReal h = 1 := ComplexNumber.ext
    (by show (2 : R) * h - 0 * 0 = 1; rw [h2]; constructive_ring) (by show (2 : R) * 0 + 0 * h = 0; constructive_ring)
  have sy : ∀ A : TwoByTwoMatrix (ComplexNumber R), trProd D (kron readY A) = ComplexNumber.imaginaryUnit * trProd D (kron readSigmaY A) := fun A => by
    rw [readY_eq, trProd_kron_smul_left]
  have sy' : ∀ A : TwoByTwoMatrix (ComplexNumber R), trProd D (kron A readY) = ComplexNumber.imaginaryUnit * trProd D (kron A readSigmaY) := fun A => by
    rw [readY_eq, trProd_kron_smul_right]
  have z00 : trProd D (kron readOne readOne) = 0 := hw 0 0
  have z01 : trProd D (kron readOne readX) = 0 := hw 0 1
  have z03 : trProd D (kron readOne readZ) = 0 := hw 0 3
  have z10 : trProd D (kron readX readOne) = 0 := hw 1 0
  have z11 : trProd D (kron readX readX) = 0 := hw 1 1
  have z13 : trProd D (kron readX readZ) = 0 := hw 1 3
  have z30 : trProd D (kron readZ readOne) = 0 := hw 3 0
  have z31 : trProd D (kron readZ readX) = 0 := hw 3 1
  have z33 : trProd D (kron readZ readZ) = 0 := hw 3 3
  have z02 : trProd D (kron readOne readY) = 0 := by
    rw [sy']; have : trProd D (kron readOne readSigmaY) = 0 := hw 0 2; rw [this]; constructive_ring
  have z12 : trProd D (kron readX readY) = 0 := by
    rw [sy']; have : trProd D (kron readX readSigmaY) = 0 := hw 1 2; rw [this]; constructive_ring
  have z32 : trProd D (kron readZ readY) = 0 := by
    rw [sy']; have : trProd D (kron readZ readSigmaY) = 0 := hw 3 2; rw [this]; constructive_ring
  have z20 : trProd D (kron readY readOne) = 0 := by
    rw [sy]; have : trProd D (kron readSigmaY readOne) = 0 := hw 2 0; rw [this]; constructive_ring
  have z21 : trProd D (kron readY readX) = 0 := by
    rw [sy]; have : trProd D (kron readSigmaY readX) = 0 := hw 2 1; rw [this]; constructive_ring
  have z23 : trProd D (kron readY readZ) = 0 := by
    rw [sy]; have : trProd D (kron readSigmaY readZ) = 0 := hw 2 3; rw [this]; constructive_ring
  have z22 : trProd D (kron readY readY) = 0 := by
    rw [sy, sy']; have : trProd D (kron readSigmaY readSigmaY) = 0 := hw 2 2; rw [this]; constructive_ring
  have eaa : (4 : ComplexNumber R) * D.topLeft.topLeft = trProd D (kron readOne readOne) + trProd D (kron readOne readZ) + trProd D (kron readZ readOne) + trProd D (kron readZ readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z00, z03, z30, z33] at eaa
  have eab : (4 : ComplexNumber R) * D.topLeft.topRight = trProd D (kron readOne readX) - trProd D (kron readOne readY) + trProd D (kron readZ readX) - trProd D (kron readZ readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z01, z02, z31, z32] at eab
  have eac : (4 : ComplexNumber R) * D.topLeft.bottomLeft = trProd D (kron readOne readX) + trProd D (kron readOne readY) + trProd D (kron readZ readX) + trProd D (kron readZ readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z01, z02, z31, z32] at eac
  have ead : (4 : ComplexNumber R) * D.topLeft.bottomRight = trProd D (kron readOne readOne) - trProd D (kron readOne readZ) + trProd D (kron readZ readOne) - trProd D (kron readZ readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z00, z03, z30, z33] at ead
  have eba : (4 : ComplexNumber R) * D.topRight.topLeft = trProd D (kron readX readOne) + trProd D (kron readX readZ) - trProd D (kron readY readOne) - trProd D (kron readY readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z10, z13, z20, z23] at eba
  have ebb : (4 : ComplexNumber R) * D.topRight.topRight = trProd D (kron readX readX) - trProd D (kron readX readY) - trProd D (kron readY readX) + trProd D (kron readY readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z11, z12, z21, z22] at ebb
  have ebc : (4 : ComplexNumber R) * D.topRight.bottomLeft = trProd D (kron readX readX) + trProd D (kron readX readY) - trProd D (kron readY readX) - trProd D (kron readY readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z11, z12, z21, z22] at ebc
  have ebd : (4 : ComplexNumber R) * D.topRight.bottomRight = trProd D (kron readX readOne) - trProd D (kron readX readZ) - trProd D (kron readY readOne) + trProd D (kron readY readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z10, z13, z20, z23] at ebd
  have eca : (4 : ComplexNumber R) * D.bottomLeft.topLeft = trProd D (kron readX readOne) + trProd D (kron readX readZ) + trProd D (kron readY readOne) + trProd D (kron readY readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z10, z13, z20, z23] at eca
  have ecb : (4 : ComplexNumber R) * D.bottomLeft.topRight = trProd D (kron readX readX) - trProd D (kron readX readY) + trProd D (kron readY readX) - trProd D (kron readY readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z11, z12, z21, z22] at ecb
  have ecc : (4 : ComplexNumber R) * D.bottomLeft.bottomLeft = trProd D (kron readX readX) + trProd D (kron readX readY) + trProd D (kron readY readX) + trProd D (kron readY readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z11, z12, z21, z22] at ecc
  have ecd : (4 : ComplexNumber R) * D.bottomLeft.bottomRight = trProd D (kron readX readOne) - trProd D (kron readX readZ) + trProd D (kron readY readOne) - trProd D (kron readY readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z10, z13, z20, z23] at ecd
  have eda : (4 : ComplexNumber R) * D.bottomRight.topLeft = trProd D (kron readOne readOne) + trProd D (kron readOne readZ) - trProd D (kron readZ readOne) - trProd D (kron readZ readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z00, z03, z30, z33] at eda
  have edb : (4 : ComplexNumber R) * D.bottomRight.topRight = trProd D (kron readOne readX) - trProd D (kron readOne readY) - trProd D (kron readZ readX) + trProd D (kron readZ readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z01, z02, z31, z32] at edb
  have edc : (4 : ComplexNumber R) * D.bottomRight.bottomLeft = trProd D (kron readOne readX) + trProd D (kron readOne readY) - trProd D (kron readZ readX) - trProd D (kron readZ readY) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z01, z02, z31, z32] at edc
  have edd : (4 : ComplexNumber R) * D.bottomRight.bottomRight = trProd D (kron readOne readOne) - trProd D (kron readOne readZ) - trProd D (kron readZ readOne) + trProd D (kron readZ readZ) := by
    simp only [trProd, tdot, kron, smul, readOne, readX, readY, readZ, one]; constructive_ring
  rw [z00, z03, z30, z33] at edd
  exact TwoByTwoMatrix.ext (TwoByTwoMatrix.ext (eq_zero_of_four_mul_eq_zero h2c (by rw [eaa]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [eab]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [eac]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ead]; constructive_ring)))
    (TwoByTwoMatrix.ext (eq_zero_of_four_mul_eq_zero h2c (by rw [eba]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ebb]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ebc]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ebd]; constructive_ring)))
    (TwoByTwoMatrix.ext (eq_zero_of_four_mul_eq_zero h2c (by rw [eca]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ecb]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ecc]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [ecd]; constructive_ring)))
    (TwoByTwoMatrix.ext (eq_zero_of_four_mul_eq_zero h2c (by rw [eda]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [edb]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [edc]; constructive_ring)) (eq_zero_of_four_mul_eq_zero h2c (by rw [edd]; constructive_ring)))


end ComplexReads

/-! ## The rungs, together -/

/-- **The rungs picked (C82, W1 and W3), over the constructive reals.** Octonions break the operation's grouping, so
no grouped system holds them (axiom 1); a cell of constructive reals has no quarter turn; two quaternion cells with
constructive-real parts can't share one that is untouched by the turns at either cell; two complex cells can. -/
theorem rungs_picked :
    NumberJobs.ocirc (NumberJobs.ocirc NumberJobs.e1 NumberJobs.e2) NumberJobs.e4 ≠
      NumberJobs.ocirc NumberJobs.e1 (NumberJobs.ocirc NumberJobs.e2 NumberJobs.e4) ∧
    (∀ c : ConstructiveReal, c * c ≠ -1) ∧
    (∀ J : QQ ConstructiveReal, J * QQ.iA = QQ.iA * J → J * QQ.jA = QQ.jA * J → J * QQ.iB = QQ.iB * J →
      J * QQ.jB = QQ.jB * J → J * J ≠ QQ.num (-1)) ∧
    (∀ X : ComplexNumber ConstructiveComplex, X * iA = iA * X) ∧ (iA : ComplexNumber ConstructiveComplex) * iA = -1 :=
  ⟨NumberJobs.oct_not_grouped, real_no_turn,
   fun J => quat_pair_no_shared two_mul_half real_no_turn J,
   complex_pair_shared.1, complex_pair_shared.2.1⟩

end WhyComplex
