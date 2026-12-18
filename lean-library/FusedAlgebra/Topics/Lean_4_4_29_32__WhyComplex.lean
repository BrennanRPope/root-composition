-- Name note (Dec 8, 2026 review): The file does not prove that complex numbers are forced; that conclusion is
--  argued on the page. It proves three supporting facts: no fraction squares to −1, the quaternion pair has no
--  central quarter turn, and real two-cell matrices miss local tomography (plus octonions failing to group).
/-
  4.4.29.32 Why complex: the rungs ruled out, in Lean, with fraction parts
  ========================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md and
  checks.py (W1 to W4). Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Every number here is a
  fraction (`Rat`): no real numbers are used, in line with the finite, rational core (Brennan, Dec 7,
  2026, on a call: a finite or rational core, with real-number models proved as its limit).

  Brennan (Dec 7, 2026, on a call): "I'd like to do both ... let's just go ahead and go with any
  recommended work next", to proving in Lean that the axioms pick complex values (C82), which until
  now was checked by numbers only.

  The claim (C82): with flagged axioms 6 and 7, axioms 1 to 3 pick complex values. The rungs to beat
  are real, quaternion and octonion. checks.py ran four checks; this file proves three of them and
  points to the fourth:

    W1 octonions break the operation's grouping (axiom 1). Already proved:
       `NumberJobs.oct_not_grouped`, `NumberJobs.no_grouped_home` (0.4.4.1).

    W3 the shared quarter turn. The clock axioms give each system a quarter turn J with J·J = −1
       (energy is a turning rate, C70; each point keeps its own zero, axiom 2), and sync (axiom 3)
       asks two cells to share it, so it must sit in their joint values (axiom 7's product) and be
       untouched by every turn made at either cell alone. Proved here:
         reals: no fraction squares to −1, so a real cell has no quarter turn (`real_no_turn`);
         quaternions: a quaternion that commutes with i and j is a plain number (`quat_central`),
           and a joint value of two quaternion cells that commutes with i and j at each cell is a
           plain number too (`pair_central`), so no quarter turn can be shared (`quat_pair_no_shared`);
         complex: the quarter turn i at either cell commutes with every joint value and squares to −1
           (`complex_pair_shared`), so complex cells can share one.

    W2 reals hide a record. Two real cells (two rebits, Wootters 1990): the joint value Y⊗Y, with Y
       the real quarter turn [[0, −1], [1, 0]], is symmetric and nonzero, yet every product of local
       reads gives it weight exactly zero (`rebit_hidden`), so two joint states that differ by it look
       the same to every local read: a record written nowhere. Over the complex numbers the same
       direction is −σ_y⊗σ_y, a product of local reads (`hidden_is_local_over_complex`), so nothing hides.

    W4 the survivor gives one time and three space directions: `OneDial` (C47, 0.4.4 G3).

  `rungs_picked` gathers W1 and W3 in one statement.

  Assumptions: the quarter turn J with J·J = −1 is the clock axioms' reading (3.1.8, C70), taken as
  given here, not re-derived; "untouched by every local turn" is axiom 3's sync read as agreement
  of neighbouring quarter turns (AXIOMS.md section 5); the joint is axiom 7's product, flagged. Only
  i and j are used as local turns (k = i·j follows), which makes the theorems stronger. Not proved
  here: that local reads of two complex cells reach every joint value (16 of 16, checked in
  checks.py W2), and the parameter counts of W2 (10 joint, 9 reached for rebits) beyond the one
  hidden direction exhibited.

  Known vs new: the rung results are known (Frobenius 1878; Stueckelberg 1960; Wootters 1990; Hardy
  2001; Baez 2012); the reading that the clock axioms plus sync supply the shared quarter turn is ours.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace WhyComplex

-- `sq_nonneg` (A fraction times itself is never negative): same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- **Reals: no quarter turn.** No fraction squares to −1, so a cell of plain numbers has no J. -/
theorem real_no_turn (c : Rat) : c * c ≠ -1 := by
  have := Moves.Missing.sq_nonneg c; constructive_linarith

/-! ## Quaternions with fraction parts -/

/-- A quaternion w + x·i + y·j + z·k with fraction parts. -/
structure Q where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq

namespace Q

@[ext] theorem ext {a b : Q} (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by cases a; cases b; simp_all

instance : Add Q := ⟨fun a b => ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub Q := ⟨fun a b => ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance : Neg Q := ⟨fun a => ⟨-a.w, -a.x, -a.y, -a.z⟩⟩
/-- Hamilton's product. -/
instance : Mul Q := ⟨fun a b =>
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩⟩

/-- A plain number as a quaternion. -/
def num (r : Rat) : Q := ⟨r, 0, 0, 0⟩
def one : Q := num 1
def zero : Q := num 0
def qi : Q := ⟨0, 1, 0, 0⟩
def qj : Q := ⟨0, 0, 1, 0⟩

@[simp] theorem add_w (a b : Q) : (a + b).w = a.w + b.w := rfl
@[simp] theorem add_x (a b : Q) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_y (a b : Q) : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_z (a b : Q) : (a + b).z = a.z + b.z := rfl
@[simp] theorem sub_w (a b : Q) : (a - b).w = a.w - b.w := rfl
@[simp] theorem sub_x (a b : Q) : (a - b).x = a.x - b.x := rfl
@[simp] theorem sub_y (a b : Q) : (a - b).y = a.y - b.y := rfl
@[simp] theorem sub_z (a b : Q) : (a - b).z = a.z - b.z := rfl
@[simp] theorem neg_w (a : Q) : (-a).w = -a.w := rfl
@[simp] theorem neg_x (a : Q) : (-a).x = -a.x := rfl
@[simp] theorem neg_y (a : Q) : (-a).y = -a.y := rfl
@[simp] theorem neg_z (a : Q) : (-a).z = -a.z := rfl
@[simp] theorem mul_w (a b : Q) : (a * b).w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z := rfl
@[simp] theorem mul_x (a b : Q) : (a * b).x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y := rfl
@[simp] theorem mul_y (a b : Q) : (a * b).y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x := rfl
@[simp] theorem mul_z (a b : Q) : (a * b).z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w := rfl

end Q

open Q

/-- **A quaternion that commutes with i and j is a plain number.** The centre of the quaternions is
the real line (here, the fractions). -/
theorem quat_central (q : Q) (hi : q * qi = qi * q) (hj : q * qj = qj * q) : q = num q.w := by
  have h1 := congrArg Q.y hi; have h2 := congrArg Q.z hi; have h3 := congrArg Q.z hj
  simp [qi, qj] at h1 h2 h3
  ext <;> simp [num] <;> constructive_linarith

/-! ## Two quaternion cells

A joint value of two quaternion cells is written with the first cell's units 1, i, j, k and a
quaternion coefficient for the second cell: X = 1⊗X.w + i⊗X.x + j⊗X.y + k⊗X.z. Units of the two
cells commute with each other, so the product follows Hamilton's table on the first cell's units and
multiplies the coefficients in order. This is the real tensor product of axiom 7. -/

/-- A joint value of two quaternion cells. -/
structure QQ where
  w : Q
  x : Q
  y : Q
  z : Q

namespace QQ

@[ext] theorem ext {a b : QQ} (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by cases a; cases b; simp_all

/-- The product of two joint values. -/
instance : Mul QQ := ⟨fun a b =>
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩⟩

@[simp] theorem mul_w (a b : QQ) : (a * b).w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z := rfl
@[simp] theorem mul_x (a b : QQ) : (a * b).x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y := rfl
@[simp] theorem mul_y (a b : QQ) : (a * b).y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x := rfl
@[simp] theorem mul_z (a b : QQ) : (a * b).z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w := rfl

/-- i at the first cell (i⊗1) and j at the first cell (j⊗1). -/
def iA : QQ := ⟨Q.zero, Q.one, Q.zero, Q.zero⟩
def jA : QQ := ⟨Q.zero, Q.zero, Q.one, Q.zero⟩
/-- i at the second cell (1⊗i) and j at the second cell (1⊗j). -/
def iB : QQ := ⟨Q.qi, Q.zero, Q.zero, Q.zero⟩
def jB : QQ := ⟨Q.qj, Q.zero, Q.zero, Q.zero⟩
/-- A plain number r as a joint value (r·1⊗1). -/
def num (r : Rat) : QQ := ⟨Q.num r, Q.zero, Q.zero, Q.zero⟩

end QQ

open QQ

/-- **A joint value of two quaternion cells that commutes with i and j at each cell is a plain
number.** The centre of the quaternion pair is the real line. -/
theorem pair_central (X : QQ) (h1 : X * iA = iA * X) (h2 : X * jA = jA * X)
    (h3 : X * iB = iB * X) (h4 : X * jB = jB * X) : X = QQ.num X.w.w := by
  -- commuting with i and j at the first cell clears the i, j, k slots
  have a1 := congrArg QQ.y h1; have a2 := congrArg QQ.z h1; have a3 := congrArg QQ.z h2
  have a4 := congrArg QQ.w h3; have a5 := congrArg QQ.w h4
  simp [iA, jA, iB, jB, Q.one, Q.zero, Q.num] at a1 a2 a3 a4 a5
  have b1 := congrArg Q.w a1; have b2 := congrArg Q.x a1; have b3 := congrArg Q.y a1
  have b4 := congrArg Q.z a1
  have c1 := congrArg Q.w a2; have c2 := congrArg Q.x a2; have c3 := congrArg Q.y a2
  have c4 := congrArg Q.z a2
  have d1 := congrArg Q.w a3; have d2 := congrArg Q.x a3; have d3 := congrArg Q.y a3
  have d4 := congrArg Q.z a3
  have e2 := congrArg Q.y a4; have e3 := congrArg Q.z a4; have e4 := congrArg Q.z a5
  simp [Q.qi, Q.qj] at b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e2 e3 e4
  ext <;> simp [QQ.num, Q.num, Q.zero] <;> constructive_linarith

/-- **Quaternion cells can't share a quarter turn.** No joint value of two quaternion cells that is
untouched by the turns i and j at either cell squares to −1. -/
theorem quat_pair_no_shared (J : QQ) (h1 : J * iA = iA * J) (h2 : J * jA = jA * J)
    (h3 : J * iB = iB * J) (h4 : J * jB = jB * J) : J * J ≠ QQ.num (-1) := by
  intro hJ
  have hc := pair_central J h1 h2 h3 h4
  rw [hc] at hJ
  have := congrArg (fun X : QQ => X.w.w) hJ
  simp [QQ.num, Q.num, Q.zero] at this
  exact real_no_turn J.w.w (by constructive_linarith)

/-! ## Two complex cells -/

/-- A complex number with fraction parts. -/
structure C where
  re : Rat
  im : Rat

namespace C
@[ext] theorem ext {a b : C} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp_all
instance : Mul C := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : Add C := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub C := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
@[simp] theorem mul_re (a b : C) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : C) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem add_re (a b : C) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : C) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : C) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : C) : (a - b).im = a.im - b.im := rfl
end C

/-- A joint value of two complex cells: X = 1⊗X.w + i⊗X.x with complex coefficients for the second
cell (the real tensor product of axiom 7). -/
structure CC where
  w : C
  x : C

namespace CC
@[ext] theorem ext {a b : CC} (h1 : a.w = b.w) (h2 : a.x = b.x) : a = b := by
  cases a; cases b; simp_all
instance : Mul CC := ⟨fun a b => ⟨a.w * b.w - a.x * b.x, a.w * b.x + a.x * b.w⟩⟩
@[simp] theorem mul_w (a b : CC) : (a * b).w = a.w * b.w - a.x * b.x := rfl
@[simp] theorem mul_x (a b : CC) : (a * b).x = a.w * b.x + a.x * b.w := rfl
/-- i at the first cell, i at the second cell, and −1. -/
def iA : CC := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
def iB : CC := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
def negOne : CC := ⟨⟨-1, 0⟩, ⟨0, 0⟩⟩
end CC

/-- **Complex cells can share a quarter turn.** The turn i at the first cell commutes with every
joint value of two complex cells and squares to −1; so does i at the second cell. Sync (axiom 3)
then makes the two one (checks.py W2). -/
theorem complex_pair_shared :
    (∀ X : CC, X * CC.iA = CC.iA * X) ∧ CC.iA * CC.iA = CC.negOne ∧
    (∀ X : CC, X * CC.iB = CC.iB * X) ∧ CC.iB * CC.iB = CC.negOne := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X; ext <;> simp [CC.iA] <;> constructive_ring
  · ext <;> simp [CC.iA, CC.negOne] <;> constructive_ring
  · intro X; ext <;> simp [CC.iB] <;> constructive_ring
  · ext <;> simp [CC.iB, CC.negOne] <;> constructive_ring

/-! ## W2: two real cells hide a record -/

/-- A 2 × 2 real matrix with fraction entries, by its four entries. -/
abbrev M2 := Fin 2 → Fin 2 → Rat
/-- A 4 × 4 joint matrix of two cells, indexed by (row at A, column at A, row at B, column at B). -/
abbrev M4 := Fin 2 → Fin 2 → Fin 2 → Fin 2 → Rat

/-- The joint matrix of a read at A and a read at B (the Kronecker product). -/
def kron (A B : M2) : M4 := fun i j k l => A i j * B k l
/-- Sum over the two values of an index. -/
def s2 (f : Fin 2 → Rat) : Rat := f 0 + f 1
/-- The weight a joint state P gives a joint read R: the trace of their product, written for
symmetric matrices as the sum of entry-by-entry products. -/
def weight (P R : M4) : Rat :=
  s2 fun i => s2 fun j => s2 fun k => s2 fun l => P i j k l * R i j k l

/-- The real quarter turn Y = [[0, −1], [1, 0]]: Y·Y = −1. -/
def Y : M2 := fun i j => if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- **Two real cells hide a record (W2).** The joint value Y⊗Y is symmetric (as a joint matrix, its
entry at (i, j, k, l) equals the one at (j, i, l, k)) and nonzero, yet every product of symmetric
local reads gives it weight zero: adding it to a joint state changes no local read at all. -/
theorem rebit_hidden :
    (∀ i j k l, kron Y Y i j k l = kron Y Y j i l k) ∧ kron Y Y 0 1 0 1 ≠ 0 ∧
    ∀ A B : M2, A 0 1 = A 1 0 → B 0 1 = B 1 0 → weight (kron Y Y) (kron A B) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    match i, j, k, l with
    | 0, 0, _, _ => simp [kron, Y]
    | 1, 1, _, _ => simp [kron, Y]
    | 0, 1, 0, 0 => simp [kron, Y]
    | 0, 1, 1, 1 => simp [kron, Y]
    | 0, 1, 0, 1 => simp [kron, Y] <;> constructive_ring
    | 0, 1, 1, 0 => simp [kron, Y]
    | 1, 0, 0, 0 => simp [kron, Y]
    | 1, 0, 1, 1 => simp [kron, Y]
    | 1, 0, 0, 1 => simp [kron, Y]
    | 1, 0, 1, 0 => simp [kron, Y] <;> constructive_ring
  · simp [kron, Y]; constructive_linarith
  · intro A B hA hB
    simp [weight, s2, kron, Y]
    rw [hA, hB]; constructive_ring

/-- **Over the complex numbers nothing hides.** The same direction is a product of local reads:
with σ_y = −i·Y (Hermitian), Y⊗Y = (i·σ_y)⊗(i·σ_y) = −σ_y⊗σ_y, since i·i = −1. Stated on the
scalars: for any entries a, b of σ_y at A and B, (i·a)(i·b) = −(a·b). -/
theorem hidden_is_local_over_complex (a b : C) :
    (⟨0, 1⟩ * a) * (⟨0, 1⟩ * b) = (⟨-1, 0⟩ : C) * (a * b) := by
  ext <;> simp <;> constructive_ring

/-! ## The rungs, together -/

/-- **The rungs picked (C82, W1 and W3).** Octonions break the operation's grouping, so no grouped
system holds them (axiom 1); a real cell has no quarter turn; two quaternion cells can't share one
that is untouched by the turns at either cell; two complex cells can. -/
theorem rungs_picked :
    NumberJobs.ocirc (NumberJobs.ocirc NumberJobs.e1 NumberJobs.e2) NumberJobs.e4 ≠
      NumberJobs.ocirc NumberJobs.e1 (NumberJobs.ocirc NumberJobs.e2 NumberJobs.e4) ∧
    (∀ c : Rat, c * c ≠ -1) ∧
    (∀ J : QQ, J * QQ.iA = QQ.iA * J → J * QQ.jA = QQ.jA * J → J * QQ.iB = QQ.iB * J →
      J * QQ.jB = QQ.jB * J → J * J ≠ QQ.num (-1)) ∧
    (∀ X : CC, X * CC.iA = CC.iA * X) ∧ CC.iA * CC.iA = CC.negOne :=
  ⟨NumberJobs.oct_not_grouped, real_no_turn, quat_pair_no_shared,
   complex_pair_shared.1, complex_pair_shared.2.1⟩

end WhyComplex
