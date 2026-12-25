module

public import FusedAlgebra.Basic

/-!
# Circle rings: arithmetic with the circle operation as the primitive

The circle operation is taken here as a basic operation, not as shorthand for `a + b + a * b`. A
*circle ring* (`CircFound.CircRing`) is an abelian group `(R, +, 0)` with a binary
operation `circ` and a constant `wall` such that

* M1: `circ a b = circ b a` (a box turned on its side);
* M2: `circ (circ a b) c = circ a (circ b c)` (a 3-D box built two ways);
* M3: `circ a wall = wall` (the wall: a side of length `0` flattens the box);
* M4: `circ a (b + c) = circ a b + circ a c - a` (cutting a box in two along one side: the shared
  strip is counted once).

Multiplication is then *defined*: `a * b = circ a b - a - b`, and `1 = -wall`. That `0` is the
identity of `circ` is not an axiom; it follows from M4 (`CircRing.circ_zero`).

## Main results

* `CircRing.instCommRing`: every circle ring is a commutative ring (mathlib's `CommRing`).
* `CircRing.circleOp_eq_circ`: in that ring, `a ✳ b = a + b + a * b` is the primitive `circ`.
* `ofCommRing`: every commutative ring is a circle ring, with `circ = ✳` and `wall = -1`.
* `instCommRing_ofCommRing`, `ofCommRing_instCommRing`, `equivCommRing`: the two constructions
  are inverse to each other, so circle ring structures and commutative ring structures on a
  type are the same thing.
* `CircField`, `CircField.instField`, `ofField`: one more axiom (everything off the wall has a way
  back) gives exactly the fields.

This is the mathlib form of `FusedAlgebra.Foundations.CircleRing`. The underlying mathematics is
known: `circ` is the circle operation of ring theory (see `FusedAlgebra.Basic` and mathlib's
`PreQuasiregular`), and a ring can be recovered from its circle operation and its additive group.
What the file records is that the axioms M1 to M4 are enough.
-/

@[expose] public section

namespace CircFound

open CircleOp

/-- A circle ring: an abelian group with a primitive circle operation `circ` and a wall `wall`. The
abelian group axioms (A1 to A4 in the original) are mathlib's `AddCommGroup`. -/
class CircRing (R : Type*) extends AddCommGroup R where
  /-- The primitive circle operation. -/
  circ : R → R → R
  /-- The wall: the element that absorbs everything under `circ`. -/
  wall : R
  /-- M1: the circle operation is commutative. -/
  circ_comm : ∀ a b, circ a b = circ b a
  /-- M2: the circle operation is associative. -/
  circ_assoc : ∀ a b c, circ (circ a b) c = circ a (circ b c)
  /-- M3: the wall absorbs. -/
  circ_wall : ∀ a, circ a wall = wall
  /-- M4: cutting a box in two along one side counts the shared strip once. -/
  circ_add : ∀ a b c, circ a (b + c) = circ a b + circ a c - a

namespace CircRing

variable {R : Type*} [CircRing R]

/-! ### The circle operation laws that follow -/

/-- `0` is the identity of the circle operation. Not an axiom: cut a box along a side of length `0`
and both pieces are the whole box, so the box adds nothing. -/
theorem circ_zero (a : R) : circ a 0 = a := by
  have h := circ_add a 0 0
  rw [add_zero, add_sub_assoc] at h
  exact sub_eq_zero.mp (left_eq_add.mp h)

theorem zero_circ (a : R) : circ 0 a = a := by rw [circ_comm, circ_zero]

/-- The wall is unique: any element that absorbs everything is the wall. -/
theorem wall_unique (v : R) (hv : ∀ a, circ a v = v) : v = wall := by
  rw [← hv wall, circ_comm, circ_wall]

/-! ### Multiplication, defined from the circle operation -/

/-- The product: `a * b = circ a b - a - b`, the box minus its two edges. -/
instance instMul : Mul R := ⟨fun a b ↦ circ a b - a - b⟩

/-- The unit: `1 = -wall`. -/
instance instOne : One R := ⟨-wall⟩

theorem mul_def (a b : R) : a * b = circ a b - a - b := rfl

theorem one_eq_neg_wall : (1 : R) = -wall := rfl

/-- The circle operation is the two edges plus the corner. -/
theorem circ_eq (a b : R) : circ a b = a + b + a * b := by
  rw [mul_def]; abel

protected theorem mul_comm (a b : R) : a * b = b * a := by
  rw [mul_def, mul_def, circ_comm]; abel

protected theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [mul_def, circ_zero]; abel

protected theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CircRing.mul_comm, CircRing.mul_zero]

/-- Distributivity, from M4. -/
protected theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  simp only [mul_def, circ_add]; abel

protected theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CircRing.mul_comm, CircRing.mul_add, CircRing.mul_comm c, CircRing.mul_comm c]

protected theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← CircRing.mul_add, neg_add_cancel, CircRing.mul_zero]

/-- Associativity of the product, from M2 and M4. -/
protected theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  have h := circ_assoc a b c
  simp only [circ_eq, CircRing.mul_add, CircRing.add_mul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]; abel

/-- The wall times anything: `a * wall = -a`. -/
theorem mul_wall (a : R) : a * wall = -a := by
  rw [mul_def, circ_wall]; abel

protected theorem mul_one (a : R) : a * 1 = a := by
  rw [one_eq_neg_wall, CircRing.mul_neg, mul_wall, neg_neg]

/-! ### The commutative ring it carries -/

/-- Every circle ring is a commutative ring, with product `circ a b - a - b` and unit
`-wall`. -/
instance instCommRing : CommRing R where
  __ := ‹CircRing R›.toAddCommGroup
  mul_assoc := CircRing.mul_assoc
  one_mul a := by rw [CircRing.mul_comm, CircRing.mul_one]
  mul_one := CircRing.mul_one
  left_distrib := CircRing.mul_add
  right_distrib := CircRing.add_mul
  zero_mul := CircRing.zero_mul
  mul_zero := CircRing.mul_zero
  mul_comm := CircRing.mul_comm

/-- In the derived ring, the library's circle operation `a ✳ b = a + b + a * b` is exactly the
primitive `circ`. So every theorem about `✳` is a theorem about `circ`. -/
theorem circleOp_eq_circ (a b : R) : a ✳ b = circ a b := (circ_eq a b).symm

theorem wall_eq_neg_one : (wall : R) = -1 := by rw [one_eq_neg_wall, neg_neg]

end CircRing

/-! ### Every commutative ring is a circle ring, and back and forth is the identity -/

/-- A commutative ring gives a circle ring: `circ a b = a ✳ b` and `wall = -1`. -/
abbrev ofCommRing (R : Type*) [CommRing R] : CircRing R where
  circ a b := a ✳ b
  wall := -1
  circ_comm := circ_comm
  circ_assoc := circ_assoc
  circ_wall := circ_neg_one
  circ_add a b c := by simp only [circ_def]; ring

/-- Ring → circle ring → product: the product comes back unchanged. -/
theorem roundtrip_mul (R : Type*) [CommRing R] (a b : R) :
    (ofCommRing R).instMul.mul a b = a * b := by
  change a ✳ b - a - b = a * b
  rw [circ_def]; ring

/-- Circle ring → ring → the circle operation: `circ` comes back unchanged. -/
theorem roundtrip_circ (R : Type*) [CircRing R] (a b : R) :
    (ofCommRing R).circ a b = CircRing.circ a b := CircRing.circleOp_eq_circ a b

/-- Circle ring → ring → circle ring: the wall comes back unchanged. -/
theorem roundtrip_wall (R : Type*) [CircRing R] : (ofCommRing R).wall = (CircRing.wall : R) :=
  CircRing.wall_eq_neg_one.symm

/-- Two circle ring structures with the same abelian group, circle operation and wall are equal.
-/
theorem CircRing.ext' {R : Type*} {i j : CircRing R} (h : i.toAddCommGroup = j.toAddCommGroup)
    (hm : i.circ = j.circ) (hw : i.wall = j.wall) : i = j := by
  obtain ⟨⟩ := i
  obtain ⟨⟩ := j
  congr

/-- Ring → circle ring → ring gives back the ring structure we started with. -/
theorem instCommRing_ofCommRing (R : Type*) [i : CommRing R] :
    (ofCommRing R).instCommRing = i :=
  CommRing.ext rfl (by ext a b; exact roundtrip_mul R a b)

/-- Circle ring → ring → circle ring gives back the structure we started with. -/
theorem ofCommRing_instCommRing (R : Type*) [i : CircRing R] : ofCommRing R = i :=
  CircRing.ext' rfl (by ext a b; exact roundtrip_circ R a b) (roundtrip_wall R)

/-- Circle ring structures and commutative ring structures on a type are the same thing. -/
def equivCommRing (R : Type*) : CircRing R ≃ CommRing R where
  toFun i := i.instCommRing
  invFun i := @ofCommRing R i
  left_inv i := @ofCommRing_instCommRing R i
  right_inv i := @instCommRing_ofCommRing R i

/-! ### Fields: one more axiom, the way back -/

/-- A circle field: a circle ring that is not flat (`0 ≠ wall`) and in which every box off
the wall can be undone. -/
class CircField (R : Type*) extends CircRing R where
  /-- F1: not everything is flat. -/
  zero_ne_wall : (0 : R) ≠ wall
  /-- F2: every element off the wall has a way back. -/
  way_back : ∀ a, a ≠ wall → ∃ b, circ a b = 0

namespace CircField

open CircRing

variable {R : Type*} [CircField R]

theorem add_wall_ne {a : R} (h : a ≠ 0) : a + wall ≠ wall := by simpa using h

protected theorem zero_ne_one : (0 : R) ≠ 1 := fun e ↦
  zero_ne_wall (R := R) <| by rw [wall_eq_neg_one, ← e, neg_zero]

open Classical in
/-- The reciprocal, built from the way back: if `circ (a - 1) b = 0` then `a * (1 + b) = 1`. -/
noncomputable def inv (a : R) : R :=
  if h : a = 0 then 0 else 1 + Classical.choose (way_back (a + wall) (add_wall_ne h))

theorem mul_inv {a : R} (h : a ≠ 0) : a * inv a = 1 := by
  have hb := Classical.choose_spec (way_back (a + wall) (add_wall_ne h))
  rw [inv, dite_eq_right h]
  generalize Classical.choose (way_back (a + wall) (add_wall_ne h)) = b at hb
  rw [← circleOp_eq_circ, wall_eq_neg_one, circ_def] at hb
  linear_combination hb

theorem inv_zero : inv (0 : R) = 0 := dite_eq_left rfl

/-- A circle field is a field. -/
noncomputable instance instField : Field R where
  __ := CircRing.instCommRing (R := R)
  inv := inv
  exists_pair_ne := ⟨0, 1, CircField.zero_ne_one⟩
  mul_inv_cancel _ h := mul_inv h
  inv_zero := inv_zero
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- The way back, in closed form: the circle inverse of `u` is `-u / (1 + u)`. -/
theorem way_back_formula (u : R) (h : 1 + u ≠ 0) : CircRing.circ u (circInv u) = 0 := by
  rw [← circleOp_eq_circ, circ_circInv u h]

end CircField

/-- A field gives a circle field: off the wall `-1` the way back is `circInv`. -/
abbrev ofField (K : Type*) [Field K] : CircField K :=
  have h0 : (0 : K) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have hb (a : K) (h : a ≠ -1) : ∃ b, a ✳ b = 0 :=
    ⟨circInv a, circ_circInv a fun e ↦ h (eq_neg_of_add_eq_zero_right e)⟩
  { ofCommRing K with
    zero_ne_wall := h0
    way_back := hb }

/-- Field → circle field → field gives back the ring structure we started with (and so the
same inverse, since inverses in a field are unique). -/
theorem toCommRing_instField_ofField (K : Type*) [i : Field K] :
    (ofField K).instField.toCommRing = i.toCommRing :=
  instCommRing_ofCommRing K

end CircFound
