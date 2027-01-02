import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs

/-
  0.4.4.2 Doubling: the octonions from the operation, and where each step pays
  ============================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  The octonions should fit the operation; this page tries the doubling, then adds the biquaternions, vectors and
  the Jordan test.

  A level is a set of values with sums, differences, a product, a conjugate, zero, one and scaling by
  fractions (any commutative ring R: fractions, whole numbers). The operation on a level is
  x ∘ₖ y = x + y + k·xy (`circ`). Doubling (Cayley–Dickson, repo convention) makes pairs of values with
  (a, b)(c, d) = (ac − d̄b, da + bc̄) and (a, b)‾ = (ā, −b) (`dbl`).

  What this file shows:
    A. The step, at any level (`swap_gap`, `group_gap`): with the new unit ℓ = (0, 1),
       (a, 0)ℓ = (0, a) but ℓ(a, 0) = (0, ā), and ((a, 0)(b, 0))ℓ = (0, ab) but (a, 0)((b, 0)ℓ) = (0, ba).
       So a doubled level commutes only if the conjugate is plain (`commute_needs_plain_conjugate`), and it
       groups only if the level below commutes (`group_needs_commuting`).
    B. The ladder from fractions: complex numbers commute and group (`cx_comm`, `cx_assoc`), quaternions
       group (`qt_assoc`) but don't commute (`qt_not_comm`, and again from step A: `qt_not_comm'`), octonions
       group two at a time (`oc_alt_left`, `oc_alt_right`, `oc_flexible`) and keep sizes multiplying
       (`oc_sizes_multiply`) but don't group (`oc_not_assoc`; from step A, because quaternions don't commute:
       `oc_not_assoc'`), sedenions lose two-at-a-time grouping (`se_not_alt`) and have zero divisors
       (`se_zero_divisor`), though they stay flexible (`se_flexible`). Their zero divisors are pure imaginary
       (`se_dot_real`, `se_zero_divisor_imaginary`): through the lift they are two values off the wall whose
       operation lands on the wall, and both sit at the wall's own real level (`se_circ_hits_wall`).
    C. The operation on octonions: the lift 1 + k(x ∘ y) = (1 + kx)(1 + ky) holds (`oc_lift`), the operation's
       grouping gap is k² times the product's (`oc_circ_gap`), so it groups two at a time
       (`oc_circ_alt_left`, `oc_circ_alt_right`) and not in general (`oc_circ_not_grouped`); on sedenions it
       loses two at a time too (`se_circ_not_alt`).
    D. The other doubling: a central unit I with I² = −1 (`tdbl`) on the quaternions gives the biquaternions,
       which group (`bq_groups`, `bq_circ_groups`), have I central (`bq_unit`), and have zero divisors
       (`bq_zero_divisor`): they keep grouping and lose sizes multiplying.
    E. Jordan: the operation made symmetric is the Jordan product through the lift (`oc_jordan_lift`), the
       octonions' Jordan product obeys the Jordan identity (`oc_jordan`), and a Jordan product need not
       group even on quaternions (`qt_jordan_not_grouped`).
    F. In the join (`NumberJobs`): the biquaternions are the quaternions plus the central quarter turn of
       space (`biquaternions_in_join`), and a vector times a vector is its dot part plus its wedge part
       (`vector_product`, `dot_part`, `wedge_part`, `vector_circ`).

  Known vs new: the doubling and its ladder are Cayley (1845), Graves (1843), Dickson (1919); the losses step by
  step are standard (Schafer 1966; Baez 2002); Artin's theorem (two-generated subalgebras of an alternative
  algebra group) and Hurwitz (1898) are classical; biquaternions are Hamilton's; the dot-plus-wedge product is
  Clifford's (1878); Jordan algebras are Jordan, von Neumann and Wigner (1934). Ours: running the operation on
  every level and reading each loss through it (the operation's gap is k² times the product's at every level).
-/

namespace Doubling

open Lean.Grind

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## A. A level and its double -/

/-- A level: values with sums, differences, a product, a conjugate, zero, one and scaling by R. -/
structure Level (R V : Type) where
  add : V → V → V
  sub : V → V → V
  mul : V → V → V
  star : V → V
  zero : V
  one : V
  smul : R → V → V

/-- The operation on a level: x ∘ₖ y = x + y + k·xy. It is page 0.1's, with the level's own sum and with k times its product for
    the cross term, so every level up the ladder shares one operation and differs only in that term. -/
def circ {R V : Type} (L : Level R V) (k : R) : V → V → V :=
  @CircleOp.composeWithCrossTerm V ⟨L.add⟩ fun x y => L.smul k (L.mul x y)

/-- The operation in the named pieces of a level. -/
theorem circ_eq_add_add_smul_mul {R V : Type} (L : Level R V) (k : R) (x y : V) :
    circ L k x y = L.add (L.add x y) (L.smul k (L.mul x y)) := rfl

/-- Cayley–Dickson doubling: (a, b)(c, d) = (ac − d̄b, da + bc̄), (a, b)‾ = (ā, −b). -/
def dbl {R V : Type} (L : Level R V) : Level R (V × V) where
  add x y := (L.add x.1 y.1, L.add x.2 y.2)
  sub x y := (L.sub x.1 y.1, L.sub x.2 y.2)
  mul x y := (L.sub (L.mul x.1 y.1) (L.mul (L.star y.2) x.2), L.add (L.mul y.2 x.1) (L.mul x.2 (L.star y.1)))
  star x := (L.star x.1, L.sub L.zero x.2)
  zero := (L.zero, L.zero)
  one := (L.one, L.zero)
  smul k x := (L.smul k x.1, L.smul k x.2)

/-- The zero and one rules a level needs for step A. -/
structure Unital {R V : Type} (L : Level R V) : Prop where
  zero_mul : ∀ a, L.mul L.zero a = L.zero
  mul_zero : ∀ a, L.mul a L.zero = L.zero
  one_mul : ∀ a, L.mul L.one a = a
  mul_one : ∀ a, L.mul a L.one = a
  add_zero : ∀ a, L.add a L.zero = a
  zero_add : ∀ a, L.add L.zero a = a
  sub_zero : ∀ a, L.sub a L.zero = a
  star_zero : L.star L.zero = L.zero
  star_one : L.star L.one = L.one

/-- The new unit of a doubled level. -/
def ell {R V : Type} (L : Level R V) : V × V := (L.zero, L.one)

/-- Multiplying by the new unit on the right keeps a value; on the left it conjugates it. -/
theorem swap_gap {R V : Type} (L : Level R V) (h : Unital L) (a : V) :
    (dbl L).mul (a, L.zero) (ell L) = (L.zero, a) ∧ (dbl L).mul (ell L) (a, L.zero) = (L.zero, L.star a) := by
  constructor <;>
  simp only [dbl, ell, h.zero_mul, h.mul_zero, h.one_mul, h.mul_one, h.add_zero, h.zero_add, h.sub_zero,
    h.star_zero]

/-- Grouping two values with the new unit one way gives ab, the other way ba. -/
theorem group_gap {R V : Type} (L : Level R V) (h : Unital L) (a b : V) :
    (dbl L).mul ((dbl L).mul (a, L.zero) (b, L.zero)) (ell L) = (L.zero, L.mul a b) ∧
    (dbl L).mul (a, L.zero) ((dbl L).mul (b, L.zero) (ell L)) = (L.zero, L.mul b a) := by
  constructor <;>
  simp only [dbl, ell, h.zero_mul, h.mul_zero, h.one_mul, h.mul_one, h.add_zero, h.zero_add, h.sub_zero,
    h.star_zero]

/-- A doubled level commutes only if the conjugate below is plain. -/
theorem commute_needs_plain_conjugate {R V : Type} (L : Level R V) (h : Unital L)
    (hc : ∀ x y, (dbl L).mul x y = (dbl L).mul y x) (a : V) : L.star a = a := by
  have e := hc (a, L.zero) (ell L)
  rw [(swap_gap L h a).1, (swap_gap L h a).2] at e
  exact (congrArg Prod.snd e).symm

/-- A doubled level groups only if the level below commutes. -/
theorem group_needs_commuting {R V : Type} (L : Level R V) (h : Unital L)
    (hg : ∀ x y z, (dbl L).mul ((dbl L).mul x y) z = (dbl L).mul x ((dbl L).mul y z)) (a b : V) :
    L.mul a b = L.mul b a := by
  have e := hg (a, L.zero) (b, L.zero) (ell L)
  rw [(group_gap L h a b).1, (group_gap L h a b).2] at e
  exact congrArg Prod.snd e

/-- Doubling keeps the zero and one rules. -/
theorem unital_dbl {R V : Type} (L : Level R V) (h : Unital L) : Unital (dbl L) where
  zero_mul a := by
    simp only [dbl, h.zero_mul, h.mul_zero, h.add_zero, h.sub_zero, h.star_zero]
  mul_zero a := by
    simp only [dbl, h.zero_mul, h.mul_zero, h.add_zero, h.sub_zero, h.star_zero]
  one_mul a := by
    simp only [dbl, h.zero_mul, h.mul_zero, h.one_mul, h.mul_one, h.add_zero, h.zero_add, h.sub_zero,
      h.star_zero]
  mul_one a := by
    simp only [dbl, h.zero_mul, h.mul_zero, h.one_mul, h.mul_one, h.add_zero, h.zero_add, h.sub_zero,
      h.star_zero, h.star_one]
  add_zero a := by simp only [dbl, h.add_zero]
  zero_add a := by simp only [dbl, h.zero_add]
  sub_zero a := by simp only [dbl, h.sub_zero]
  star_zero := by simp only [dbl, h.star_zero, h.sub_zero]
  star_one := by simp only [dbl, h.star_one, h.sub_zero]

/-! ## B. The ladder from fractions -/

/-- The bottom level: R itself, with a plain conjugate. -/
def base (R : Type) [CommRing R] : Level R R where
  add a b := a + b
  sub a b := a - b
  mul a b := a * b
  star a := a
  zero := 0
  one := 1
  smul k a := k * a

theorem unital_base (R : Type) [CommRing R] : Unital (base R) where
  zero_mul a := by simp only [base]; constructive_ring
  mul_zero a := by simp only [base]; constructive_ring
  one_mul a := by simp only [base]; constructive_ring
  mul_one a := by simp only [base]; constructive_ring
  add_zero a := by simp only [base]; constructive_ring
  zero_add a := by simp only [base]; constructive_ring
  sub_zero a := by simp only [base]; constructive_ring
  star_zero := by simp only [base]
  star_one := by simp only [base]

/-- Complex numbers, quaternions, octonions, sedenions: doubling four times. -/
def cx (R : Type) [CommRing R] := dbl (base R)
def qt (R : Type) [CommRing R] := dbl (cx R)
def oc (R : Type) [CommRing R] := dbl (qt R)
def se (R : Type) [CommRing R] := dbl (oc R)

/-- The other doubling: a new unit I that commutes with everything and squares to −1:
    (a, b)(c, d) = (ac − bd, ad + bc). -/
def tdbl {R V : Type} (L : Level R V) : Level R (V × V) where
  add x y := (L.add x.1 y.1, L.add x.2 y.2)
  sub x y := (L.sub x.1 y.1, L.sub x.2 y.2)
  mul x y := (L.sub (L.mul x.1 y.1) (L.mul x.2 y.2), L.add (L.mul x.1 y.2) (L.mul x.2 y.1))
  star x := (L.star x.1, L.star x.2)
  zero := (L.zero, L.zero)
  one := (L.one, L.zero)
  smul k x := (L.smul k x.1, L.smul k x.2)

/-- The biquaternions: the quaternions with a central I. -/
def bq (R : Type) [CommRing R] := tdbl (qt R)

/-- Unfold a level to its parts and check each one with the repo's own ring prover (no choice). It handles every
    level up to the sedenions; until Dec 22, 2026 the largest identities (the sedenions, the octonion sizes, the
    operation's grouping gap and the Jordan identity on octonions) used `grind` instead, because the prover's normal
    forms outgrew memory there before it kept its monomials in order. -/
macro "cparts" : tactic =>
  `(tactic| (simp only [Doubling.cx, Doubling.qt, Doubling.oc, Doubling.se, Doubling.bq, Doubling.tdbl,
      Doubling.dbl, Doubling.base, Doubling.circ_eq_add_add_smul_mul, Prod.mk.injEq]
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))

variable {R : Type} [CommRing R]

theorem cx_comm (x y : R × R) : (cx R).mul x y = (cx R).mul y x := by cparts

theorem cx_assoc (x y z : R × R) : (cx R).mul ((cx R).mul x y) z = (cx R).mul x ((cx R).mul y z) := by cparts

theorem qt_assoc (x y z : (R × R) × (R × R)) :
    (qt R).mul ((qt R).mul x y) z = (qt R).mul x ((qt R).mul y z) := by cparts

/-- The quaternion units i and j, in whole numbers. -/
def qi : (Int × Int) × (Int × Int) := ((0, 1), (0, 0))
def qj : (Int × Int) × (Int × Int) := ((0, 0), (1, 0))

theorem qt_not_comm : (qt Int).mul qi qj ≠ (qt Int).mul qj qi := by decide

theorem cx_star_not_plain : (cx Int).star (0, 1) ≠ (0, 1) := by decide

/-- Step A explains it: complex numbers have a conjugate that isn't plain, so their double can't commute. -/
theorem qt_not_comm' : ¬ ∀ x y : (Int × Int) × (Int × Int), (qt Int).mul x y = (qt Int).mul y x := by
  intro hc
  exact cx_star_not_plain (commute_needs_plain_conjugate (cx Int) (unital_dbl _ (unital_base Int)) hc (0, 1))

theorem oc_alt_left (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).mul ((oc R).mul x x) y = (oc R).mul x ((oc R).mul x y) := by cparts

theorem oc_alt_right (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).mul ((oc R).mul y x) x = (oc R).mul y ((oc R).mul x x) := by cparts

theorem oc_flexible (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).mul ((oc R).mul x y) x = (oc R).mul x ((oc R).mul y x) := by cparts

/-- The octonion units e1, e2, e4, in whole numbers. -/
def oe1 : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := (((0, 1), (0, 0)), ((0, 0), (0, 0)))
def oe2 : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := (((0, 0), (1, 0)), ((0, 0), (0, 0)))
def oe4 : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := (((0, 0), (0, 0)), ((1, 0), (0, 0)))
def oe0 : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := (((0, 0), (0, 0)), ((0, 0), (0, 0)))
def oe15 : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := (((0, 0), (0, 0)), ((0, 0), (0, -1)))

theorem oc_not_assoc : (oc Int).mul ((oc Int).mul oe1 oe2) oe4 ≠ (oc Int).mul oe1 ((oc Int).mul oe2 oe4) := by
  decide

/-- Step A explains it: quaternions don't commute, so their double can't group. -/
theorem oc_not_assoc' : ¬ ∀ x y z : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)),
    (oc Int).mul ((oc Int).mul x y) z = (oc Int).mul x ((oc Int).mul y z) := by
  intro hg
  exact qt_not_comm (group_needs_commuting (qt Int) (unital_dbl _ (unital_dbl _ (unital_base Int))) hg qi qj)

/-- The size of an octonion: the sum of the squares of its eight parts. -/
def onorm (x : ((R × R) × (R × R)) × ((R × R) × (R × R))) : R :=
  x.1.1.1 * x.1.1.1 + x.1.1.2 * x.1.1.2 + x.1.2.1 * x.1.2.1 + x.1.2.2 * x.1.2.2 +
  x.2.1.1 * x.2.1.1 + x.2.1.2 * x.2.1.2 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2

set_option maxHeartbeats 4000000 in
/-- Octonion sizes multiply (Degen's eight-square identity). -/
theorem oc_sizes_multiply (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    onorm ((oc R).mul x y) = onorm x * onorm y := by
  simp only [onorm, oc, qt, cx, dbl, base]
  constructive_ring

/-- A sedenion with two octonion halves: e1 + e10, and e4. -/
def sx := (oe1, oe2)
def sy := (oe4, oe0)

theorem se_not_alt : (se Int).mul ((se Int).mul sx sx) sy ≠ (se Int).mul sx ((se Int).mul sx sy) := by decide

/-- Two sedenions that aren't zero multiply to zero: (e1 + e10)(e4 − e15) = 0. -/
theorem se_zero_divisor : (se Int).mul sx (oe4, oe15) = (se Int).zero := by decide

abbrev Sed (R : Type) := (((R × R) × (R × R)) × ((R × R) × (R × R))) ×
  (((R × R) × (R × R)) × ((R × R) × (R × R)))

set_option maxHeartbeats 8000000 in
/-- Sedenions still group a value with itself: they are flexible, so powers are well defined. -/
theorem se_flexible (x y : Sed R) : (se R).mul ((se R).mul x y) x = (se R).mul x ((se R).mul y x) := by cparts

/-- The dot product of two sedenions, part by part. -/
def sdot (x y : Sed R) : R :=
  x.1.1.1.1 * y.1.1.1.1 + x.1.1.1.2 * y.1.1.1.2 + x.1.1.2.1 * y.1.1.2.1 + x.1.1.2.2 * y.1.1.2.2 +
  x.1.2.1.1 * y.1.2.1.1 + x.1.2.1.2 * y.1.2.1.2 + x.1.2.2.1 * y.1.2.2.1 + x.1.2.2.2 * y.1.2.2.2 +
  x.2.1.1.1 * y.2.1.1.1 + x.2.1.1.2 * y.2.1.1.2 + x.2.1.2.1 * y.2.1.2.1 + x.2.1.2.2 * y.2.1.2.2 +
  x.2.2.1.1 * y.2.2.1.1 + x.2.2.1.2 * y.2.2.1.2 + x.2.2.2.1 * y.2.2.2.1 + x.2.2.2.2 * y.2.2.2.2

set_option maxHeartbeats 8000000 in
/-- ⟨v, Xv⟩ = (real part of X)·|v|²: the imaginary part of X only turns v. -/
theorem se_dot_real (X v : Sed R) : sdot v ((se R).mul X v) = X.1.1.1.1 * sdot v v := by
  simp only [sdot, se, oc, qt, cx, dbl, base]
  constructive_ring

/-- So if X times a nonzero v is zero, the real part of X is zero (over fractions |v|² is a sum of squares,
    zero only for v = 0): sedenion zero divisors are pure imaginary. -/
theorem se_zero_divisor_imaginary (X v : Sed R) (h : (se R).mul X v = (se R).zero) :
    X.1.1.1.1 * sdot v v = 0 := by
  have e := se_dot_real X v
  rw [h] at e
  rw [← e]
  simp only [sdot, se, oc, qt, cx, dbl, base]
  constructive_ring

/-- Through the lift, a zero divisor is two values off the wall whose operation lands on the wall −1/k:
    with k = 1, (−1 + e1 + e10) ∘ (−1 + e4 − e15) = −1. -/
theorem se_circ_hits_wall :
    circ (se Int) 1 ((((((-1, 1), (0, 0)), ((0, 0), (0, 0)))), oe2))
      ((((((-1, 0), (0, 0)), ((1, 0), (0, 0)))), oe15)) = (se Int).smul (-1) (se Int).one := by
  decide

/-! ## C. The operation on octonions -/

theorem oc_lift (k : R) (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).add (oc R).one ((oc R).smul k (circ (oc R) k x y)) =
      (oc R).mul ((oc R).add (oc R).one ((oc R).smul k x)) ((oc R).add (oc R).one ((oc R).smul k y)) := by
  cparts

/-- The operation's grouping gap is k² times the product's. -/
theorem oc_circ_gap (k : R) (x y z : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).sub (circ (oc R) k (circ (oc R) k x y) z) (circ (oc R) k x (circ (oc R) k y z)) =
      (oc R).smul (k * k) ((oc R).sub ((oc R).mul ((oc R).mul x y) z) ((oc R).mul x ((oc R).mul y z))) := by
  cparts

theorem oc_circ_alt_left (k : R) (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    circ (oc R) k (circ (oc R) k x x) y = circ (oc R) k x (circ (oc R) k x y) := by cparts

theorem oc_circ_alt_right (k : R) (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    circ (oc R) k (circ (oc R) k y x) x = circ (oc R) k y (circ (oc R) k x x) := by cparts

theorem oc_circ_not_grouped :
    circ (oc Int) 1 (circ (oc Int) 1 oe1 oe2) oe4 ≠ circ (oc Int) 1 oe1 (circ (oc Int) 1 oe2 oe4) := by
  decide

theorem se_circ_not_alt : circ (se Int) 1 (circ (se Int) 1 sx sx) sy ≠ circ (se Int) 1 sx (circ (se Int) 1 sx sy) := by
  decide

/-! ## D. The biquaternions: the other doubling -/

theorem bq_groups (x y z : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (bq R).mul ((bq R).mul x y) z = (bq R).mul x ((bq R).mul y z) := by cparts

theorem bq_circ_groups (k : R) (x y z : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    circ (bq R) k (circ (bq R) k x y) z = circ (bq R) k x (circ (bq R) k y z) := by cparts

/-- The central unit I = (0, 1) of the biquaternions. -/
def bI : ((R × R) × (R × R)) × ((R × R) × (R × R)) := (((0, 0), (0, 0)), ((1, 0), (0, 0)))

theorem bq_unit (x : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (bq R).mul bI x = (bq R).mul x bI ∧ (bq R).mul bI bI = (bq R).smul (-1) (bq R).one := by
  simp only [bI]; cparts

/-- (1 + I·i)(1 − I·i) = 0: the biquaternions have zero divisors, so sizes stop multiplying. -/
theorem bq_zero_divisor :
    (bq Int).mul (((1, 0), (0, 0)), qi) (((1, 0), (0, 0)), ((0, -1), (0, 0))) = (bq Int).zero := by decide

/-! ## E. Jordan: the operation made symmetric -/

/-- Twice the Jordan product, xy + yx (kept doubled so no halves are needed). -/
def jd {V : Type} (L : Level R V) (x y : V) : V := L.add (L.mul x y) (L.mul y x)

/-- The operation made symmetric: x ∘ y + y ∘ x = 2x + 2y + k(xy + yx). Through the lift it is the Jordan
    product: 2 + k(x ∘ y + y ∘ x) = (1 + kx)(1 + ky) + (1 + ky)(1 + kx). -/
theorem oc_jordan_lift (k : R) (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    (oc R).add ((oc R).add (oc R).one (oc R).one)
        ((oc R).smul k ((oc R).add (circ (oc R) k x y) (circ (oc R) k y x))) =
      jd (oc R) ((oc R).add (oc R).one ((oc R).smul k x)) ((oc R).add (oc R).one ((oc R).smul k y)) := by
  simp only [jd]; cparts

set_option maxHeartbeats 4000000 in
/-- The Jordan identity for octonions: (x•y)•(x•x) = x•(y•(x•x)). -/
theorem oc_jordan (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    jd (oc R) (jd (oc R) x y) (jd (oc R) x x) = jd (oc R) x (jd (oc R) y (jd (oc R) x x)) := by
  simp only [jd]; cparts

/-- A Jordan product need not group, even for quaternions: (i•i)•j = −4j but i•(i•j) = 0. -/
theorem qt_jordan_not_grouped : jd (qt Int) (jd (qt Int) qi qi) qj ≠ jd (qt Int) qi (jd (qt Int) qi qj) := by
  decide

/-- The same statements hold over fractions, the numbers the axioms use. -/
theorem oc_alt_fractions (x y : ((Moves.Fraction × Moves.Fraction) × (Moves.Fraction × Moves.Fraction)) × ((Moves.Fraction × Moves.Fraction) × (Moves.Fraction × Moves.Fraction))) :
    (oc Moves.Fraction).mul ((oc Moves.Fraction).mul x x) y = (oc Moves.Fraction).mul x ((oc Moves.Fraction).mul x y) := oc_alt_left x y

end Doubling

/-! ## F. In the join -/

namespace NumberJobs

open FlipsOnPairs hiding mt flip
open CircleOp.ComplexNumber (conjugate)

/-- The biquaternions in the join: the quarter turn of space commutes with the quaternion units and squares
    to −1, so the quaternions and it make the biquaternions. -/
theorem biquaternions_in_join (x : Pair) :
    spaceI (qi x) = qi (spaceI x) ∧ spaceI (qj x) = qj (spaceI x) ∧ spaceI (qk x) = qk (spaceI x) ∧
    spaceI (spaceI x) = psc (-1) x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [spaceI, qi, qj, qk, s1, s2, s3, psc, Z.flip, conjugate] <;> ext <;> simp <;> constructive_arith

/-- A bivector: a plane of turning, c1 qi + c2 qj + c3 qk. -/
def bv (c1 c2 c3 : Moves.Fraction) (x : Pair) : Pair := psc c1 (qi x) + psc c2 (qj x) + psc c3 (qk x)

/-- A vector times a vector: the dot product (a number) plus the wedge (a plane of turning). -/
theorem vector_product (a1 a2 a3 b1 b2 b3 : Moves.Fraction) (x : Pair) :
    sp a1 a2 a3 (sp b1 b2 b3 x) =
      psc (a1 * b1 + a2 * b2 + a3 * b3) x + psc (-1) (bv (a2 * b3 - a3 * b2) (a3 * b1 - a1 * b3) (a1 * b2 - a2 * b1) x) := by
  simp only [sp, bv, qi, qj, qk, s1, s2, s3, psc, Z.flip, conjugate]; ext <;> simp <;> constructive_arith

/-- The symmetric part is twice the dot product. -/
theorem dot_part (a1 a2 a3 b1 b2 b3 : Moves.Fraction) (x : Pair) :
    sp a1 a2 a3 (sp b1 b2 b3 x) + sp b1 b2 b3 (sp a1 a2 a3 x) = psc (2 * (a1 * b1 + a2 * b2 + a3 * b3)) x := by
  simp only [sp, psc, s1, s2, s3, Z.flip, conjugate]; ext <;> simp <;> constructive_arith

/-- Swapping the order flips the wedge: ab = ba − 2(a ∧ b). -/
theorem wedge_part (a1 a2 a3 b1 b2 b3 : Moves.Fraction) (x : Pair) :
    sp a1 a2 a3 (sp b1 b2 b3 x) =
      sp b1 b2 b3 (sp a1 a2 a3 x) + psc (-2) (bv (a2 * b3 - a3 * b2) (a3 * b1 - a1 * b3) (a1 * b2 - a2 * b1) x) := by
  simp only [sp, bv, qi, qj, qk, s1, s2, s3, psc, Z.flip, conjugate]; ext <;> simp <;> constructive_arith

/-- The operation on two vectors: a ∘ₖ b acting on x. -/
def vcirc (k a1 a2 a3 b1 b2 b3 : Moves.Fraction) : Pair → Pair :=
  @CircleOp.composeWithCrossTerm (Pair → Pair) ⟨fun f g x => f x + g x⟩ (fun f g x => psc k (f (g x))) (sp a1 a2 a3) (sp b1 b2 b3)

/-- The operation on two vectors' actions, at a pair. -/
theorem vcirc_eq_add_add_psc (k a1 a2 a3 b1 b2 b3 : Moves.Fraction) (x : Pair) :
    vcirc k a1 a2 a3 b1 b2 b3 x = sp a1 a2 a3 x + sp b1 b2 b3 x + psc k (sp a1 a2 a3 (sp b1 b2 b3 x)) := rfl

/-- The operation on vectors: a + b + k(a·b) − k(a ∧ b). -/
theorem vector_circ (k a1 a2 a3 b1 b2 b3 : Moves.Fraction) (x : Pair) :
    vcirc k a1 a2 a3 b1 b2 b3 x =
      sp a1 a2 a3 x + sp b1 b2 b3 x + psc (k * (a1 * b1 + a2 * b2 + a3 * b3)) x +
        psc (-k) (bv (a2 * b3 - a3 * b2) (a3 * b1 - a1 * b3) (a1 * b2 - a2 * b1) x) := by
  simp only [vcirc_eq_add_add_psc, sp, bv, qi, qj, qk, s1, s2, s3, psc, Z.flip, conjugate]; ext <;> simp <;> constructive_arith

end NumberJobs
