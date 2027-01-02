import FusedAlgebra.Topics.Lean_0_4_4_2__Doubling
import FusedAlgebra.Topics.Lean_1_4_3__CornerWeights
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.4.4.4 The monopole test: grouping gaps as magnetic charge, on octonions and on 3-, 5-, 6- and 7-part tables
  ===========================================================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_4__monopole/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Over any commutative ring R (so over fractions).

  The questions (Dec 8, 2026): could triple numbers model a magnetic monopole? A 3-part number is proved not to work fully,
  but does it need to, and do octonions do better? Both are tested here, with the hairy ball theorem as a guide, and with
  5, 6 and 7 parts.

  Near a magnetic charge, translations fail to group by a phase set by the charge enclosed (Jackiw 1985); for
  a uniform charge density the failure is (charge density) × (volume of the tetrahedron the three steps span).

  What this file shows:
    A. Octonions (`Doubling.oc`): on the 3-plane span(e1, e2, e4) the grouping gap is det(a, b, c) times one
       fixed octonion Q = 2 e7 (`oc_volume_rule`), which lies outside the plane. The quaternion plane
       span(e1, e2, e3) has no gap (`oc_quaternion_plane_uncharged`). The commutator's Jacobi gap on the plane is
       12 det e7 = 6 × the grouping gap (`oc_jacobi_plane`). The three rotations of the plane extend to octonion
       symmetries (derivations, `rot12_der`, `rot14_der`, `rot24_der`) that map the plane to itself
       (`rot12_plane`, ...) and fix Q (`rot12_fixes_charge`, ...): the charge is rotation-invariant.
       The operation's commutator is k times the table's (`oc_circ_comm`); its grouping gap is k² times the
       table's (`Doubling.oc_circ_gap`).
    B. A hand-made 3-part table x*y = M(x × y), M = 1 + [e3]×: its Jacobi gap is det(x, y, z) × (0, 0, −8)
       (`t3_volume_rule`), also through the operation, times k² (`t3_circ_volume_rule`); the plain cross
       product has none (`cross_jacobi`). The table's charge sits inside space: turning about e3 is a symmetry
       (`t3_rot_e3`) but turning about e1 is not (`t3_not_rot_e1`), and the field x ↦ Q × x vanishes exactly on
       the axis (`bald_spot`): the hairy ball's bald spots.
    C. 5 and 6 parts inside the split octonions (Zorn's vector matrices): both have a unit, group two at a time
       (`p5_alt_left`, `p5_alt_right`, `p6_alt_left`, `p6_alt_right`), do not group (`p5_not_assoc`,
       `p6_not_assoc`), keep a size that multiplies (`p5_size`, `p6_size`) and have zero divisors (`p5_zero_div`,
       `p6_zero_div`).
    D. Spheres from grains: octonion slopes of size 1 compose to slopes of size 1 (`oc_shell_closed`), so the
       shell |1 + k a| = 1 is closed under the operation. Losing a dimension: the Hopf reading h(q) = q i q̄
       forgets a turn about i, h(qc) = |c|² h(q) (`hopf_forgets_turn`).

  Known vs new: octonions, G2 and the associator identities are classical (Cayley, Cartan; Harvey and Lawson
  1982); Jackiw (1985) found the 3-cocycle of magnetic translations; octonion models of magnetic charge go back
  to Günaydin and Zumino (1985) and later Günaydin, Lüst and Malek (2016); the hairy ball theorem is Poincaré and
  Brouwer; division sizes 1, 2, 4, 8 are Bott, Milnor and Kervaire (1958), spheres with a unit multiplication
  S⁰, S¹, S³, S⁷ are Adams (1960); the sextonions are Westbury (2006) and Landsberg and Manivel. Ours: reading the
  operation's grouping gap (k² × the table's) as a charge density, the 3-part bald spot, and the 5-part table
  (novelty unsure).
-/

namespace Monopole

open Lean.Grind Doubling

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {R : Type} [CommRing R]

abbrev O8 (R : Type) := ((R × R) × (R × R)) × ((R × R) × (R × R))

/-! ## A. Octonions -/

/-- The grouping gap (associator) on octonions. -/
def ocA (x y z : O8 R) : O8 R :=
  (oc R).sub ((oc R).mul ((oc R).mul x y) z) ((oc R).mul x ((oc R).mul y z))

/-- The commutator on octonions. -/
def ocC (x y : O8 R) : O8 R := (oc R).sub ((oc R).mul x y) ((oc R).mul y x)

/-- The commutator's Jacobi gap. -/
def ocJ (x y z : O8 R) : O8 R :=
  (oc R).add ((oc R).add (ocC (ocC x y) z) (ocC (ocC y z) x)) (ocC (ocC z x) y)

/-- A point of the 3-plane span(e1, e2, e4). -/
def ocv (a1 a2 a4 : R) : O8 R := (((0, a1), (a2, 0)), ((a4, 0), (0, 0)))

/-- A point of the quaternion plane span(e1, e2, e3), e3 = e1 e2. -/
def ocq (a1 a2 a3 : R) : O8 R := (((0, a1), (a2, a3)), ((0, 0), (0, 0)))

-- The determinant of three columns, `det3`, is page 1.4.3's (`CornerWeights.det3`), one definition for the repo.
export CornerWeights (det3)

/-- The charge direction: a multiple of e7. -/
def e7 (t : R) : O8 R := (((0, 0), (0, 0)), ((0, 0), (0, t)))

macro "mparts" : tactic =>
  `(tactic| (simp only [Monopole.ocA, Monopole.ocC, Monopole.ocJ, Monopole.ocv, Monopole.ocq, CornerWeights.det3,
      Monopole.e7, Doubling.cx, Doubling.qt, Doubling.oc, Doubling.dbl, Doubling.base, Doubling.circ_eq_add_add_smul_mul,
      Prod.mk.injEq]
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))

set_option maxHeartbeats 4000000 in
/-- The volume rule: on span(e1, e2, e4) the grouping gap is det(a, b, c) times Q = 2 e7. -/
theorem oc_volume_rule (a1 a2 a4 b1 b2 b4 c1 c2 c4 : R) :
    ocA (ocv a1 a2 a4) (ocv b1 b2 b4) (ocv c1 c2 c4) = e7 (2 * det3 a1 a2 a4 b1 b2 b4 c1 c2 c4) := by
  mparts

set_option maxHeartbeats 4000000 in
/-- The quaternion plane carries no charge. -/
theorem oc_quaternion_plane_uncharged (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) :
    ocA (ocq a1 a2 a3) (ocq b1 b2 b3) (ocq c1 c2 c3) = (((0, 0), (0, 0)), ((0, 0), (0, 0))) := by
  mparts

set_option maxHeartbeats 8000000 in
/-- The commutator's Jacobi gap on the plane: 12 det e7, six times the grouping gap. -/
theorem oc_jacobi_plane (a1 a2 a4 b1 b2 b4 c1 c2 c4 : R) :
    ocJ (ocv a1 a2 a4) (ocv b1 b2 b4) (ocv c1 c2 c4) = e7 (12 * det3 a1 a2 a4 b1 b2 b4 c1 c2 c4) := by
  mparts

/-- The operation's commutator is k times the table's. -/
theorem oc_circ_comm (k : R) (x y : O8 R) :
    (oc R).sub (circ (oc R) k x y) (circ (oc R) k y x) = (oc R).smul k (ocC x y) := by
  mparts

/-- Turning the plane from e1 toward e2, extended to the octonions. -/
def rot12 (x : O8 R) : O8 R := (((0, -x.1.2.1), (x.1.1.2, 0)), ((0, -x.2.2.1), (x.2.1.2, 0)))
/-- Turning the plane from e1 toward e4. -/
def rot14 (x : O8 R) : O8 R := (((0, -x.2.1.1), (0, x.2.2.1)), ((x.1.1.2, 0), (-x.1.2.2, 0)))
/-- Turning the plane from e2 toward e4. -/
def rot24 (x : O8 R) : O8 R := (((0, 0), (-x.2.1.1, -x.2.1.2)), ((x.1.2.1, x.1.2.2), (0, 0)))

macro "rparts" : tactic =>
  `(tactic| (simp only [Monopole.rot12, Monopole.rot14, Monopole.rot24, Monopole.ocv, Monopole.e7,
      Doubling.cx, Doubling.qt, Doubling.oc, Doubling.dbl, Doubling.base, Prod.mk.injEq]
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))

set_option maxHeartbeats 4000000 in
theorem rot12_der (x y : O8 R) :
    rot12 ((oc R).mul x y) = (oc R).add ((oc R).mul (rot12 x) y) ((oc R).mul x (rot12 y)) := by rparts
set_option maxHeartbeats 4000000 in
theorem rot14_der (x y : O8 R) :
    rot14 ((oc R).mul x y) = (oc R).add ((oc R).mul (rot14 x) y) ((oc R).mul x (rot14 y)) := by rparts
set_option maxHeartbeats 4000000 in
theorem rot24_der (x y : O8 R) :
    rot24 ((oc R).mul x y) = (oc R).add ((oc R).mul (rot24 x) y) ((oc R).mul x (rot24 y)) := by rparts

theorem rot12_plane (a1 a2 a4 : R) : rot12 (ocv a1 a2 a4) = ocv (-a2) a1 0 := by rparts
theorem rot14_plane (a1 a2 a4 : R) : rot14 (ocv a1 a2 a4) = ocv (-a4) 0 a1 := by rparts
theorem rot24_plane (a1 a2 a4 : R) : rot24 (ocv a1 a2 a4) = ocv 0 (-a4) a2 := by rparts

theorem rot12_fixes_charge (t : R) : rot12 (e7 t) = e7 0 := by rparts
theorem rot14_fixes_charge (t : R) : rot14 (e7 t) = e7 0 := by rparts
theorem rot24_fixes_charge (t : R) : rot24 (e7 t) = e7 0 := by rparts

/-! ## B. A 3-part table -/

abbrev V3 (R : Type) := R × R × R

def cross3 (x y : V3 R) : V3 R :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2, x.1 * y.2.1 - x.2.1 * y.1)
def add3 (x y : V3 R) : V3 R := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def sub3 (x y : V3 R) : V3 R := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

/-- The hand-made table: x*y = M(x × y) with M = 1 + [e3]×, so M w = (w1 − w2, w1 + w2, w3). -/
def t3 (x y : V3 R) : V3 R :=
  let w := cross3 x y
  (w.1 - w.2.1, w.1 + w.2.1, w.2.2)

/-- The Jacobi gap of a table's commutator. -/
def jac3 (m : V3 R → V3 R → V3 R) (x y z : V3 R) : V3 R :=
  let c := fun u v => sub3 (m u v) (m v u)
  add3 (add3 (c (c x y) z) (c (c y z) x)) (c (c z x) y)

/-- The operation on a 3-part table. -/
def circ3 (m : V3 R → V3 R → V3 R) (k : R) : V3 R → V3 R → V3 R :=
  @CircleOp.composeWithCrossTerm _ ⟨add3⟩ fun x y => (k * (m x y).1, k * (m x y).2.1, k * (m x y).2.2)

/-- The operation on a 3-part table, part by part. -/
theorem circ3_eq_mk (m : V3 R → V3 R → V3 R) (k : R) (x y : V3 R) :
    circ3 m k x y = (x.1 + y.1 + k * (m x y).1, x.2.1 + y.2.1 + k * (m x y).2.1, x.2.2 + y.2.2 + k * (m x y).2.2) := rfl

macro "tparts" : tactic =>
  `(tactic| (simp only [Monopole.cross3, Monopole.add3, Monopole.sub3, Monopole.t3, Monopole.jac3,
      Monopole.circ3_eq_mk, CornerWeights.det3, Prod.mk.injEq]
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))

set_option maxHeartbeats 4000000 in
/-- The 3-part volume rule: the Jacobi gap is det(x, y, z) times Q_J = (0, 0, −8). -/
theorem t3_volume_rule (x y z : V3 R) :
    jac3 t3 x y z = (0, 0, -8 * det3 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2) := by
  tparts

set_option maxHeartbeats 8000000 in
/-- Through the operation the 3-part charge is scaled by k². -/
theorem t3_circ_volume_rule (k : R) (x y z : V3 R) :
    jac3 (circ3 t3 k) x y z = (0, 0, -8 * (k * k) * det3 x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2) := by
  tparts

set_option maxHeartbeats 4000000 in
/-- The plain cross product has no charge (it is a Lie bracket). -/
theorem cross_jacobi (x y z : V3 R) : jac3 cross3 x y z = (0, 0, 0) := by tparts

/-- Turning about e3. -/
def rotE3 (x : V3 R) : V3 R := (-x.2.1, x.1, 0)
/-- Turning about e1. -/
def rotE1 (x : V3 R) : V3 R := (0, -x.2.2, x.2.1)

/-- Turning about the charge's own axis is a symmetry of the table. -/
theorem t3_rot_e3 (x y : V3 R) : rotE3 (t3 x y) = add3 (t3 (rotE3 x) y) (t3 x (rotE3 y)) := by
  simp only [rotE3]; tparts

/-- Turning about e1 is not: the table picks out a direction in space. -/
theorem t3_not_rot_e1 :
    rotE1 (t3 ((1, 0, 0) : V3 Int) (0, 1, 0)) ≠ add3 (t3 (rotE1 (1, 0, 0)) (0, 1, 0)) (t3 (1, 0, 0) (rotE1 (0, 1, 0))) := by
  decide

/-- The bald spot: the field x ↦ Q_J × x with Q_J = (0, 0, −8) vanishes exactly on the axis. -/
theorem bald_spot (x : V3 Int) : cross3 (0, 0, -8) x = (0, 0, 0) ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [cross3, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2, _⟩
    exact ⟨Int.le_antisymm (by constructive_linarith) (by constructive_linarith),
      Int.le_antisymm (by constructive_linarith) (by constructive_linarith)⟩
  · intro ⟨h1, h2⟩
    subst h1; subst h2
    exact ⟨by constructive_ring, by constructive_ring, by constructive_ring⟩

/-! ## C. 5 and 6 parts inside the split octonions -/

abbrev V5 (R : Type) := R × R × R × R × R
abbrev V6 (R : Type) := R × R × R × R × R × R

/-- 5 parts (a, u1, u2, v3, b) of Zorn's vector matrices. -/
def p5 (x y : V5 R) : V5 R :=
  (x.1 * y.1, x.1 * y.2.1 + y.2.2.2.2 * x.2.1, x.1 * y.2.2.1 + y.2.2.2.2 * x.2.2.1,
   y.1 * x.2.2.2.1 + x.2.2.2.2 * y.2.2.2.1 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1, x.2.2.2.2 * y.2.2.2.2)

/-- 6 parts (a, u1, u2, v1, v3, b): the sextonions. -/
def p6 (x y : V6 R) : V6 R :=
  (x.1 * y.1 + x.2.1 * y.2.2.2.1,
   x.1 * y.2.1 + y.2.2.2.2.2 * x.2.1,
   x.1 * y.2.2.1 + y.2.2.2.2.2 * x.2.2.1 - x.2.2.2.2.1 * y.2.2.2.1 + x.2.2.2.1 * y.2.2.2.2.1,
   y.1 * x.2.2.2.1 + x.2.2.2.2.2 * y.2.2.2.1,
   y.1 * x.2.2.2.2.1 + x.2.2.2.2.2 * y.2.2.2.2.1 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1,
   x.2.2.2.2.2 * y.2.2.2.2.2 + x.2.2.2.1 * y.2.1)

def n5 (x : V5 R) : R := x.1 * x.2.2.2.2
def n6 (x : V6 R) : R := x.1 * x.2.2.2.2.2 - x.2.1 * x.2.2.2.1

macro "zparts" : tactic =>
  `(tactic| (simp only [Monopole.p5, Monopole.p6, Monopole.n5, Monopole.n6, Prod.mk.injEq]
             repeat' apply And.intro
             all_goals (first | trivial | constructive_ring)))

theorem p5_unit (x : V5 R) : p5 (1, 0, 0, 0, 1) x = x ∧ p5 x (1, 0, 0, 0, 1) = x := by
  obtain ⟨a, u1, u2, v3, b⟩ := x; constructor <;> zparts
theorem p6_unit (x : V6 R) : p6 (1, 0, 0, 0, 0, 1) x = x ∧ p6 x (1, 0, 0, 0, 0, 1) = x := by
  obtain ⟨a, u1, u2, v1, v3, b⟩ := x; constructor <;> zparts

theorem p5_alt_left (x y : V5 R) : p5 (p5 x x) y = p5 x (p5 x y) := by
  obtain ⟨a, u1, u2, v3, b⟩ := x; obtain ⟨c, s1, s2, t3, d⟩ := y; zparts
theorem p5_alt_right (x y : V5 R) : p5 (p5 y x) x = p5 y (p5 x x) := by
  obtain ⟨a, u1, u2, v3, b⟩ := x; obtain ⟨c, s1, s2, t3, d⟩ := y; zparts
theorem p6_alt_left (x y : V6 R) : p6 (p6 x x) y = p6 x (p6 x y) := by
  obtain ⟨a, u1, u2, v1, v3, b⟩ := x; obtain ⟨c, s1, s2, t1, t3, d⟩ := y; zparts
theorem p6_alt_right (x y : V6 R) : p6 (p6 y x) x = p6 y (p6 x x) := by
  obtain ⟨a, u1, u2, v1, v3, b⟩ := x; obtain ⟨c, s1, s2, t1, t3, d⟩ := y; zparts

theorem p5_not_assoc :
    p5 (p5 ((1, 0, 0, 0, -1) : V5 Int) (0, 1, 0, 0, 0)) (0, 0, 1, 0, 0) ≠
      p5 (1, 0, 0, 0, -1) (p5 (0, 1, 0, 0, 0) (0, 0, 1, 0, 0)) := by decide
theorem p6_not_assoc :
    p6 (p6 ((1, 0, 0, 0, 0, -1) : V6 Int) (0, 1, 0, 0, 0, 0)) (0, 0, 1, 0, 0, 0) ≠
      p6 (1, 0, 0, 0, 0, -1) (p6 (0, 1, 0, 0, 0, 0) (0, 0, 1, 0, 0, 0)) := by decide

theorem p5_size (x y : V5 R) : n5 (p5 x y) = n5 x * n5 y := by
  obtain ⟨a, u1, u2, v3, b⟩ := x; obtain ⟨c, s1, s2, t3, d⟩ := y; zparts
theorem p6_size (x y : V6 R) : n6 (p6 x y) = n6 x * n6 y := by
  obtain ⟨a, u1, u2, v1, v3, b⟩ := x; obtain ⟨c, s1, s2, t1, t3, d⟩ := y; zparts

theorem p5_zero_div : p5 ((1, 0, 0, 0, 0) : V5 Int) (0, 0, 0, 0, 1) = (0, 0, 0, 0, 0) := by decide
theorem p6_zero_div : p6 ((1, 0, 0, 0, 0, 0) : V6 Int) (0, 0, 0, 0, 0, 1) = (0, 0, 0, 0, 0, 0) := by decide

/-! ## D. Spheres from grains, and the Hopf reading -/

/-- Octonion slopes of size 1 compose, through the operation, to a slope of size 1. -/
theorem oc_shell_closed (k : R) (x y : O8 R)
    (hx : onorm ((oc R).add (oc R).one ((oc R).smul k x)) = 1)
    (hy : onorm ((oc R).add (oc R).one ((oc R).smul k y)) = 1) :
    onorm ((oc R).add (oc R).one ((oc R).smul k (circ (oc R) k x y))) = 1 := by
  rw [oc_lift, oc_sizes_multiply, hx, hy]
  all_goals constructive_ring

/-- The Hopf reading of a quaternion: h(q) = q i q̄. -/
def hopf (q : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (qt R).mul ((qt R).mul q ((0, 1), (0, 0))) ((qt R).star q)

set_option maxHeartbeats 4000000 in
/-- The Hopf reading forgets a turn about i: h(q c) = |c|² h(q) for c = c0 + c1 i. -/
theorem hopf_forgets_turn (q : (R × R) × (R × R)) (c0 c1 : R) :
    hopf ((qt R).mul q ((c0, c1), (0, 0))) = (qt R).smul (c0 * c0 + c1 * c1) (hopf q) := by
  simp only [hopf, Doubling.cx, Doubling.qt, Doubling.dbl, Doubling.base, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals constructive_ring

end Monopole
