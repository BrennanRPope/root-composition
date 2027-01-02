/-
  0.4.4.1 What each number system is for, and how the problem picks one
  ======================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md, checks.py and
  figures.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `constructive_ring` does the ring arithmetic without choice,
  `decide` the integer octonion witness.

  The question behind this page: what is each number system good for? Picking the right number system is meant
  to fall out of doing the work, as part of the main workflow, and the number systems are treated as core.

  What is proved here:

    A. The move picks the plane system. Take any move u whose square is a mix of itself and a number,
       u·u = p·u + q, and keep the plane of values x + y·u. Then v = 2u − p squares to the number
       Δ = p² + 4q (`move_square`), and the sign of Δ alone says which system the plane is:
         Δ < 0: no value but 0 divides 0, sizes multiply: the complex plane (`move_complex`);
         Δ = 0: v is a nonzero value that squares to 0: the dual plane (`move_dual`);
         Δ = t², t ≠ 0: two nonzero values multiply to 0: the split plane (`move_split`).
       On every plane the operation groups and is order-free (`plane_assoc`, `plane_comm`).
       Δ is the discriminant that already splits the two-dial plane along k² = 4d (C07).

    B. One home holds them all: the four-part join already built from the operation's turns and
       their undo (4.4.20.1, findings 15 to 19). Inside it:
         the mass turn squares to −1 (complex),
         a speed flip squares to +1 (split),
         a speed flip plus the mass turn squares to 0 (dual: a light ray) (`dual_in_join`),
         the products of two speed flips are Hamilton's i, j, k (`quaternions_in_join`),
         the three speed flips multiply to a quarter turn that commutes with all three (`space_i`),
         and two square-zero values anticommute with a nonzero product: Grassmann numbers on two
         generators (`grassmann_in_join`).

    C. The octonions have no such home. Their product does not group (`oct_not_grouped`), so no
       faithful copy of them sits inside any system whose composition groups (`no_grouped_home`),
       in particular not among maps that compose (`no_octonions_among_maps`), the join included.

  What is not proved here: that every 2-dimensional system is one of the three up to a change of
  variable over the reals (known: the classification of quadratic algebras, cited), that the join
  holds every real 4 × 4 map (the 16 products are independent, checked in checks.py; the Clifford
  algebra Cl(3,1) is the real 4 × 4 matrices, cited), and the sedenions' extra walls (0.4.4, N3).
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
import FusedAlgebra.Topics.Lean_0_4_4_1__FlipsOnPairs
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace NumberJobs.Z
export FlipsOnPairs (mt flip)
end NumberJobs.Z

namespace NumberJobs

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

/-! ### A. The move picks the plane system -/

section Plane

variable {R : Type} [CommRing R]

/-- A value x + y·u of the plane made by a move u with u·u = p·u + q. -/
@[ext] structure Pl (R : Type) where
  x : R
  y : R

/-- Multiplying in the plane of the move u·u = p·u + q. -/
def pmul (p q : R) (a b : Pl R) : Pl R :=
  ⟨a.x * b.x + q * a.y * b.y, a.x * b.y + a.y * b.x + p * a.y * b.y⟩

/-- Values of the plane add part by part. -/
instance : Add (Pl R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩

/-- The operation on the plane, a real dial k: a ∘ b = a + b + k·ab, page 0.1's with k times the plane's product for its cross
    term. -/
def pcirc (p q k : R) : Pl R → Pl R → Pl R :=
  composeWithCrossTerm fun a b => ⟨k * (pmul p q a b).x, k * (pmul p q a b).y⟩

/-- The operation on the plane, part by part. -/
theorem pcirc_eq_mk (p q k : R) (a b : Pl R) :
    pcirc p q k a b = ⟨a.x + b.x + k * (pmul p q a b).x, a.y + b.y + k * (pmul p q a b).y⟩ := rfl

/-- On every plane the operation groups. -/
theorem plane_assoc (p q k : R) (a b c : Pl R) :
    pcirc p q k (pcirc p q k a b) c = pcirc p q k a (pcirc p q k b c) := by
  simp only [pcirc_eq_mk, pmul]; ext <;> simp <;> constructive_ring

/-- On every plane the operation is order-free. -/
theorem plane_comm (p q k : R) (a b : Pl R) : pcirc p q k a b = pcirc p q k b a := by
  simp only [pcirc_eq_mk, pmul]; ext <;> simp <;> constructive_ring

/-- The lift: 1 + k·(a ∘ b) = (1 + k·a)(1 + k·b), on every plane. -/
theorem plane_lift (p q k : R) (a b : Pl R) :
    (⟨1 + k * (pcirc p q k a b).x, k * (pcirc p q k a b).y⟩ : Pl R)
      = pmul p q ⟨1 + k * a.x, k * a.y⟩ ⟨1 + k * b.x, k * b.y⟩ := by
  simp only [pcirc_eq_mk, pmul]; ext <;> simp <;> constructive_ring

/-- The centred move v = 2u − p squares to the plain number Δ = p² + 4q: the move's own discriminant. -/
theorem move_square (p q : R) :
    pmul p q ⟨-p, 2⟩ ⟨-p, 2⟩ = ⟨p * p + 4 * q, 0⟩ := by
  simp only [pmul]; ext <;> simp <;> constructive_ring

/-- The size of a value: x² + p·x·y − q·y², the value times its mirror. -/
def psize (p q : R) (a : Pl R) : R := a.x * a.x + p * a.x * a.y - q * a.y * a.y

/-! The same plane is a pair of dials, page 0.1.9's numbers x + y·ε with ε·ε = k·ε − d: take k = p and d = −q. Complex numbers sit
at dials (0, 1) and dual numbers at (0, 0). Each keeps its own type; these facts say that the products, and the plane's size, agree. -/

/-- **The plane of the move u·u = p·u + q is the numbers on dials p and −q.** -/
theorem pmul_eq_toPair_mul (p q : R) (a b : Pl R) :
    ((pmul p q a b).x, (pmul p q a b).y) = (.ofPair (a.x, a.y) * .ofPair (b.x, b.y) : QuadraticNumber p (-q)).toPair := by
  rw [QuadraticNumber.toPair_ofPair_mul_ofPair, Prod.mk.injEq]; constructor <;> simp only [pmul] <;> constructive_ring

/-- The size on the plane is the norm on those two dials. -/
theorem psize_eq_norm (p q : R) (a : Pl R) : psize p q a = (.ofPair (a.x, a.y) : QuadraticNumber p (-q)).norm := by
  simp only [psize, QuadraticNumber.norm, QuadraticNumber.ofPair]; constructive_ring

/-- **Complex numbers are the numbers on dials 0 and 1**: no first dial, and ε·ε = −1. -/
theorem complexNumber_mul_eq_toPair_mul (z w : ComplexNumber R) :
    ((z.mul w).re, (z.mul w).im) = (.ofPair (z.re, z.im) * .ofPair (w.re, w.im) : QuadraticNumber (0 : R) 1).toPair := by
  rw [QuadraticNumber.toPair_ofPair_mul_ofPair, Prod.mk.injEq]; constructor <;> simp only [ComplexNumber.mul] <;> constructive_ring

/-- **Dual numbers are the numbers on dials 0 and 0**: ε·ε = 0. -/
theorem dualNumber_mul_eq_toPair_mul (x y : Moves.InvariantDerivative.DualNumber R) :
    ((x.mul y).value, (x.mul y).tangent)
      = (.ofPair (x.value, x.tangent) * .ofPair (y.value, y.tangent) : QuadraticNumber (0 : R) 0).toPair := by
  rw [QuadraticNumber.toPair_ofPair_mul_ofPair, Prod.mk.injEq]
  constructor <;> simp only [Moves.InvariantDerivative.DualNumber.mul] <;> constructive_ring

/-- Sizes multiply, on every plane. -/
theorem psize_mul (p q : R) (a b : Pl R) :
    psize p q (pmul p q a b) = psize p q a * psize p q b := by
  rw [psize_eq_norm, psize_eq_norm, psize_eq_norm, pmul_eq_toPair_mul]
  exact QuadraticNumber.norm_of_product_equal_product_of_norms _ _

/-- Four times the size is a square minus Δ times a square. -/
theorem psize_four (p q : R) (a : Pl R) :
    4 * psize p q a = (2 * a.x + p * a.y) * (2 * a.x + p * a.y) - (p * p + 4 * q) * (a.y * a.y) := by
  simp only [psize]; constructive_ring

end Plane

-- `sq_nonneg'` (a square is never negative): same statement as `OrderedFieldFacts.mul_self_nonneg`,
-- kept there (one proof per fact, Dec 26, 2026).

/-- **Δ < 0: the complex plane.** With a negative discriminant only the zero value has size zero, so no
    two nonzero values multiply to zero: one wall, a point. -/
theorem move_complex (p q : Int) (hΔ : p * p + 4 * q < 0) (a b : Pl Int)
    (h : pmul p q a b = ⟨0, 0⟩) : a = ⟨0, 0⟩ ∨ b = ⟨0, 0⟩ := by
  have zero_size : ∀ c : Pl Int, psize p q c = 0 → c = ⟨0, 0⟩ := by
    intro c hc
    have h4 := psize_four p q c
    rw [hc] at h4
    have hy : c.y = 0 := by
      apply Decidable.byContradiction; intro hy
      have hyy : 0 < c.y * c.y := by
        rcases Int.lt_or_gt_of_ne hy with h1 | h1
        · have := Int.mul_pos (show 0 < -c.y by constructive_linarith) (show 0 < -c.y by constructive_linarith)
          rw [Int.neg_mul_neg] at this; exact this
        · exact Int.mul_pos h1 h1
      have hpos : 0 < -(p * p + 4 * q) * (c.y * c.y) := Int.mul_pos (by constructive_linarith) hyy
      have hs := OrderedFieldFacts.mul_self_nonneg (2 * c.x + p * c.y)
      have : -(p * p + 4 * q) * (c.y * c.y) = -((p * p + 4 * q) * (c.y * c.y)) := Int.neg_mul _ _
      constructive_linarith
    have hx : c.x * c.x = 0 := by
      have : psize p q c = c.x * c.x := by simp only [psize, hy]; constructive_ring
      constructive_linarith
    have hx0 : c.x = 0 := by
      rcases Int.mul_eq_zero.mp hx with h1 | h1 <;> exact h1
    ext
    · exact hx0
    · exact hy
  have hs : psize p q a * psize p q b = 0 := by
    rw [← psize_mul, h]
    show (0 : Int) * 0 + p * 0 * 0 - q * 0 * 0 = 0
    constructive_ring
  rcases Int.mul_eq_zero.mp hs with h1 | h1
  · exact Or.inl (zero_size a h1)
  · exact Or.inr (zero_size b h1)

/-- **Δ = 0: the dual plane.** The centred move is a nonzero value that squares to zero. -/
theorem move_dual (p q : Int) (hΔ : p * p + 4 * q = 0) :
    (⟨-p, 2⟩ : Pl Int) ≠ ⟨0, 0⟩ ∧ pmul p q ⟨-p, 2⟩ ⟨-p, 2⟩ = ⟨0, 0⟩ := by
  refine ⟨?_, ?_⟩
  · intro h; have := congrArg Pl.y h; simp at this
  · rw [move_square]; ext <;> simp [hΔ]

/-- **Δ = t², t ≠ 0: the split plane.** (v − t)(v + t) = 0 with both factors nonzero: two walls, a light cone. -/
theorem move_split (p q t : Int) (hΔ : p * p + 4 * q = t * t) (ht : t ≠ 0) :
    (⟨-p - t, 2⟩ : Pl Int) ≠ ⟨0, 0⟩ ∧ (⟨-p + t, 2⟩ : Pl Int) ≠ ⟨0, 0⟩ ∧
      (⟨-p - t, 2⟩ : Pl Int) ≠ ⟨-p + t, 2⟩ ∧ pmul p q ⟨-p - t, 2⟩ ⟨-p + t, 2⟩ = ⟨0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact (by decide : ¬ (2 : Int) = 0) (congrArg Pl.y h)
  · intro h; exact (by decide : ¬ (2 : Int) = 0) (congrArg Pl.y h)
  · intro h
    have hx : -p - t = -p + t := congrArg Pl.x h
    exact ht (Int.le_antisymm (by constructive_linarith) (by constructive_linarith))
  · simp only [pmul]; ext
    · show (-p - t) * (-p + t) + q * 2 * 2 = 0
      calc (-p - t) * (-p + t) + q * 2 * 2 = (p * p + 4 * q) - t * t := by constructive_ring
        _ = 0 := by rw [hΔ, Int.sub_self]
    · show (-p - t) * 2 + 2 * (-p + t) + p * 2 * 2 = 0
      constructive_ring

/-! ### B. One home holds them all: the built four-part join -/

section Join

open FlipsOnPairs hiding mt flip
open CircleOp.ComplexNumber (conjugate)

/-- The zero pair. -/
def z0 : Pair := ⟨0, 0⟩

/-- A speed Z.flip squares to +1: the split unit is in the join. -/
theorem split_in_join (x : Pair) : s1 (s1 x) = x := by
  simp only [s1, conjugate]; ext <;> simp <;> constructive_arith

/-- The mass turn squares to −1: the complex unit is in the join. This is also finding 16's fact that the mass turn
done twice is −1 (it was `LeaningHelix.Zigzag.space_mass_twice` there; one proof per fact, Dec 17, 2026). -/
theorem complex_in_join (x : Pair) : Z.mt (Z.mt x) = psc (-1) x := by
  simp only [FlipsOnPairs.mt, psc, FlipsOnPairs.flip, conjugate]; ext <;> simp <;> constructive_ring

/-- A light ray: a speed Z.flip plus the mass turn. -/
def ray (x : Pair) : Pair := s1 x + Z.mt x

/-- **The dual unit is in the join:** the light ray squares to zero, and it is not zero. -/
theorem dual_in_join : (∀ x, ray (ray x) = z0) ∧ ray ⟨1, 0⟩ ≠ z0 := by
  refine ⟨?_, ?_⟩
  · intro x; simp only [ray, s1, Z.mt, Z.flip, conjugate, z0]; ext <;> simp <;> constructive_ring
  · intro h; have := congrArg (fun w => w.p.re) h; simp [ray, s1, Z.mt, Z.flip, conjugate, z0] at this; constructive_linarith

/-- Hamilton's units as products of two speed flips (turns of space). -/
def qi (x : Pair) : Pair := s3 (s2 x)
def qj (x : Pair) : Pair := s1 (s3 x)
def qk (x : Pair) : Pair := s2 (s1 x)

/-- **The quaternions are in the join:** i² = j² = k² = −1, ij = k, jk = i, ki = j. -/
theorem quaternions_in_join (x : Pair) :
    qi (qi x) = psc (-1) x ∧ qj (qj x) = psc (-1) x ∧ qk (qk x) = psc (-1) x ∧
    qi (qj x) = qk x ∧ qj (qk x) = qi x ∧ qk (qi x) = qj x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [qi, qj, qk, s1, s2, s3, psc, Z.flip, conjugate] <;> ext <;> simp <;> constructive_ring

/-- The three speed flips multiplied: a quarter turn of space. -/
def spaceI (x : Pair) : Pair := s1 (s2 (s3 x))

/-- **Space carries its own complex unit:** the product of the three speed flips squares to −1, commutes
    with every speed Z.flip, and anticommutes with the mass turn. -/
theorem space_i (x : Pair) :
    spaceI (spaceI x) = psc (-1) x ∧ spaceI (s1 x) = s1 (spaceI x) ∧ spaceI (s2 x) = s2 (spaceI x) ∧
    spaceI (s3 x) = s3 (spaceI x) ∧ spaceI (Z.mt x) = psc (-1) (Z.mt (spaceI x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [spaceI, s1, s2, s3, Z.mt, psc, Z.flip, conjugate] <;> ext <;> simp <;> constructive_ring

/-- Two square-zero values of the join. -/
def th1 (x : Pair) : Pair := s1 x + Z.mt x
def th2 (x : Pair) : Pair := s2 x + s1 (s2 (s3 (Z.mt x)))

/-- **Grassmann numbers on two generators are in the join:** each squares to zero, they anticommute, and
    their product is not zero. -/
theorem grassmann_in_join :
    (∀ x, th1 (th1 x) = z0) ∧ (∀ x, th2 (th2 x) = z0) ∧
    (∀ x, th1 (th2 x) + th2 (th1 x) = z0) ∧ th1 (th2 ⟨⟨0, 1⟩, 0⟩) ≠ z0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; simp only [th1, s1, Z.mt, Z.flip, conjugate, z0]; ext <;> simp <;> constructive_ring
  · intro x; simp only [th2, s1, s2, s3, Z.mt, Z.flip, conjugate, z0]; ext <;> simp <;> constructive_ring
  · intro x; simp only [th1, th2, s1, s2, s3, Z.mt, Z.flip, conjugate, z0]; ext <;> simp <;> constructive_ring
  · intro h
    have h1 := congrArg (fun w => w.p.re) h
    simp [th1, th2, s1, s2, s3, Z.mt, Z.flip, conjugate, z0] at h1; constructive_linarith

end Join

/-! ### C. The octonions have no such home -/

/-- Integer quaternions (w, x, y, z). -/
abbrev Q4 := Int × Int × Int × Int

def qm (p q : Q4) : Q4 :=
  let (a, b, c, d) := p; let (e, f, g, h) := q
  (a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
   a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e)

def qa (p q : Q4) : Q4 := let (a, b, c, d) := p; let (e, f, g, h) := q; (a + e, b + f, c + g, d + h)
def qs (p q : Q4) : Q4 := let (a, b, c, d) := p; let (e, f, g, h) := q; (a - e, b - f, c - g, d - h)
def qc (p : Q4) : Q4 := let (a, b, c, d) := p; (a, -b, -c, -d)

/-- Integer octonions, pairs of quaternions doubled by Cayley and Dickson: (a, b)(c, d) = (ac − d̄b, da + bc̄). -/
abbrev Oct := Q4 × Q4

def om (x y : Oct) : Oct := (qs (qm x.1 y.1) (qm (qc y.2) x.2), qa (qm y.2 x.1) (qm x.2 (qc y.1)))

/-- The operation on octonions at k = 1. -/
def ocirc : Oct → Oct → Oct := @composeWithCrossTerm Oct ⟨fun x y => (qa x.1 y.1, qa x.2 y.2)⟩ om

def e1 : Oct := ((0, 1, 0, 0), (0, 0, 0, 0))
def e2 : Oct := ((0, 0, 1, 0), (0, 0, 0, 0))
def e4 : Oct := ((0, 0, 0, 0), (1, 0, 0, 0))

/-- **The octonion operation does not group:** (e1 ∘ e2) ∘ e4 and e1 ∘ (e2 ∘ e4) differ in the last place. -/
theorem oct_not_grouped : ocirc (ocirc e1 e2) e4 ≠ ocirc e1 (ocirc e2 e4) := by decide

/-- **No grouped home holds the octonions.** If a system's composition groups, no map that loses nothing
    can carry the octonion operation into it. -/
theorem no_grouped_home {H : Type} (op : H → H → H) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (f : Oct → H) (hinj : ∀ a b, f a = f b → a = b) (hop : ∀ a b, f (ocirc a b) = op (f a) (f b)) : False := by
  apply oct_not_grouped
  apply hinj
  rw [hop, hop, hop, hop, hassoc]

/-- In particular, no faithful copy of the octonions sits among maps that compose, so none in the join:
    map composition always groups. -/
theorem no_octonions_among_maps {X : Type} (f : Oct → (X → X)) (hinj : ∀ a b, f a = f b → a = b)
    (hop : ∀ a b, f (ocirc a b) = f a ∘ f b) : False :=
  no_grouped_home (fun g h => g ∘ h) (fun _ _ _ => rfl) f hinj hop

end NumberJobs
