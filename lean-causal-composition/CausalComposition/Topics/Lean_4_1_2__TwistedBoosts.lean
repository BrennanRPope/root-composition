/-
  Twisted boosts: two boosts in different directions, in Fused Hyperoperation Algebra
  ===================================================================================

  Companion page and checks: ../index.html, ../checks.py (35 checks, sympy + numpy,
  against real 4×4 Lorentz matrices, SO(3) rotations and the triangle areas).
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base, Thermodynamics
  and Relativity (reuses `vel`, `dop`, `velocity_addition_equal_composition_through_squared_light_shift`). Place after Relativity.
  Not compiled when it was written (no Lean toolchain at hand); written in the
  library's usual `ext <;> simp <;> constructive_arith` style for its first compile.

  LIBRARY NOTE: copied from twisted-boosts/lean/TwistedBoosts.lean (Nov 25) and
  compiled here for the first time. One proof step changed, no statement: in
  sphere_no_wall, the two calls `OrderedFieldFacts.le_total 0 u.re` and `OrderedFieldFacts.le_total 0 u.im`
  became `(OrderedFieldFacts.le_total : (0 : Moves.Fraction) ≤ u.re ∨ u.re ≤ 0)` and the same for u.im,
  because OrderedFieldFacts.le_total takes its arguments implicitly. No sorry, standard axioms
  only, no exact twins of library theorems (half_kick_ruler is Relativity.velocity_addition_equal_composition_through_squared_light_shift
  with u = v).

  Speeds are half-velocities on the disk: a velocity β in the plane becomes the
  complex number t = tanh(φ/2)·(direction), which is "half a kick" (t ⊕ t = β).
  Complex numbers have fraction parts. The dial q is the landscape's q, the
  number in the denominator 1 − q·ab of the one-dimensional law:
  q = −1 relativity (c = 1), q = 0 Galilean, q = +1 rotations (tangent addition).

    1. The boost of the dial: B_q(u) = [[1, u], [−q·ū, 1]]. In one dimension at
       q = −1 this is the relativity page's [[1, u], [u, 1]].
    2. The product: B(u)·B(v) = [[1 − q·u·v̄, u + v], [−q·(ū + v̄), 1 − q·ū·v]].
       The two diagonal entries are conjugates X + iY and X − iY with
       X = 1 − q·(u·v) and Y = q·(u × v): the corner ū·v has split into a dot part
       and a cross part.
    3. The twist e^{iω} = (X + iY)/(X − iY): a rational point on the unit circle,
       with tan(ω/2) = Y/X. It is 1 exactly when q·(u × v) = 0: collinear boosts,
       or the Galilean dial q = 0.
    4. Order matters only through the twist: u ⊕ v = twist · (v ⊕ u).
    5. One shape per dial, closed under products, with a determinant that
       multiplies; at q = −1 that is the two-dimensional light wall
       |1 + ū·v|² − |u + v|² = (1 − |u|²)(1 − |v|²), so below light stays below
       light in every direction. At q = +1 there is no wall.
    6. The cross part is twice the signed area of the triangle 0, u, v.

  What Lean does not check (real numbers): that the twist angle equals q times the
  exact area of the velocity triangle (Gauss–Bonnet), the Thomas precession
  2π(γ − 1) per lap, and the match with 4×4 Lorentz matrices. Those are in
  ../checks.py.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import CausalComposition.Topics.Lean_5_2_1__Thermodynamics
import CausalComposition.Topics.Lean_4_1_1__Relativity
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace TwistedBoosts
open CircleOp ThermoFused Relativity
open CircleOp.ComplexNumber (conjugate conjugate_conjugate ofReal squaredNorm squaredNorm_conjugate re_add im_add re_mul im_mul
  re_one im_one)

open scoped CircleOp

theorem star_def (a b : Moves.Fraction) : a ◯ b = a + b + a * b := rfl

/-! ## 0. Complex numbers with fraction parts

They are the library's complex numbers, `ComplexNumber Moves.Fraction` (`Foundations/Lean_7_2_2__ComplexNumber`), and the
matrices are the shared 2×2 matrix with them as entries (`Foundations/Lean_7_1_2__TwoByTwoMatrix`). -/

/-- Dot and cross of two plane vectors u = (a, b), v = (c, d). -/
def dot (u v : ComplexNumber Moves.Fraction) : Moves.Fraction := u.re * v.re + u.im * v.im
def cross (u v : ComplexNumber Moves.Fraction) : Moves.Fraction := u.re * v.im - u.im * v.re

/-- **The corner splits**: ū·v = (u·v) + i(u × v). -/
theorem corner_split (u v : ComplexNumber Moves.Fraction) : conjugate u * v = ⟨dot u v, cross u v⟩ := by
  ext <;> simp [conjugate, dot, cross] <;> constructive_ring

/-- The other order is the conjugate: v̄·u = conj(ū·v). -/
theorem corner_swap (u v : ComplexNumber Moves.Fraction) : conjugate v * u = conjugate (conjugate u * v) := by
  ext <;> simp [conjugate] <;> constructive_ring

theorem cross_anti (u v : ComplexNumber Moves.Fraction) : cross v u = - cross u v := by unfold cross; constructive_ring
theorem dot_symm (u v : ComplexNumber Moves.Fraction) : dot v u = dot u v := by unfold dot; constructive_ring

/-- The cross part is twice the signed area of the triangle 0, u, v (shoelace). -/
def area2 (p r s : ComplexNumber Moves.Fraction) : Moves.Fraction :=
  (r.re - p.re) * (s.im - p.im) - (r.im - p.im) * (s.re - p.re)

theorem cross_is_area (u v : ComplexNumber Moves.Fraction) : cross u v = area2 ⟨0, 0⟩ u v := by
  unfold cross area2; constructive_arith

/-- Collinear speeds (both on the real axis) have no cross part. -/
theorem cross_collinear (a c : Moves.Fraction) : cross ⟨a, 0⟩ ⟨c, 0⟩ = 0 := by unfold cross; constructive_arith

/-! ## 1. The boost of the dial -/

/-- The dial's boost B_q(u) = [[1, u], [−q·ū, 1]]. -/
def boost (q : Moves.Fraction) (u : ComplexNumber Moves.Fraction) : TwoByTwoMatrix (ComplexNumber Moves.Fraction) :=
  ⟨1, u, ofReal (-q) * conjugate u, 1⟩

/-- At q = −1 on the real axis it is the relativity page's [[1, u], [u, 1]]. -/
theorem boost_real (u : Moves.Fraction) :
    boost (-1) ⟨u, 0⟩ = ⟨⟨1, 0⟩, ⟨u, 0⟩, ⟨u, 0⟩, ⟨1, 0⟩⟩ := by
  ext <;> simp [boost, ofReal, conjugate] <;> constructive_ring

/-- The two entries that carry the twist: X ± iY. -/
def tX (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : Moves.Fraction := 1 - q * dot u v
def tY (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : Moves.Fraction := q * cross u v

/-! ## 2. The product of two boosts -/

/-- **Two boosts**: B(u)·B(v) = [[X + iY, u + v], [−q·(ū + v̄), X − iY]]. -/
theorem boost_mul (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    boost q u * boost q v
      = ⟨⟨tX q u v, tY q u v⟩, u + v, ofReal (-q) * conjugate (u + v),
         ⟨tX q u v, - tY q u v⟩⟩ := by
  ext <;> simp [boost, ofReal, conjugate, tX, tY, dot, cross] <;> constructive_ring

/-- The top-left entry is 1 − q·u·v̄ and the bottom-right is 1 − q·ū·v. -/
theorem entry_tl (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    1 + ofReal (-q) * (u * conjugate v) = ⟨tX q u v, tY q u v⟩ := by
  ext <;> simp [ofReal, conjugate, tX, tY, dot, cross] <;> constructive_ring

theorem entry_br (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    1 + ofReal (-q) * (conjugate u * v) = ⟨tX q u v, - tY q u v⟩ := by
  ext <;> simp [ofReal, conjugate, tX, tY, dot, cross] <;> constructive_ring

/-- The diagonal entries are conjugates. -/
theorem diag_conj (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    (boost q u * boost q v).topLeft = conjugate (boost q u * boost q v).bottomRight := by
  rw [boost_mul]; ext <;> simp [conjugate] <;> constructive_ring

/-- In one dimension at q = −1 this is the relativity page's (1 + uv)·B(u ⊕ v). -/
theorem boost_mul_real (u v : Moves.Fraction) :
    (boost (-1) ⟨u, 0⟩) * (boost (-1) ⟨v, 0⟩)
      = ⟨⟨1 + u * v, 0⟩, ⟨u + v, 0⟩, ⟨u + v, 0⟩, ⟨1 + u * v, 0⟩⟩ := by
  rw [boost_mul]; ext <;> simp [tX, tY, dot, cross, ofReal, conjugate] <;> constructive_ring

/-! ## 3. The twist -/

/-- **No twist exactly when the cross part is switched off**: X + iY = X − iY ⇔ q·(u × v) = 0. -/
theorem twist_trivial_iff (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    (⟨tX q u v, tY q u v⟩ : ComplexNumber Moves.Fraction) = ⟨tX q u v, - tY q u v⟩ ↔ q * cross u v = 0 := by
  constructor
  · intro h
    have h2 : tY q u v = - tY q u v := congrArg ComplexNumber.im h
    unfold tY at h2; constructive_linarith
  · intro h
    ext
    · rfl
    · show tY q u v = - tY q u v
      unfold tY; constructive_linarith

/-- Collinear boosts never twist. -/
theorem collinear_no_twist (q a c : Moves.Fraction) : tY q ⟨a, 0⟩ ⟨c, 0⟩ = 0 := by
  unfold tY cross; constructive_arith

/-- The Galilean dial q = 0 never twists, in any directions. -/
theorem galilean_no_twist (u v : ComplexNumber Moves.Fraction) : tY 0 u v = 0 ∧ tX 0 u v = 1 := by
  unfold tY tX; constructor <;> constructive_ring

/-- The twist as a rational point on the unit circle: cos ω and sin ω. -/
def cosT (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : Moves.Fraction :=
  (tX q u v * tX q u v - tY q u v * tY q u v) / (tX q u v * tX q u v + tY q u v * tY q u v)
def sinT (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : Moves.Fraction :=
  2 * tX q u v * tY q u v / (tX q u v * tX q u v + tY q u v * tY q u v)

/-- It lies on the unit circle. -/
theorem twist_on_circle (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction)
    (h : tX q u v * tX q u v + tY q u v * tY q u v ≠ 0) :
    cosT q u v * cosT q u v + sinT q u v * sinT q u v = 1 := by
  unfold cosT sinT
  generalize tX q u v = X at *
  generalize tY q u v = Y at *
  have e : (X * X - Y * Y) / (X * X + Y * Y) * ((X * X - Y * Y) / (X * X + Y * Y))
      + 2 * X * Y / (X * X + Y * Y) * (2 * X * Y / (X * X + Y * Y))
      = ((X * X - Y * Y) * (X * X - Y * Y) + (2 * X * Y) * (2 * X * Y))
        / ((X * X + Y * Y) * (X * X + Y * Y)) := by constructive_arith
  rw [e]
  have e2 : (X * X - Y * Y) * (X * X - Y * Y) + (2 * X * Y) * (2 * X * Y)
      = (X * X + Y * Y) * (X * X + Y * Y) := by constructive_ring
  rw [e2]
  have hh : (X * X + Y * Y) * (X * X + Y * Y) ≠ 0 := by
    intro h0; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0 with h' | h' <;> exact h h'
  constructive_arith

/-- The twist turns X − iY into X + iY: e^{iω}·(X − iY) = X + iY. -/
theorem twist_turns (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction)
    (h : tX q u v * tX q u v + tY q u v * tY q u v ≠ 0) :
    (⟨cosT q u v, sinT q u v⟩ : ComplexNumber Moves.Fraction) * ⟨tX q u v, - tY q u v⟩ = ⟨tX q u v, tY q u v⟩ := by
  unfold cosT sinT
  generalize tX q u v = X at *
  generalize tY q u v = Y at *
  ext <;> simp <;> constructive_arith

/-- **The half-angle of the twist**: tan(ω/2) = sin ω/(1 + cos ω) = Y/X = q(u × v)/(1 − q(u·v)). -/
theorem twist_half_angle (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) (hX : tX q u v ≠ 0)
    (h : tX q u v * tX q u v + tY q u v * tY q u v ≠ 0) :
    sinT q u v / (1 + cosT q u v) = tY q u v / tX q u v := by
  unfold cosT sinT
  generalize tX q u v = X at *
  generalize tY q u v = Y at *
  have e1 : 1 + (X * X - Y * Y) / (X * X + Y * Y) = 2 * X * X / (X * X + Y * Y) := by constructive_arith
  rw [e1]
  have h2 : 2 * X * X ≠ 0 := by
    intro h0; apply hX
    have : X * X = 0 := by constructive_linarith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h' | h' <;> exact h'
  constructive_arith

/-! ## 4. Order matters only through the twist -/

/-- The fused sum's denominator D = 1 − q·ū·v, and the other order's is its conjugate. -/
def den (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : ComplexNumber Moves.Fraction := ⟨tX q u v, - tY q u v⟩

theorem den_swap (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : den q v u = conjugate (den q u v) := by
  ext <;> simp [den, conjugate, tX, tY, dot, cross] <;> constructive_ring

/-- u ⊕ v = (u + v)·D̄/|D|² (that is (u + v)/D), written without complex division. -/
def oplus (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : ComplexNumber Moves.Fraction :=
  ofReal (1 / squaredNorm (den q u v)) * ((u + v) * conjugate (den q u v))

/-- The twist D̄/D = D̄²/|D|². -/
def twist (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) : ComplexNumber Moves.Fraction :=
  ofReal (1 / squaredNorm (den q u v)) * (conjugate (den q u v) * conjugate (den q u v))

/-- The twist is exactly the unit-circle point (cos ω, sin ω) of section 3. -/
theorem twist_eq (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    twist q u v = ⟨cosT q u v, sinT q u v⟩ := by
  unfold twist cosT sinT den
  generalize tX q u v = X at *
  generalize tY q u v = Y at *
  ext <;> simp only [ofReal, conjugate, squaredNorm, re_add, im_add, re_mul, im_mul] <;>
    rw [show X * X + -Y * -Y = X * X + Y * Y by constructive_ring] <;>
    simp only [OrderedFieldFacts.div_def] <;> constructive_ring

/-- **Order swap**: u ⊕ v = twist(u, v) · (v ⊕ u). -/
theorem order_swap (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction)
    (h : tX q u v * tX q u v + tY q u v * tY q u v ≠ 0) :
    oplus q u v = twist q u v * oplus q v u := by
  have hs := den_swap q u v
  unfold oplus twist
  rw [hs]
  rw [squaredNorm_conjugate, conjugate_conjugate]
  unfold den
  rw [show v + u = u + v by constructive_ring]
  generalize tX q u v = X at *
  generalize tY q u v = Y at *
  generalize u + v = s
  ext <;> simp [ofReal, conjugate, squaredNorm] <;> constructive_arith

/-! ## 5. One shape per dial, and the light wall in every direction -/

/-- The dial's shape [[α, β], [−q·β̄, ᾱ]]. -/
def shape (q : Moves.Fraction) (α β : ComplexNumber Moves.Fraction) : TwoByTwoMatrix (ComplexNumber Moves.Fraction) :=
  ⟨α, β, ofReal (-q) * conjugate β, conjugate α⟩

/-- Boosts have the shape. -/
theorem boost_shape (q : Moves.Fraction) (u : ComplexNumber Moves.Fraction) : boost q u = shape q 1 u := by
  ext <;> simp [boost, shape, conjugate] <;> constructive_ring

/-- **The shape is closed under products**: one group for each q
    (q = −1 the Lorentz spin group SU(1,1), q = 0 the Galilean one, q = +1 SU(2)). -/
theorem shape_mul (q : Moves.Fraction) (α β γ δ : ComplexNumber Moves.Fraction) :
    shape q α β * shape q γ δ
      = shape q (α * γ + ofReal (-q) * (β * conjugate δ))
                (α * δ + β * conjugate γ) := by
  ext <;> simp [shape, ofReal, conjugate] <;> constructive_ring

/-- Determinant of the shape: |α|² + q·|β|². -/
def sdet (q : Moves.Fraction) (α β : ComplexNumber Moves.Fraction) : Moves.Fraction := squaredNorm α + q * squaredNorm β

/-- **The determinant multiplies** (a two-square identity for each q). -/
theorem determinant_of_shape_product_equal_product_of_determinants (q : Moves.Fraction) (α β γ δ : ComplexNumber Moves.Fraction) :
    sdet q (α * γ + ofReal (-q) * (β * conjugate δ))
           (α * δ + β * conjugate γ)
      = sdet q α β * sdet q γ δ := by
  simp only [sdet, squaredNorm, ofReal, conjugate, re_add, im_add, re_mul, im_mul] <;> constructive_ring

/-- For two boosts: |1 − q·ū·v|² + q·|u + v|² = (1 + q|u|²)(1 + q|v|²). -/
theorem boost_det (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    squaredNorm (den q u v) + q * squaredNorm (u + v) = (1 + q * squaredNorm u) * (1 + q * squaredNorm v) := by
  simp only [den, tX, tY, dot, cross, squaredNorm, re_add, im_add] <;> constructive_ring

/-- **The light wall in two dimensions** (q = −1):
    |1 + ū·v|² − |u + v|² = (1 − |u|²)(1 − |v|²). -/
theorem light_wall_2d (u v : ComplexNumber Moves.Fraction) :
    squaredNorm (den (-1) u v) - squaredNorm (u + v) = (1 - squaredNorm u) * (1 - squaredNorm v) := by
  have := boost_det (-1) u v; constructive_linarith

/-- **Below light stays below light, in any directions**: |u|, |v| < 1 ⇒ |u + v| < |1 + ū·v|,
    so |u ⊕ v| < 1. -/
theorem under_light_2d (u v : ComplexNumber Moves.Fraction) (hu : squaredNorm u < 1) (hv : squaredNorm v < 1) :
    squaredNorm (u + v) < squaredNorm (den (-1) u v) := by
  have hp : 0 < (1 - squaredNorm u) * (1 - squaredNorm v) := OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)
  have := light_wall_2d u v; constructive_linarith

/-- At the sphere end q = +1 there is no wall: the determinant of a boost is ≥ 1. -/
theorem sphere_no_wall (u : ComplexNumber Moves.Fraction) : 1 ≤ sdet 1 1 u := by
  have h1 : 0 ≤ u.re * u.re := by
    rcases (OrderedFieldFacts.le_total : (0 : Moves.Fraction) ≤ u.re ∨ u.re ≤ 0) with h | h
    · exact OrderedFieldFacts.mul_nonneg h h
    · have := OrderedFieldFacts.mul_nonneg (by constructive_linarith : 0 ≤ -u.re) (by constructive_linarith : 0 ≤ -u.re); constructive_linarith
  have h2 : 0 ≤ u.im * u.im := by
    rcases (OrderedFieldFacts.le_total : (0 : Moves.Fraction) ≤ u.im ∨ u.im ≤ 0) with h | h
    · exact OrderedFieldFacts.mul_nonneg h h
    · have := OrderedFieldFacts.mul_nonneg (by constructive_linarith : 0 ≤ -u.im) (by constructive_linarith : 0 ≤ -u.im); constructive_linarith
  simp only [sdet, squaredNorm, re_one, im_one] <;> constructive_linarith

/-! ## 6. Half a kick, and the tie to the circle operation (called mult-add before 1.0) -/

/-- The half-velocity t composed with itself gives the velocity: t ⊕ t = 2t/(1 + t²). -/
theorem half_kick (t : Moves.Fraction) : vel t t = 2 * t / (1 + t * t) := by
  unfold vel; constructive_linarith

/-- On the circle-operation ruler, the velocity is the half-velocity combined with itself by the circle operation:
    d(t ⊕ t) = d(t) ◯ d(t). The half-velocity is half a kick. -/
theorem half_kick_ruler (t : Moves.Fraction) (h : 1 - t ≠ 0) (h2 : 1 + t * t ≠ 0) :
    dop (vel t t) = dop t ◯ dop t :=
  velocity_addition_equal_composition_through_squared_light_shift t t h h h2

/-- The twist's tangent, written with the circle-operation corner: Y/X = q(u × v)/(1 − q(u·v)),
    and both parts come from the one corner ū·v. -/
theorem twist_from_corner (q : Moves.Fraction) (u v : ComplexNumber Moves.Fraction) :
    tX q u v = 1 - q * (conjugate u * v).re ∧ tY q u v = q * (conjugate u * v).im := by
  rw [corner_split]; exact ⟨rfl, rfl⟩

end TwistedBoosts
