/-
  LongFormCubicCurve: the cubic curve y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ and its invariants (tree 7.4.2)
  ==========================================================================================================

  Core Lean 4, no mathlib, no `sorry`, no choice. The library's one object for a plane cubic in long form (also
  called a Weierstrass curve; Mathlib `WeierstrassCurve`), over any commutative ring: its five coefficients, the
  standard b₂, b₄, b₆, b₈, c₄, c₆ and the discriminant Δ, the relation 1728·Δ = c₄³ − c₆² for every such curve, and
  base change. Used by the multiplicative period curve (page 7.4.2.2) and the elliptic counting sequences (page 9.2.4).

  The picture: the discriminant is zero exactly where the curve pinches (a node or a cusp); c₄ and c₆ are the two
  numbers that say which shape the curve has up to a change of coordinates. Known math throughout (Silverman, The
  Arithmetic of Elliptic Curves, III.1).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

open Lean.Grind

set_option linter.unusedSectionVars false

/-- **A cubic curve in long form** y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆, by its five coefficients (also called a
    Weierstrass curve; Mathlib `WeierstrassCurve`). -/
structure LongFormCubicCurve (R : Type) where
  a₁ : R
  a₂ : R
  a₃ : R
  a₄ : R
  a₆ : R

namespace LongFormCubicCurve

variable {R : Type} [CommRing R]

/-- b₂ = a₁² + 4a₂. -/
def b₂ (W : LongFormCubicCurve R) : R := W.a₁ * W.a₁ + 4 * W.a₂
/-- b₄ = 2a₄ + a₁a₃. -/
def b₄ (W : LongFormCubicCurve R) : R := 2 * W.a₄ + W.a₁ * W.a₃
/-- b₆ = a₃² + 4a₆. -/
def b₆ (W : LongFormCubicCurve R) : R := W.a₃ * W.a₃ + 4 * W.a₆
/-- b₈ = a₁²a₆ + 4a₂a₆ − a₁a₃a₄ + a₂a₃² − a₄². -/
def b₈ (W : LongFormCubicCurve R) : R :=
  W.a₁ * W.a₁ * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ * W.a₃ - W.a₄ * W.a₄
/-- c₄ = b₂² − 24b₄. -/
def c₄ (W : LongFormCubicCurve R) : R := W.b₂ * W.b₂ - 24 * W.b₄
/-- c₆ = −b₂³ + 36b₂b₄ − 216b₆. -/
def c₆ (W : LongFormCubicCurve R) : R := -(W.b₂ * W.b₂ * W.b₂) + 36 * W.b₂ * W.b₄ - 216 * W.b₆
/-- **The discriminant** Δ = −b₂²b₈ − 8b₄³ − 27b₆² + 9b₂b₄b₆: zero exactly when the curve pinches. -/
def discriminant (W : LongFormCubicCurve R) : R :=
  -(W.b₂ * W.b₂ * W.b₈) - 8 * (W.b₄ * W.b₄ * W.b₄) - 27 * (W.b₆ * W.b₆) + 9 * W.b₂ * W.b₄ * W.b₆

/-- **1728·Δ = c₄³ − c₆²** for every long-form cubic over every commutative ring. Mathlib:
    `WeierstrassCurve.c_relation`. -/
theorem c_relation (W : LongFormCubicCurve R) : 1728 * W.discriminant = W.c₄ ^ 3 - W.c₆ ^ 2 := by
  unfold discriminant c₄ c₆ b₂ b₄ b₆ b₈; constructive_ring

/-- Apply a map to the five coefficients (base change). -/
def map {S : Type} (φ : R → S) (W : LongFormCubicCurve R) : LongFormCubicCurve S :=
  ⟨φ W.a₁, φ W.a₂, φ W.a₃, φ W.a₄, φ W.a₆⟩

/-- The discriminant of y² + xy = x³ + x·A·x + x·B, a curve whose a₄ and a₆ are both multiples of one element x:
    Δ = x·(−B + x·(A² − 64x·A³ − 432B² + 72A·B)). One ring identity. -/
theorem discriminant_of_multiple_coefficients (x A B : R) :
    (⟨1, 0, 0, x * A, x * B⟩ : LongFormCubicCurve R).discriminant
      = x * (-B + x * (A * A - 64 * x * (A * A * A) - 432 * (B * B) + 72 * A * B)) := by
  unfold discriminant b₂ b₄ b₆ b₈; dsimp only; constructive_ring

end LongFormCubicCurve
