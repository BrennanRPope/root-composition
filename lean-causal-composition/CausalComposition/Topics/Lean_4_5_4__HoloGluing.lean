/-
  HoloGluing: the AdS₃ gluing law, proved by shadows   (DRAFT, ours)
  =====================================================================

  Written in the style of lean-library (core Lean 4.37, no mathlib, no `sorry`,
  `constructive_arith` for the ring arithmetic), now in the library as
  CausalComposition/Topics/Lean_4_5_4__HoloGluing.lean.

  First compiled in the shared library on Nov 26, with names updated to 1.0
  (CircleOp.circK, called MultAdd.wAdd before 1.0).

  Everything here is stated with denominators cleared, so every proof is a
  pure ring identity (the most robust thing `constructive_arith` does). The field forms
  with division are in Lean_4_5_4__HoloGluingField.lean.

  What is proved (for points on a line, in any commutative ring):
    ptolemy          (a₂−a₁)(b₂−b₁) + (b₁−a₂)(b₂−a₁) = (b₁−a₁)(b₂−a₂)
    oneSub_numer     1 − x(A,B) has numerator (b₁−a₂)(b₂−a₁): the "shadow" ratio
    gluing_cleared   1 − x multiplies when B is split at m  (so x glues by ∘₋₁)
    (complements multiply, 1 − (x ∘₋₁ y) = (1 − x)(1 − y), is the base file's `one_sub_circK_neg_one`)
    odds_glue        the odds X = x/(1−x) glue by ∘₁
    height_flow      (U₁U₂ − 1) = (U₁ − 1) ∘₁ (U₂ − 1)   (U = e^t, t = shadow length)
    conformal        conformal factors ρ cancel from the cross-ratio
    monogamy_glued   max(1,X)·max(1,Y) ≤ max(1, X ∘₁ Y) for X, Y ≥ 0 (on Moves.Fraction)

  What is NOT in Lean (stated in the write-up as assumptions or as geometry):
    the Ryu–Takayanagi formula, and the hyperbolic-geometry fact that the
    shadow of B on A's geodesic has length t with e^{−t} = 1 − x.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace HoloGluing

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

section Ring
variable {R : Type} [CommRing R]

/-- Numerator and denominator of the cross-ratio of A = (a₁, a₂) and B = (x, y). -/
def numer (a₁ a₂ x y : R) : R := (a₂ - a₁) * (y - x)
def denom (a₁ a₂ x y : R) : R := (x - a₁) * (y - a₂)

/-- Ptolemy's relation for four points on a line. -/
theorem ptolemy (a₁ a₂ b₁ b₂ : R) :
    (a₂ - a₁) * (b₂ - b₁) + (b₁ - a₂) * (b₂ - a₁) = (b₁ - a₁) * (b₂ - a₂) := by
  constructive_ring

/-- 1 − x(A,B) = (b₁ − a₂)(b₂ − a₁) / denom: the numerator is the shadow ratio
    f(b₂)/f(b₁) of the Möbius map f(p) = (p − a₁)/(p − a₂) with denominators cleared. -/
theorem oneSub_numer (a₁ a₂ x y : R) :
    denom a₁ a₂ x y - numer a₁ a₂ x y = (x - a₂) * (y - a₁) := by
  unfold denom numer; constructive_ring

/-- The gluing law with denominators cleared: (1 − x₁₂) = (1 − x₁)(1 − x₂)
    when B = (b₁, b₂) is cut at m into B₁ = (b₁, m) and B₂ = (m, b₂). -/
theorem gluing_cleared (a₁ a₂ b₁ m b₂ : R) :
    (denom a₁ a₂ b₁ b₂ - numer a₁ a₂ b₁ b₂) * denom a₁ a₂ b₁ m * denom a₁ a₂ m b₂
      = (denom a₁ a₂ b₁ m - numer a₁ a₂ b₁ m) * (denom a₁ a₂ m b₂ - numer a₁ a₂ m b₂)
          * denom a₁ a₂ b₁ b₂ := by
  unfold denom numer; constructive_ring

-- `complement_mul` (∘₋₁ is "complements multiply", like the union of independent events: 1 − (x ∘₋₁ y) = (1 − x)(1 − y)):
-- same statement as `CircleOp.one_sub_circK_neg_one`, kept there (one proof per fact, Dec 25, 2026).

/-- So a ∘₋₁ law follows from multiplying complements. -/
theorem of_complement_mul (x y z : R) (h : 1 - z = (1 - x) * (1 - y)) : z = circK (-1) x y := by
  rw [circK_either, ← h]; constructive_ring

/-- The flip: if X·(1−x) = x and Y·(1−y) = y (odds), then the odds of x ∘₋₁ y is X ∘₁ Y.
    Stated with u = 1 − x, v = 1 − y and denominators cleared. -/
theorem odds_glue (X Y u v : R) (hX : X * u = 1 - u) (hY : Y * v = 1 - v) :
    circK 1 X Y * (u * v) = 1 - u * v := by
  have s (Z w : R) (h : Z * w = 1 - w) : (1 + 1 * Z) * w = 1 := by
    rw [show (1 + 1 * Z) * w = w + Z * w by constructive_ring, h]; constructive_ring
  have e : (1 + 1 * circK 1 X Y) * (u * v) = 1 := by
    rw [slope_of_circK_equal_product_of_slopes, show (1 + 1 * X) * (1 + 1 * Y) * (u * v) = ((1 + 1 * X) * u) * ((1 + 1 * Y) * v) by constructive_ring,
      s X u hX, s Y v hY]; constructive_ring
  rw [show circK 1 X Y * (u * v) = (1 + 1 * circK 1 X Y) * (u * v) - u * v by constructive_ring, e]

/-- Height flow: with U = e^t (t the shadow length), odds = U − 1 and adding
    shadows multiplies U, so the odds compose by ∘₁. -/
theorem height_flow (U₁ U₂ : R) : U₁ * U₂ - 1 = circK 1 (U₁ - 1) (U₂ - 1) := by
  rw [circK_one, circ_sub_one]

/-- Conformal factors cancel: with d(u,v) = (w v − w u)·ρ u·ρ v (circle: w = tan(θ/2);
    BTZ: w = e^{2πu/β}), the cross-ratio built from d equals the one built from w. -/
theorem conformal (w₁ w₂ w₃ w₄ r₁ r₂ r₃ r₄ : R) :
    ((w₂ - w₁) * r₁ * r₂) * ((w₄ - w₃) * r₃ * r₄) * ((w₃ - w₁) * (w₄ - w₂))
      = ((w₂ - w₁) * (w₄ - w₃)) * (((w₃ - w₁) * r₁ * r₃) * ((w₄ - w₂) * r₂ * r₄)) := by
  constructive_ring

end Ring

/-! ## Monogamy for A next to B₁, B₂ (multiplicative form, on Moves.Fraction)

  With RT, e^{3I/c} = max(1, X) where X is the odds (the two phases of the
  two-interval minimal surface). For B = B₁ ∪ B₂ glued, X₁₂ = X₁ ∘₁ X₂, and
  I₃ ≤ 0 becomes max(1,X₁)·max(1,X₂) ≤ max(1, X₁ ∘₁ X₂). -/

/-- e^{3I/c} as a function of the odds: 1 (disconnected) or X (connected). -/
def phase (X : Moves.Fraction) : Moves.Fraction := if X ≤ 1 then 1 else X

theorem one_le_phase (X : Moves.Fraction) : 1 ≤ phase X := by
  unfold phase; split <;> constructive_linarith

theorem le_circK_one (X Y : Moves.Fraction) (hX : 0 ≤ X) (hY : 0 ≤ Y) : X * Y ≤ circK 1 X Y := by
  unfold circK; constructive_linarith

theorem monogamy_glued (X Y : Moves.Fraction) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    phase X * phase Y ≤ phase (circK 1 X Y) := by
  have hXY := OrderedFieldFacts.mul_nonneg hX hY
  unfold phase circK
  split <;> split <;> split <;> constructive_linarith

end HoloGluing
