/-
  FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept: the operation in the letters of y = m·x + b (tree 0.7)
  ====================================================================================================

  An affine map of the line is y = m·x + b: slope m, intercept b. Doing (m₂, b₂) first and then (m₁, b₁)
  gives slope m₁·m₂ and intercept m₁·b₂ + b₁ (the "ax + b group" of the literature; we write m because
  a already names an element of the operation).

  The operation's element a is the map with slope m = 1 + k·a (the lift) and intercept b = a:
      T_a(x) = (1 + k·a)·x + a,   and   T_a ∘ T_b = T_(a ∘ₖ b).
  Every such map satisfies m = k·b + 1, so the operation is one line through the identity (b, m) = (0, 1)
  in the (b, m) plane. That line meets m = 0 at b = −1/k: the wall. Every map on it fixes −1/k.
  Two maps commute exactly when they lie on the same line: the order gap is b₁·b₂·(k₁ − k₂).

  Core Lean 4 only (no mathlib, no `sorry`). `constructive_ring` (page 9.2.5) does the ring arithmetic without choice;
  `slope_compose` splits on whether its denominator is zero, so it asks for decidable equality (no choice).
-/

import FusedAlgebra.Lean_0_1__Base

namespace SlopeIntercept

open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Affine maps y = m·x + b on any commutative semiring -/

section Semiring
variable {R : Type} [CommSemiring R]

/-- An affine map of the line y = m·x + b, stored as (slope, intercept): `f.slope` is the slope m and `f.b` the
    intercept b. -/
structure Aff (R : Type) where
  /-- **slope**: a line's slope m, read as Lean's own field access `f.slope`.
      Plain words: A line's steepness: how much it multiplies what you feed it.
      Formal: for f : Aff R, the line y = f.slope·x + f.b; on dial k, `(view_as_affine_map k a).slope = 1 + k·a`, and
      composing lines multiplies slopes (`yield_slope_of_composition_equal_product_of_slopes`). A field, not a move
      (Brennan, Dec 14, 2026: "Make it a field").
      Standard terms: slope (mathematics, y = mx + b); the linear part of an affine map (Mathlib `AffineMap.linear`);
      scale (graphics, Three.js `scale`); gain (signal processing and control); multiplier (dynamics).
      Was: stretch (renamed in the naming pass, Dec 14, 2026: "All of them"). -/
  slope : R
  /-- **b**: a line's intercept b, read as Lean's own field access `f.b`.
      Plain words: Where the line crosses the vertical axis: what you get back when you feed it zero.
      Formal: for f : Aff R, `f.apply 0 = f.b`; on dial k, `(view_as_affine_map k a).b = a`, the element itself.
      Standard terms: intercept (mathematics, y = mx + b); the translation part of an affine map (Mathlib
      `AffineMap`); offset or bias (graphics, machine learning). -/
  b : R

/-- Apply y = m·x + b. -/
def Aff.apply (f : Aff R) (x : R) : R := f.slope * x + f.b

/-- Do g first, then f: slope m₁·m₂, intercept m₁·b₂ + b₁. -/
def Aff.comp (f g : Aff R) : Aff R := ⟨f.slope * g.slope, f.slope * g.b + f.b⟩

/-- The identity map y = 1·x + 0. -/
def Aff.id : Aff R := ⟨1, 0⟩

omit [CommSemiring R] in
theorem Aff.ext' {f g : Aff R} (hm : f.slope = g.slope) (hb : f.b = g.b) : f = g := by
  cases f; cases g; cases hm; cases hb; rfl

/-- Composing the pairs is composing the maps. -/
theorem Aff.apply_comp (f g : Aff R) (x : R) :
    (Aff.comp f g).apply x = f.apply (g.apply x) := by
  unfold Aff.comp Aff.apply; dsimp only; constructive_ring

/-- Composing affine maps can be grouped either way: (f ∘ g) ∘ h = f ∘ (g ∘ h). -/
theorem Aff.comp_assoc (f g h : Aff R) :
    Aff.comp (Aff.comp f g) h = Aff.comp f (Aff.comp g h) := by
  unfold Aff.comp; apply Aff.ext' <;> simp only <;> constructive_ring

/-- Composing with the identity map on the left changes nothing. -/
theorem Aff.id_comp (f : Aff R) : Aff.comp Aff.id f = f := by
  unfold Aff.comp Aff.id; apply Aff.ext' <;> simp only <;> constructive_ring

/-- Composing with the identity map on the right changes nothing. -/
theorem Aff.comp_id (f : Aff R) : Aff.comp f Aff.id = f := by
  unfold Aff.comp Aff.id; apply Aff.ext' <;> simp only <;> constructive_ring

/-- The operation's element a as a map: slope m = 1 + k·a (the lift), intercept b = a. -/
def lawMap (k a : R) : Aff R := ⟨1 + k * a, a⟩

/-- An element is its own intercept. -/
theorem lawMap_b (k a : R) : (lawMap k a).b = a := rfl

/-- Its stretch (slope) is the lift 1 + k·a. -/
theorem lawMap_slope (k a : R) : (lawMap k a).slope = 1 + k * a := rfl

/-- Every law map lies on the dial line m = k·b + 1 in the (b, m) plane. -/
theorem lawMap_on_dial_line (k a : R) : (lawMap k a).slope = k * (lawMap k a).b + 1 := by
  unfold lawMap; simp only; constructive_ring

/-- The operation is composition: T_a ∘ T_b = T_(a + b + k·a·b). -/
theorem lawMap_comp (k a b : R) :
    Aff.comp (lawMap k a) (lawMap k b) = lawMap k (a + b + k * a * b) := by
  unfold Aff.comp lawMap; apply Aff.ext' <;> simp only <;> constructive_ring

/-- The same statement with the library's circle operation `CircleOp.circK`. -/
theorem lawMap_comp_circK (k a b : R) :
    Aff.comp (lawMap k a) (lawMap k b) = lawMap k (CircleOp.circK k a b) := by
  rw [lawMap_comp]; rfl

/-- Slopes multiply (this is the weighted lift). -/
theorem slope_mul (k a b : R) :
    (lawMap k (a + b + k * a * b)).slope = (lawMap k a).slope * (lawMap k b).slope := by
  unfold lawMap; simp only; constructive_ring

/-- Intercepts combine by the operation itself. -/
theorem intercept_law (k a b : R) :
    (Aff.comp (lawMap k a) (lawMap k b)).b = a + b + k * a * b := by
  unfold Aff.comp lawMap; simp only; constructive_ring

/-- Dial 0 is the translations y = x + b, and the operation is plain addition. -/
theorem dial_zero (a : R) : lawMap 0 a = ⟨1, a⟩ := by
  unfold lawMap; apply Aff.ext' <;> simp only <;> constructive_ring

/-- 0 is the identity map, on every dial. -/
theorem lawMap_zero (k : R) : lawMap k 0 = Aff.id := by
  unfold lawMap Aff.id; apply Aff.ext' <;> simp only <;> constructive_ring

/-- Same dial, either order: law maps commute. -/
theorem lawMap_comm (k a b : R) :
    Aff.comp (lawMap k a) (lawMap k b) = Aff.comp (lawMap k b) (lawMap k a) := by
  unfold Aff.comp lawMap; apply Aff.ext' <;> simp only <;> constructive_ring

end Semiring

/-! ## 2. Order matters off the line (rings) -/

section Ring
variable {R : Type} [CommRing R]

/-- The order gap: intercept of f∘g minus intercept of g∘f is (m₁ − 1)·b₂ − (m₂ − 1)·b₁. Slopes always agree. -/
theorem order_gap (f g : Aff R) :
    (Aff.comp f g).b - (Aff.comp g f).b = (f.slope - 1) * g.b - (g.slope - 1) * f.b := by
  unfold Aff.comp; simp only; constructive_ring

theorem order_slope (f g : Aff R) : (Aff.comp f g).slope = (Aff.comp g f).slope := by
  unfold Aff.comp; simp only; constructive_ring

/-- For maps on two dial lines k₁ and k₂ the order gap is b₁·b₂·(k₁ − k₂):
    order matters exactly when two maps have different dials. -/
theorem order_gap_dials (k₁ k₂ a b : R) :
    (Aff.comp (lawMap k₁ a) (lawMap k₂ b)).b - (Aff.comp (lawMap k₂ b) (lawMap k₁ a)).b
      = a * b * (k₁ - k₂) := by
  unfold Aff.comp lawMap; simp only; constructive_ring

end Ring

/-- The full y = m·x + b group does not commute: doubling then adding 1 is not adding 1 then doubling. -/
theorem not_comm_example :
    (Aff.comp (⟨2, 0⟩ : Aff Int) ⟨1, 1⟩).b ≠ (Aff.comp (⟨1, 1⟩ : Aff Int) ⟨2, 0⟩).b := by
  decide

/-! ## 3. The second dial s = ε²: three kinds of angle (rings) -/

section Angles
variable {R : Type} [CommRing R]

/-- Lifts U + V·ε with ε² = s multiply as (U₁U₂ + s·V₁V₂, U₁V₂ + V₁U₂). -/
def mulS (s : R) (p q : R × R) : R × R := (p.1 * q.1 + s * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- The size U² − s·V² multiplies, for every s: the radius of the polar view
    (a circle for s < 0, two lines for s = 0, a hyperbola for s > 0). -/
theorem size_mul (s U₁ V₁ U₂ V₂ : R) :
    (mulS s (U₁, V₁) (U₂, V₂)).1 * (mulS s (U₁, V₁) (U₂, V₂)).1
      - s * ((mulS s (U₁, V₁) (U₂, V₂)).2 * (mulS s (U₁, V₁) (U₂, V₂)).2)
      = (U₁ * U₁ - s * (V₁ * V₁)) * (U₂ * U₂ - s * (V₂ * V₂)) := by
  unfold mulS; simp only; constructive_ring

end Angles

/-! ## 4. The wall and the fixed point (fields) -/

section Field
variable {K : Type} [Field K]

/-- Every law map fixes −1/k. -/
theorem lawMap_fixes_wall (k a : K) (hk : k ≠ 0) : (lawMap k a).apply (-1 / k) = -1 / k := by
  unfold lawMap Aff.apply; simp only [Field.div_eq_mul_inv]
  have h := Field.mul_inv_cancel hk
  generalize k⁻¹ = j at h ⊢
  exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-a) h (by constructive_ring)

/-- The wall is where the slope is zero: the map that collapses the line to one point. -/
theorem slope_zero_at_wall (k : K) (hk : k ≠ 0) : (lawMap k (-1 / k)).slope = 0 := by
  unfold lawMap; simp only [Field.div_eq_mul_inv]
  have h := Field.mul_inv_cancel hk
  generalize k⁻¹ = j at h ⊢
  exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-1) h (by constructive_ring)

/-- And only there. -/
theorem slope_zero_iff (k a : K) (hk : k ≠ 0) : (lawMap k a).slope = 0 ↔ a = -1 / k := by
  unfold lawMap; simp only [Field.div_eq_mul_inv]
  have h := Field.mul_inv_cancel hk
  generalize k⁻¹ = j at h ⊢
  constructor
  · intro h2
    calc a = a * (k * j) := by rw [h]; constructive_ring
      _ = j * (1 + k * a) - j := by constructive_ring
      _ = -1 * j := by rw [h2]; constructive_ring
  · intro h2
    rw [h2]
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-1) h (by constructive_ring)

/-- The second dial adds a bottom row: the plane law is the map x ↦ (m·x + b)/(c·x + 1)
    with m = 1 + k·a, b = a and c = −d·a, applied to b. -/
theorem plane_law_as_map (k d a b : K) :
    ((1 + k * a) * b + a) / ((-d * a) * b + 1) = (a + b + k * a * b) / (1 - d * a * b) := by
  have h1 : (1 + k * a) * b + a = a + b + k * a * b := by constructive_ring
  have h2 : (-d * a) * b + 1 = 1 - d * a * b := by constructive_ring
  rw [h1, h2]

/-- In a field, a·b = 1 makes a the inverse of b (no case split, so no choice). -/
theorem eq_inv_of_mul_eq_one' {a b : K} (h : a * b = 1) : a = b⁻¹ := by
  have hb : b ≠ 0 := fun e => Field.zero_ne_one (α := K) (by rw [← h, e]; constructive_ring)
  calc a = a * (b * b⁻¹) := by rw [Field.mul_inv_cancel hb]; constructive_ring
    _ = (a * b) * b⁻¹ := by constructive_ring
    _ = b⁻¹ := by rw [h]; constructive_ring

/-- The inverse of a product of two nonzero numbers is the product of the inverses. -/
theorem inv_mul_of_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  (eq_inv_of_mul_eq_one' (by
    calc a⁻¹ * b⁻¹ * (a * b) = (a * a⁻¹) * (b * b⁻¹) := by constructive_ring
      _ = 1 := by rw [Field.mul_inv_cancel ha, Field.mul_inv_cancel hb]; constructive_ring)).symm

/-- The slope v = V/U of a lift composes by (v₁ + v₂)/(1 + s·v₁·v₂): turning (tangent addition) for s < 0,
    plain adding (Galileo) for s = 0, velocity addition for s > 0. Deciding whether the denominator is zero is the
    one case split; with equality decidable it needs no choice. -/
theorem slope_compose [DecidableEq K] (s U₁ V₁ U₂ V₂ : K) (h₁ : U₁ ≠ 0) (h₂ : U₂ ≠ 0) :
    (U₁ * V₂ + V₁ * U₂) / (U₁ * U₂ + s * V₁ * V₂)
      = (V₁ / U₁ + V₂ / U₂) / (1 + s * (V₁ / U₁) * (V₂ / U₂)) := by
  have a1 := Field.mul_inv_cancel h₁
  have a2 := Field.mul_inv_cancel h₂
  simp only [Field.div_eq_mul_inv]
  have hc : U₁⁻¹ * U₂⁻¹ ≠ 0 := by
    intro e; apply Field.zero_ne_one (α := K)
    calc (0 : K) = (U₁ * U₂) * (U₁⁻¹ * U₂⁻¹) := by rw [e]; constructive_ring
      _ = (U₁ * U₁⁻¹) * (U₂ * U₂⁻¹) := by constructive_ring
      _ = 1 := by rw [a1, a2]; constructive_ring
  have eN : V₁ * U₁⁻¹ + V₂ * U₂⁻¹ = (U₁ * V₂ + V₁ * U₂) * (U₁⁻¹ * U₂⁻¹) := by
    have : (U₁ * V₂ + V₁ * U₂) * (U₁⁻¹ * U₂⁻¹)
        = V₂ * U₂⁻¹ * (U₁ * U₁⁻¹) + V₁ * U₁⁻¹ * (U₂ * U₂⁻¹) := by constructive_ring
    rw [this, a1, a2]; constructive_ring
  have eD : 1 + s * (V₁ * U₁⁻¹) * (V₂ * U₂⁻¹) = (U₁ * U₂ + s * V₁ * V₂) * (U₁⁻¹ * U₂⁻¹) := by
    have : (U₁ * U₂ + s * V₁ * V₂) * (U₁⁻¹ * U₂⁻¹)
        = (U₁ * U₁⁻¹) * (U₂ * U₂⁻¹) + s * (V₁ * U₁⁻¹) * (V₂ * U₂⁻¹) := by constructive_ring
    rw [this, a1, a2]; constructive_ring
  rw [eN, eD]
  by_cases hD : U₁ * U₂ + s * V₁ * V₂ = 0
  · rw [hD, show (0 : K) * (U₁⁻¹ * U₂⁻¹) = 0 by constructive_ring, Field.inv_zero]; constructive_ring
  · rw [inv_mul_of_ne_zero hD hc]
    have hcc := Field.mul_inv_cancel hc
    calc (U₁ * V₂ + V₁ * U₂) * (U₁ * U₂ + s * V₁ * V₂)⁻¹
        = (U₁ * V₂ + V₁ * U₂) * (U₁ * U₂ + s * V₁ * V₂)⁻¹ * ((U₁⁻¹ * U₂⁻¹) * (U₁⁻¹ * U₂⁻¹)⁻¹) := by
          rw [hcc]; constructive_ring
      _ = (U₁ * V₂ + V₁ * U₂) * (U₁⁻¹ * U₂⁻¹) * ((U₁ * U₂ + s * V₁ * V₂)⁻¹ * (U₁⁻¹ * U₂⁻¹)⁻¹) := by
          constructive_ring

end Field

end SlopeIntercept
