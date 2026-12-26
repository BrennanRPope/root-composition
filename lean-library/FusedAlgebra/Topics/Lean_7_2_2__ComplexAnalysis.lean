/-
  Fused Hyperoperation Algebra: complex analysis through the circle operation (called mult-add before 1.0).
  Core Lean 4 only (no mathlib), no `sorry`. Imports the shared library's Base.

  A complex number is the library's own, `CircleOp.ComplexNumber` (page 7.2.2, in Foundations):
  its two parts over any commutative ring (Int gives the Gaussian integers). The cube
  roots of unity are Eisenstein numbers a + bω with ω² = −1 − ω.

    1. The circle operation on the complex plane is a spin and a stretch about the wall −1:
       1 + (z ◯ w) = (1 + w)(1 + z), the step z ↦ z ◯ w is the vector w turned by 1 + z,
       squared distance from the wall multiplies, the circle |1 + z| = 1 is closed.
    2. Affine maps that fix −1 are exactly the maps z ↦ z ◯ c.
    3. Circle roots of 0: if ζⁿ = 1 then (ζ − 1)^(◯n) = 0. Worked: the square n = 4 in
       the Gaussian integers and the triangle n = 3 in the Eisenstein integers.
    4. Möbius: the landscape law F(a,b) = (a + b + p·ab)/(1 − q·ab) in projective form.
       Translation matrices compose; det = wall polynomial; tr² − 4·det = a²(p² − 4q);
       the fixed points of every translation are the walls; two walls → multiplication
       (Cayley for the tan law), one double wall → addition.
    5. Products: a circle-operation fold hits the wall iff one piece does (Int), and the fold of
       the pieces is bounded by the fold of their sizes (Moves.Fraction), the inequality behind
       Weierstrass's convergence test.
    6. Tate gluing (1 + a) ~ q(1 + a) respects the circle operation.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_2_2__ComplexAnalysis.lean; merged unchanged; no exact twins.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace ComplexAnalysis
open CircleOp
open ComplexNumber

open scoped CircleOp

set_option linter.unusedSectionVars false

/-! ## 0. The operation on complex numbers -/

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

namespace Cx
/-- The complex circle operation z ◯ w = z + w + zw. -/
def ma (z w : ComplexNumber R) : ComplexNumber R := add (add z w) (mul z w)
/-- n copies of z under the complex circle operation. -/
def mpowC (z : ComplexNumber R) : Nat → ComplexNumber R
  | 0 => zero
  | n + 1 => ma (mpowC z n) z
end Cx

open Cx

/-! ## 1. A spin and a stretch about the wall -/

/-- The lift on the complex plane. -/
theorem ma_lift (z w : ComplexNumber R) : add one (ma z w) = mul (add one z) (add one w) := by
  apply ComplexNumber.ext <;> simp only [ma, add, mul, one] <;> constructive_ring

theorem ma_comm (z w : ComplexNumber R) : ma z w = ma w z := by
  apply ComplexNumber.ext <;> simp only [ma, add, mul] <;> constructive_ring

theorem ma_assoc (z w u : ComplexNumber R) : ma (ma z w) u = ma z (ma w u) := by
  apply ComplexNumber.ext <;> simp only [ma, add, mul] <;> constructive_ring

theorem ma_zero (z : ComplexNumber R) : ma z zero = z := by
  apply ComplexNumber.ext <;> simp only [ma, add, mul, zero] <;> constructive_ring

/-- The wall −1 absorbs: it is the fixed point of every map z ↦ z ◯ w. -/
theorem wall_fixed (w : ComplexNumber R) : ma wall w = wall := by
  apply ComplexNumber.ext <;> simp only [ma, add, mul, wall] <;> constructive_ring

/-- Seen from the wall, z ↦ z ◯ w is multiplication by 1 + w: a spin and a stretch. -/
theorem spin_about_wall (z w : ComplexNumber R) :
    sub (ma z w) wall = mul (add one w) (sub z wall) := by
  apply ComplexNumber.ext <;> simp only [ma, add, sub, mul, one, wall] <;> constructive_ring

/-- The step from z to z ◯ w is the vector w turned and stretched by 1 + z
    (so triangle (−1, 0, w) and triangle (−1, z, z ◯ w) are similar). -/
theorem step_is_turned_w (z w : ComplexNumber R) : sub (ma z w) z = mul (add one z) w := by
  apply ComplexNumber.ext <;> simp only [ma, add, sub, mul, one] <;> constructive_ring

/-- Squared distances from the wall multiply under the circle operation. -/
theorem wall_distance_mul (z w : ComplexNumber R) :
    squaredNorm (add one (ma z w)) = squaredNorm (add one z) * squaredNorm (add one w) := by
  rw [ma_lift, squaredNorm_mul]

/-- The circle |1 + z| = 1 (centre the wall, through 0) is closed under the circle operation. -/
theorem circle_closed (z w : ComplexNumber R) (hz : squaredNorm (add one z) = 1) (hw : squaredNorm (add one w) = 1) :
    squaredNorm (add one (ma z w)) = 1 := by
  rw [wall_distance_mul, hz, hw]; constructive_ring

/-- The same circle as an equation: 2x + x² + y² = 0, the k = 1 rotation condition of
    the linear-algebra page. -/
theorem circle_equation (z : ComplexNumber R) :
    squaredNorm (add one z) - 1 = 2 * z.re + (z.re * z.re + z.im * z.im) := by
  simp only [squaredNorm, add, one]; constructive_ring

/-! ## 2. Affine maps that fix the wall -/

/-- An affine map z ↦ αz + β that fixes −1 is the circle operation by α − 1. -/
theorem affine_fixing_wall (α β z : R) (h : α * (-1) + β = -1) : α * z + β = z ◯ (α - 1) := by
  apply eq_circ_of_one_add_eq_mul
  calc 1 + (α * z + β) = 1 + α * z + (α * (-1) + β) + α := by constructive_ring
    _ = (1 + z) * (1 + (α - 1)) := by rw [h]; constructive_ring

-- `affine_compose` (composing two of them combines their parameters by the circle operation): same statement as
-- `CircleOp.circ_assoc`, kept there (one proof per fact, Dec 26, 2026).

/-! ## 3. Circle roots of zero -/

/-- If ζⁿ = 1 then ζ − 1 is an n-th circle root of 0. -/
theorem mroot_of_unity (ζ : R) (n : Nat) (h : ζ ^ n = 1) : mpow (ζ - 1) n = 0 := by
  rw [mpow_eq]
  have e : (1 + (ζ - 1)) = ζ := by constructive_ring
  rw [e, h]; constructive_ring

/-- n = 4: i − 1 combined by the circle operation four times is 0 (any commutative ring). -/
theorem gauss_root_four : mpowC (⟨-1, 1⟩ : ComplexNumber R) 4 = zero := by
  apply ComplexNumber.ext <;> simp only [mpowC, ma, add, mul, zero] <;> constructive_ring

/-- …but not before: twice gives −2, three times gives −1 − i (on the integers). -/
theorem gauss_root_steps :
    mpowC (⟨-1, 1⟩ : ComplexNumber Int) 2 = ⟨-2, 0⟩ ∧ mpowC (⟨-1, 1⟩ : ComplexNumber Int) 3 = ⟨-1, -1⟩ := by
  decide

/-- The four roots of the square combine by the circle operation to −2 (even n). -/
theorem gauss_roots_total :
    ma (ma (ma (zero : ComplexNumber Int) ⟨-1, 1⟩) ⟨-2, 0⟩) ⟨-1, -1⟩ = ⟨-2, 0⟩ := by decide

/-- All four lie on the circle |1 + z| = 1. -/
theorem gauss_roots_on_circle :
    squaredNorm (add one (⟨-1, 1⟩ : ComplexNumber Int)) = 1 ∧ squaredNorm (add one (⟨-2, 0⟩ : ComplexNumber Int)) = 1 ∧
    squaredNorm (add one (⟨-1, -1⟩ : ComplexNumber Int)) = 1 ∧ squaredNorm (add one (zero : ComplexNumber Int)) = 1 := by
  decide

/-- Eisenstein numbers a + bω with ω² = −1 − ω. -/
structure Eis (R : Type) where
  a : R
  b : R

omit [Lean.Grind.CommRing R] in
theorem Eis.ext' {x y : Eis R} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; dsimp only at h1 h2; subst h1; subst h2; rfl

namespace Eis
def zero : Eis R := ⟨0, 0⟩
def add (x y : Eis R) : Eis R := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : Eis R) : Eis R := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def ma (x y : Eis R) : Eis R := add (add x y) (mul x y)
end Eis

/-- ω really is a cube root of 1: ω·ω·ω = 1. -/
theorem omega_cubed : Eis.mul (Eis.mul (⟨0, 1⟩ : Eis R) ⟨0, 1⟩) ⟨0, 1⟩ = ⟨1, 0⟩ := by
  apply Eis.ext' <;> simp only [Eis.mul] <;> constructive_ring

/-- n = 3: ω − 1 combined by the circle operation three times is 0. -/
theorem eis_root_three :
    Eis.ma (Eis.ma (⟨-1, 1⟩ : Eis R) ⟨-1, 1⟩) ⟨-1, 1⟩ = Eis.zero := by
  apply Eis.ext' <;> simp only [Eis.ma, Eis.add, Eis.mul, Eis.zero] <;> constructive_ring

/-- The three roots 0, ω − 1, ω² − 1 = −2 − ω combine by the circle operation to 0 (odd n). -/
theorem eis_roots_total : Eis.ma (Eis.ma (Eis.zero : Eis R) ⟨-1, 1⟩) ⟨-2, -1⟩ = Eis.zero := by
  apply Eis.ext' <;> simp only [Eis.ma, Eis.add, Eis.mul, Eis.zero] <;> constructive_ring

/-! ## 4. Möbius: the landscape laws -/

/-- The fixed points of b ↦ F(a,b) solve a·(1 + p·b + q·b²) = 0: the walls, for every a. -/
theorem fixed_points_are_walls (p q a b : R) :
    (a + b + p * a * b) - b * (1 - q * a * b) = a * (1 + p * b + q * b * b) := by constructive_ring

/-- Translation by the point N/D of the operation (p, q): b ↦ F(N/D, b). A Möbius map b ↦ (α·b + β)/(γ·b + δ) in
projective form is the matrix [[α, β], [γ, δ]], and doing one after another is the matrix product. -/
def trans (p q N D : R) : TwoByTwoMatrix R := ⟨D + p * N, N, -(q * N), D⟩

/-- Translations compose by the operation itself: T(a)∘T(b) = T(a + b + p·ab over 1 − q·ab). -/
theorem trans_compose (p q a b : R) :
    TwoByTwoMatrix.mul (trans p q a 1) (trans p q b 1) = trans p q (a + b + p * a * b) (1 - q * a * b) := by
  apply TwoByTwoMatrix.ext <;> simp only [TwoByTwoMatrix.mul, trans] <;> constructive_ring

/-- det T(a) is the wall polynomial: the translation degenerates exactly at a wall. -/
theorem trans_det (p q a : R) :
    (trans p q a 1).topLeft * (trans p q a 1).bottomRight - (trans p q a 1).topRight * (trans p q a 1).bottomLeft
      = 1 + p * a + q * a * a := by
  simp only [trans]; constructive_ring

/-- tr² − 4·det = N²(p² − 4q): the discriminant alone sets every translation's type. -/
theorem trans_type (p q N D : R) :
    ((trans p q N D).topLeft + (trans p q N D).bottomRight) * ((trans p q N D).topLeft + (trans p q N D).bottomRight)
      - 4 * ((trans p q N D).topLeft * (trans p q N D).bottomRight - (trans p q N D).topRight * (trans p q N D).bottomLeft)
      = N * N * (p * p - 4 * q) := by
  simp only [trans]; constructive_ring

/-- Two walls (reciprocals r₁, r₂, so p = −(r₁ + r₂), q = r₁r₂): ζ(x) = (1 − r₁x)/(1 − r₂x)
    turns the operation into multiplication. Cross-multiplied, with F = N/D. -/
theorem two_walls_lift (r1 r2 a b : R) :
    let N := a + b + (-(r1 + r2)) * a * b
    let D := 1 - r1 * r2 * a * b
    (D - r1 * N) * ((1 - r2 * a) * (1 - r2 * b)) = ((1 - r1 * a) * (1 - r1 * b)) * (D - r2 * N) := by
  intro N D; simp only [N, D]; constructive_ring

/-- The circle operation is the case of one wall at −1 and the other at infinity (r₁ = −1, r₂ = 0). -/
theorem two_walls_circ (a b : R) :
    let N := a + b + (-((-1) + 0)) * a * b
    (1 - (-1) * N) = (1 - (-1) * a) * (1 - (-1) * b) := by
  intro N; simp only [N]; constructive_ring

/-- Cayley: the tan law (p, q) = (0, 1) has walls ±i, and (1 + i·x)/(1 − i·x) multiplies. -/
theorem cayley_tan (i a b : R) (hi : i * i = -1) :
    let N := a + b
    let D := 1 - a * b
    (D + i * N) * ((1 - i * a) * (1 - i * b)) = ((1 + i * a) * (1 + i * b)) * (D - i * N) := by
  intro N D; simp only [N, D]
  -- the two sides differ by (i² + 1) · 2abi(a + b), which is 0
  have e : (1 - a * b + i * (a + b)) * ((1 - i * a) * (1 - i * b)) + -(((1 + i * a) * (1 + i * b)) * (1 - a * b - i * (a + b)))
      = (i * i + 1) * (2 * a * b * i * (a + b)) := by constructive_ring
  rw [hi, show ((-1 : R) + 1) * (2 * a * b * i * (a + b)) = 0 by constructive_ring] at e
  exact OrderedFieldFacts.eq_of_sub_eq_zero e

/-- One double wall (p = 2c, q = c²): ψ(x) = x/(1 + cx) turns the operation into addition. -/
theorem double_wall_adds (c a b : R) :
    let N := a + b + 2 * c * a * b
    let D := 1 - c * c * a * b
    N * ((1 + c * a) * (1 + c * b)) = (D + c * N) * (a * (1 + c * b) + b * (1 + c * a)) := by
  intro N D; simp only [N, D]; constructive_ring

end Ring
/-! ## 5. Products: wall hits and the size bound -/

section Products
variable {R : Type} [Lean.Grind.CommRing R]

/-- If one piece sits on the wall, the whole fold sits on the wall. -/
theorem fold_wall_of_mem (l : List R) (h : (-1 : R) ∈ l) : foldCirc l = -1 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [foldCirc_append]
  show foldCirc s ◯ ((-1) ◯ foldCirc t) = -1
  rw [neg_one_absorbs, circ_comm, neg_one_absorbs]

end Products

theorem prodL_eq_zero_int (l : List Int) (h : prodL l = 0) : (0 : Int) ∈ l :=
  Moves.mem_of_prodL_eq_zero (by decide) (fun _ _ => Int.mul_eq_zero.mp) h

/-- On the integers the converse holds too: a fold hits the wall only if a piece does
    (the zeros of a product are the zeros of its factors). -/
theorem fold_wall_iff_int (l : List Int) : foldCirc l = -1 ↔ (-1 : Int) ∈ l := by
  constructor
  · intro h
    have hl := slope_of_circ_aggregate_equal_product_of_slopes l
    rw [h] at hl
    have h0 : prodL (l.map (fun x => 1 + x)) = 0 := by rw [← hl]; decide
    have hm := prodL_eq_zero_int _ h0
    rcases List.mem_map.mp hm with ⟨x, hx, hx0⟩
    have : x = -1 := by constructive_linarith
    rw [← this]; exact hx
  · exact fold_wall_of_mem l

/-- The size bound for one corner: if |a| ≤ A and |b| ≤ B then |a ◯ b| ≤ A ◯ B. -/
theorem corner_bound (a b A B : Moves.Fraction) (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A ◯ B) ≤ a ◯ b ∧ a ◯ b ≤ A ◯ B := by
  have p1 : 0 ≤ (A - a) * (B + b) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  have p2 : 0 ≤ (A + a) * (B - b) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  have p3 : 0 ≤ (A - a) * (B - b) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  have p4 : 0 ≤ (A + a) * (B + b) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  unfold circ
  constructor <;> constructive_linarith

/-- Sizes are never negative under the circle operation of sizes. -/
theorem size_nonneg (A B : Moves.Fraction) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A ◯ B := by
  have := OrderedFieldFacts.mul_nonneg hA hB
  unfold circ; constructive_linarith

/-- a stays between −b and b, and composing keeps that: `corner_bound` as a relation that carry walks with (page 9.2.5.9). -/
def within : Moves.CompositionCompatibleRelation (circK (1 : Moves.Fraction)) 0 (circK (1 : Moves.Fraction)) 0 where
  rel a b := -b ≤ a ∧ a ≤ b
  identity := by constructor <;> constructive_linarith
  composition h h' := by rw [circK_one, circK_one]; exact corner_bound _ _ _ _ h.1 h.2 h'.1 h'.2

/-- Weierstrass's bound: the fold of the pieces is bounded by the fold of their sizes,
    |(a₁ ◯ … ◯ aₙ)| ≤ |a₁| ◯ … ◯ |aₙ| = ∏(1 + |aᵢ|) − 1. -/
theorem fold_bound : ∀ (l : List (Moves.Fraction × Moves.Fraction)), (∀ x ∈ l, -x.2 ≤ x.1 ∧ x.1 ≤ x.2) →
    -(foldCirc (l.map Prod.snd)) ≤ foldCirc (l.map Prod.fst) ∧
      foldCirc (l.map Prod.fst) ≤ foldCirc (l.map Prod.snd) := by
  intro l h
  have c := within.fold Prod.fst Prod.snd l h
  rw [aggregate_one_eq_foldCirc, aggregate_one_eq_foldCirc] at c; exact c

/-! ## 6. Tate gluing -/

/-- Gluing (1 + a) ~ q(1 + a) respects the circle operation, so the punctured plane folds into a torus. -/
theorem tate_glue {R : Type} [Lean.Grind.CommRing R] (q a a' b : R) (h : 1 + a' = q * (1 + a)) :
    1 + (a' ◯ b) = q * (1 + (a ◯ b)) := by
  rw [slope_of_circ_equal_product_of_slopes, slope_of_circ_equal_product_of_slopes, h]; constructive_ring

end ComplexAnalysis
