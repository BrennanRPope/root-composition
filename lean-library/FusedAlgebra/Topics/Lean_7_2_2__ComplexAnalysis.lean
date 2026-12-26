/-
  Fused Hyperoperation Algebra: complex analysis through the circle operation (called mult-add before 1.0).
  Core Lean 4 only (no mathlib), no `sorry`. Imports the shared library's Base.

  Core Lean has no complex numbers, so a complex number is written out as a record
  ⟨re, im⟩ over any commutative ring (Int gives the Gaussian integers), and the cube
  roots of unity as Eisenstein numbers a + bω with ω² = −1 − ω.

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
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace ComplexAnalysis
open CircleOp

open scoped CircleOp

set_option linter.unusedSectionVars false

/-! ## 0. Complex numbers as records -/

structure Cx (R : Type) where
  re : R
  im : R
deriving DecidableEq

theorem Cx.ext' {R : Type} {x y : Cx R} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; dsimp only at h1 h2; subst h1; subst h2; rfl

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

namespace Cx
def one : Cx R := ⟨1, 0⟩
def zero : Cx R := ⟨0, 0⟩
def wall : Cx R := ⟨-1, 0⟩
def I : Cx R := ⟨0, 1⟩
def add (z w : Cx R) : Cx R := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : Cx R) : Cx R := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cx R) : Cx R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
/-- Squared length |z|². -/
def normSq (z : Cx R) : R := z.re * z.re + z.im * z.im
/-- The complex circle operation z ◯ w = z + w + zw. -/
def ma (z w : Cx R) : Cx R := add (add z w) (mul z w)
/-- n copies of z under the complex circle operation. -/
def mpowC (z : Cx R) : Nat → Cx R
  | 0 => zero
  | n + 1 => ma (mpowC z n) z
end Cx

open Cx

/-- i · i = −1: the shared complex record over any commutative ring (the quarter turn twice is the
    half turn, the wall). -/
theorem I_mul_I : mul (I : Cx R) I = wall := by
  apply Cx.ext' <;> simp only [mul, I, wall] <;> constructive_ring

/-! ## 1. A spin and a stretch about the wall -/

/-- The lift on the complex plane. -/
theorem ma_lift (z w : Cx R) : add one (ma z w) = mul (add one z) (add one w) := by
  apply Cx.ext' <;> simp only [ma, add, mul, one] <;> constructive_ring

theorem ma_comm (z w : Cx R) : ma z w = ma w z := by
  apply Cx.ext' <;> simp only [ma, add, mul] <;> constructive_ring

theorem ma_assoc (z w u : Cx R) : ma (ma z w) u = ma z (ma w u) := by
  apply Cx.ext' <;> simp only [ma, add, mul] <;> constructive_ring

theorem ma_zero (z : Cx R) : ma z zero = z := by
  apply Cx.ext' <;> simp only [ma, add, mul, zero] <;> constructive_ring

/-- The wall −1 absorbs: it is the fixed point of every map z ↦ z ◯ w. -/
theorem wall_fixed (w : Cx R) : ma wall w = wall := by
  apply Cx.ext' <;> simp only [ma, add, mul, wall] <;> constructive_ring

/-- Seen from the wall, z ↦ z ◯ w is multiplication by 1 + w: a spin and a stretch. -/
theorem spin_about_wall (z w : Cx R) :
    sub (ma z w) wall = mul (add one w) (sub z wall) := by
  apply Cx.ext' <;> simp only [ma, add, sub, mul, one, wall] <;> constructive_ring

/-- The step from z to z ◯ w is the vector w turned and stretched by 1 + z
    (so triangle (−1, 0, w) and triangle (−1, z, z ◯ w) are similar). -/
theorem step_is_turned_w (z w : Cx R) : sub (ma z w) z = mul (add one z) w := by
  apply Cx.ext' <;> simp only [ma, add, sub, mul, one] <;> constructive_ring

/-- Lengths multiply (Brahmagupta–Fibonacci two-square identity). -/
theorem normSq_mul (z w : Cx R) : normSq (mul z w) = normSq z * normSq w := by
  simp only [normSq, mul]; constructive_ring

/-- Squared distances from the wall multiply under the circle operation. -/
theorem wall_distance_mul (z w : Cx R) :
    normSq (add one (ma z w)) = normSq (add one z) * normSq (add one w) := by
  rw [ma_lift, normSq_mul]

/-- The circle |1 + z| = 1 (centre the wall, through 0) is closed under the circle operation. -/
theorem circle_closed (z w : Cx R) (hz : normSq (add one z) = 1) (hw : normSq (add one w) = 1) :
    normSq (add one (ma z w)) = 1 := by
  rw [wall_distance_mul, hz, hw]; constructive_ring

/-- The same circle as an equation: 2x + x² + y² = 0, the k = 1 rotation condition of
    the linear-algebra page. -/
theorem circle_equation (z : Cx R) :
    normSq (add one z) - 1 = 2 * z.re + (z.re * z.re + z.im * z.im) := by
  simp only [normSq, add, one]; constructive_ring

/-! ## 2. Affine maps that fix the wall -/

/-- An affine map z ↦ αz + β that fixes −1 is the circle operation by α − 1. -/
theorem affine_fixing_wall (α β z : R) (h : α * (-1) + β = -1) : α * z + β = z ◯ (α - 1) := by
  apply eq_circ_of_one_add_eq_mul
  calc 1 + (α * z + β) = 1 + α * z + (α * (-1) + β) + α := by constructive_ring
    _ = (1 + z) * (1 + (α - 1)) := by rw [h]; constructive_ring

/-- Composing two of them combines their parameters by the circle operation. -/
theorem affine_compose (z c d : R) : (z ◯ c) ◯ d = z ◯ (c ◯ d) := circ_assoc z c d

/-! ## 3. Circle roots of zero -/

/-- If ζⁿ = 1 then ζ − 1 is an n-th circle root of 0. -/
theorem mroot_of_unity (ζ : R) (n : Nat) (h : ζ ^ n = 1) : mpow (ζ - 1) n = 0 := by
  rw [mpow_eq]
  have e : (1 + (ζ - 1)) = ζ := by constructive_ring
  rw [e, h]; constructive_ring

/-- n = 4: i − 1 combined by the circle operation four times is 0 (any commutative ring). -/
theorem gauss_root_four : mpowC (⟨-1, 1⟩ : Cx R) 4 = zero := by
  apply Cx.ext' <;> simp only [mpowC, ma, add, mul, zero] <;> constructive_ring

/-- …but not before: twice gives −2, three times gives −1 − i (on the integers). -/
theorem gauss_root_steps :
    mpowC (⟨-1, 1⟩ : Cx Int) 2 = ⟨-2, 0⟩ ∧ mpowC (⟨-1, 1⟩ : Cx Int) 3 = ⟨-1, -1⟩ := by
  decide

/-- The four roots of the square combine by the circle operation to −2 (even n). -/
theorem gauss_roots_total :
    ma (ma (ma (zero : Cx Int) ⟨-1, 1⟩) ⟨-2, 0⟩) ⟨-1, -1⟩ = ⟨-2, 0⟩ := by decide

/-- All four lie on the circle |1 + z| = 1. -/
theorem gauss_roots_on_circle :
    normSq (add one (⟨-1, 1⟩ : Cx Int)) = 1 ∧ normSq (add one (⟨-2, 0⟩ : Cx Int)) = 1 ∧
    normSq (add one (⟨-1, -1⟩ : Cx Int)) = 1 ∧ normSq (add one (zero : Cx Int)) = 1 := by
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

/-- A Möbius map in projective form [[α, β], [γ, δ]]. -/
structure Mob (R : Type) where
  α : R
  β : R
  γ : R
  δ : R

omit [Lean.Grind.CommRing R] in
theorem Mob.ext' {x y : Mob R} (h1 : x.α = y.α) (h2 : x.β = y.β) (h3 : x.γ = y.γ)
    (h4 : x.δ = y.δ) : x = y := by
  cases x; cases y; dsimp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl

def Mob.comp (x y : Mob R) : Mob R :=
  ⟨x.α * y.α + x.β * y.γ, x.α * y.β + x.β * y.δ, x.γ * y.α + x.δ * y.γ, x.γ * y.β + x.δ * y.δ⟩

/-- Translation by the point N/D of the operation (p, q): b ↦ F(N/D, b). -/
def trans (p q N D : R) : Mob R := ⟨D + p * N, N, -(q * N), D⟩

/-- Translations compose by the operation itself: T(a)∘T(b) = T(a + b + p·ab over 1 − q·ab). -/
theorem trans_compose (p q a b : R) :
    Mob.comp (trans p q a 1) (trans p q b 1) = trans p q (a + b + p * a * b) (1 - q * a * b) := by
  apply Mob.ext' <;> simp only [Mob.comp, trans] <;> constructive_ring

/-- det T(a) is the wall polynomial: the translation degenerates exactly at a wall. -/
theorem trans_det (p q a : R) :
    (trans p q a 1).α * (trans p q a 1).δ - (trans p q a 1).β * (trans p q a 1).γ
      = 1 + p * a + q * a * a := by
  simp only [trans]; constructive_ring

/-- tr² − 4·det = N²(p² − 4q): the discriminant alone sets every translation's type. -/
theorem trans_type (p q N D : R) :
    ((trans p q N D).α + (trans p q N D).δ) * ((trans p q N D).α + (trans p q N D).δ)
      - 4 * ((trans p q N D).α * (trans p q N D).δ - (trans p q N D).β * (trans p q N D).γ)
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
/-! ## 4b. Complex numbers form a commutative ring

The record's sums and products, with negation, numerals and powers, satisfy every ring law, so `Cx R` is a
`Lean.Grind.CommRing` whenever `R` is: `z + w`, `z * w` and `constructive_ring` work on complex numbers as on any
ring. Each law is the matching law of the parts, checked by `constructive_ring`; nothing reaches `Classical.choice`.
Conjugation flips the imaginary part; a number times its conjugate is its squared size. -/

section CxRing
variable {R : Type} [Lean.Grind.CommRing R]
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

namespace Cx
instance : Add (Cx R) := ⟨add⟩
instance : Mul (Cx R) := ⟨mul⟩
instance : Neg (Cx R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Cx R) := ⟨sub⟩
instance : NatCast (Cx R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Cx R) := ⟨fun i => ⟨i, 0⟩⟩
instance (n : Nat) : OfNat (Cx R) n := ⟨⟨OfNat.ofNat n, 0⟩⟩
/-- Whole powers by repeated products. -/
def npow (z : Cx R) : Nat → Cx R
  | 0 => one
  | n + 1 => mul (npow z n) z
instance : HPow (Cx R) Nat (Cx R) := ⟨npow⟩
instance : SMul Nat (Cx R) := ⟨fun n z => mul (n : Cx R) z⟩
instance : SMul Int (Cx R) := ⟨fun i z => mul (i : Cx R) z⟩

/-- The real part of a sum. -/
theorem add_re' (z w : Cx R) : (z + w).re = z.re + w.re := rfl
/-- The imaginary part of a sum. -/
theorem add_im' (z w : Cx R) : (z + w).im = z.im + w.im := rfl
/-- The real part of a product. -/
theorem mul_re' (z w : Cx R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
/-- The imaginary part of a product. -/
theorem mul_im' (z w : Cx R) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- **Complex numbers are a commutative ring** whenever their parts are: every law is the parts' law. -/
instance commRing : CommRing (Cx R) where
  add_zero z := Cx.ext' (by show z.re + 0 = z.re; constructive_ring) (by show z.im + 0 = z.im; constructive_ring)
  add_comm z w := Cx.ext' (by show z.re + w.re = w.re + z.re; constructive_ring) (by show z.im + w.im = w.im + z.im; constructive_ring)
  add_assoc z w u := Cx.ext' (by show z.re + w.re + u.re = z.re + (w.re + u.re); constructive_ring)
    (by show z.im + w.im + u.im = z.im + (w.im + u.im); constructive_ring)
  mul_assoc z w u := Cx.ext'
    (by show (z.re * w.re - z.im * w.im) * u.re - (z.re * w.im + z.im * w.re) * u.im =
          z.re * (w.re * u.re - w.im * u.im) - z.im * (w.re * u.im + w.im * u.re); constructive_ring)
    (by show (z.re * w.re - z.im * w.im) * u.im + (z.re * w.im + z.im * w.re) * u.re =
          z.re * (w.re * u.im + w.im * u.re) + z.im * (w.re * u.re - w.im * u.im); constructive_ring)
  mul_one z := Cx.ext' (by show z.re * 1 - z.im * 0 = z.re; constructive_ring) (by show z.re * 0 + z.im * 1 = z.im; constructive_ring)
  one_mul z := Cx.ext' (by show 1 * z.re - 0 * z.im = z.re; constructive_ring) (by show 1 * z.im + 0 * z.re = z.im; constructive_ring)
  left_distrib z w u := Cx.ext'
    (by show z.re * (w.re + u.re) - z.im * (w.im + u.im) = (z.re * w.re - z.im * w.im) + (z.re * u.re - z.im * u.im); constructive_ring)
    (by show z.re * (w.im + u.im) + z.im * (w.re + u.re) = (z.re * w.im + z.im * w.re) + (z.re * u.im + z.im * u.re); constructive_ring)
  right_distrib z w u := Cx.ext'
    (by show (z.re + w.re) * u.re - (z.im + w.im) * u.im = (z.re * u.re - z.im * u.im) + (w.re * u.re - w.im * u.im); constructive_ring)
    (by show (z.re + w.re) * u.im + (z.im + w.im) * u.re = (z.re * u.im + z.im * u.re) + (w.re * u.im + w.im * u.re); constructive_ring)
  zero_mul z := Cx.ext' (by show 0 * z.re - 0 * z.im = 0; constructive_ring) (by show 0 * z.im + 0 * z.re = 0; constructive_ring)
  mul_zero z := Cx.ext' (by show z.re * 0 - z.im * 0 = 0; constructive_ring) (by show z.re * 0 + z.im * 0 = 0; constructive_ring)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Cx.ext' (Semiring.ofNat_succ n) (by show (0 : R) = 0 + 0; constructive_ring)
  neg_add_cancel z := Cx.ext' (by show -z.re + z.re = 0; constructive_ring) (by show -z.im + z.im = 0; constructive_ring)
  sub_eq_add_neg z w := Cx.ext' (by show z.re - w.re = z.re + -w.re; constructive_ring) (by show z.im - w.im = z.im + -w.im; constructive_ring)
  neg_zsmul i z := Cx.ext'
    (by show ((-i : Int) : R) * z.re - 0 * z.im = -((i : R) * z.re - 0 * z.im); rw [Ring.intCast_neg]; constructive_ring)
    (by show ((-i : Int) : R) * z.im + 0 * z.re = -((i : R) * z.im + 0 * z.re); rw [Ring.intCast_neg]; constructive_ring)
  zsmul_natCast_eq_nsmul n z := Cx.ext'
    (by show ((n : Int) : R) * z.re - 0 * z.im = (n : R) * z.re - 0 * z.im; rw [Ring.intCast_natCast])
    (by show ((n : Int) : R) * z.im + 0 * z.re = (n : R) * z.im + 0 * z.re; rw [Ring.intCast_natCast])
  intCast_ofNat n := Cx.ext' (Ring.intCast_ofNat n) rfl
  intCast_neg i := Cx.ext' (Ring.intCast_neg i) (by show (0 : R) = -0; constructive_ring)
  mul_comm z w := Cx.ext' (by show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; constructive_ring)
    (by show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; constructive_ring)
  ofNat_eq_natCast n := Cx.ext' (Semiring.ofNat_eq_natCast n) rfl

/-- **Complex conjugate**: the mirror across the real line, ⟨re, −im⟩.
    Plain words: flip the picture top to bottom; the real line stays put.
    Formal: conj ⟨a, b⟩ = ⟨a, −b⟩. Standard terms: complex conjugation (z̄, z*). -/
def conj (z : Cx R) : Cx R := ⟨z.re, -z.im⟩

/-- A real number as a complex number, ⟨r, 0⟩. -/
def ofReal (r : R) : Cx R := ⟨r, 0⟩

/-- A number times its mirror is its squared size, a real number: z·z̄ = |z|². -/
theorem mul_conj (z : Cx R) : z * conj z = ofReal (normSq z) := Cx.ext'
  (by show z.re * z.re - z.im * -z.im = z.re * z.re + z.im * z.im; constructive_ring)
  (by show z.re * -z.im + z.im * z.re = 0; constructive_ring)

/-- Mirroring twice gives the number back. -/
theorem conj_conj (z : Cx R) : conj (conj z) = z := Cx.ext' rfl (by show -(-z.im) = z.im; constructive_ring)

/-- The mirror of a product is the product of the mirrors. -/
theorem conj_mul (z w : Cx R) : conj (z * w) = conj z * conj w := Cx.ext'
  (by show z.re * w.re - z.im * w.im = z.re * w.re - -z.im * -w.im; constructive_ring)
  (by show -(z.re * w.im + z.im * w.re) = z.re * -w.im + -z.im * w.re; constructive_ring)

/-- The mirror of a sum is the sum of the mirrors. -/
theorem conj_add (z w : Cx R) : conj (z + w) = conj z + conj w := Cx.ext' rfl
  (by show -(z.im + w.im) = -z.im + -w.im; constructive_ring)

/-- The quarter turn squares to −1 in the ring's own notation: i·i = −1. -/
theorem I_mul_I_eq_neg_one : (I : Cx R) * I = -1 := Cx.ext'
  (by show (0 : R) * 0 - 1 * 1 = -1; constructive_ring) (by show (0 : R) * 1 + 1 * 0 = -0; constructive_ring)

/-- Every complex number is its real part plus i times its imaginary part: z = re + i·im. -/
theorem eq_ofReal_add_I_mul (z : Cx R) : z = ofReal z.re + I * ofReal z.im := Cx.ext'
  (by show z.re = z.re + (0 * z.im - 1 * 0); constructive_ring)
  (by show z.im = 0 + (0 * 0 + 1 * z.im); constructive_ring)
end Cx

/-! ### The unit circle

The complex values of length one, with multiplying: turns, and nothing else. -/

/-- **The unit circle**: the complex values of squared length one, over any commutative ring.
    Plain words: turns without a stretch. Multiplying two is one turn after another.
    Formal: {z : Cx R // |z|² = 1} with the product of `Cx R`. Standard terms: the circle group, U(1), unit complex numbers. -/
def UnitCircle (R : Type) [CommRing R] : Type := { z : Cx R // Cx.normSq z = 1 }

namespace UnitCircle

theorem ext {a b : UnitCircle R} (same : a.1 = b.1) : a = b := Subtype.ext same

/-- One turn after another. -/
instance : Mul (UnitCircle R) := ⟨fun a b => ⟨a.1 * b.1, (normSq_mul a.1 b.1).trans (by rw [a.2, b.2]; constructive_ring)⟩⟩

/-- No turn. -/
instance : One (UnitCircle R) := ⟨⟨1, by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring⟩⟩

/-- The turn undone: the mirror image across the real line. -/
instance : Inv (UnitCircle R) := ⟨fun a => ⟨Cx.conj a.1, Eq.trans (show a.1.re * a.1.re + -a.1.im * -a.1.im = a.1.re * a.1.re + a.1.im * a.1.im by constructive_ring) a.2⟩⟩

theorem mul_assoc (a b c : UnitCircle R) : a * b * c = a * (b * c) := ext (by show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1); constructive_ring)
theorem mul_comm (a b : UnitCircle R) : a * b = b * a := ext (by show a.1 * b.1 = b.1 * a.1; constructive_ring)
theorem mul_one (a : UnitCircle R) : a * 1 = a := ext (by show a.1 * 1 = a.1; constructive_ring)
theorem one_mul (a : UnitCircle R) : 1 * a = a := (mul_comm 1 a).trans (mul_one a)
theorem mul_inv_cancel (a : UnitCircle R) : a * a⁻¹ = 1 := ext (by show a.1 * Cx.conj a.1 = 1; rw [Cx.mul_conj, a.2]; rfl)
theorem inv_mul_cancel (a : UnitCircle R) : a⁻¹ * a = 1 := (mul_comm _ a).trans (mul_inv_cancel a)
theorem inv_one : (1 : UnitCircle R)⁻¹ = 1 := (one_mul _).symm.trans (mul_inv_cancel 1)
theorem inv_inv (a : UnitCircle R) : a⁻¹⁻¹ = a := ext (Cx.conj_conj a.1)
theorem mul_inv (a b : UnitCircle R) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := ext (Cx.conj_mul a.1 b.1)

/-- A turn and the same turn undone drop out. -/
theorem mul_inv_cancel_right (a b : UnitCircle R) : a * b * b⁻¹ = a := by rw [mul_assoc, mul_inv_cancel, mul_one]

theorem mul_right_cancel {a b : UnitCircle R} (c : UnitCircle R) (same : a * c = b * c) : a = b := by rw [← mul_inv_cancel_right a c, same, mul_inv_cancel_right]

/-- The quarter turn, i. -/
def quarterTurn : UnitCircle R := ⟨⟨0, 1⟩, by show (0 : R) * 0 + 1 * 1 = 1; constructive_ring⟩

end UnitCircle
end CxRing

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
