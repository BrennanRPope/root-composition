/-
  Fused Hyperoperation Algebra and the dark sector: the exact statements behind the page.
  Core Lean 4 only (no mathlib), no `sorry`.

  circ a b = a + b + a*b = (1+a)(1+b) - 1        (rung 2, the circle operation (called mult-add before 1.0))
  fexp a b = (1+a)^(1+b) - 1                      (rung 3, fused exponent)

  LIBRARY NOTE: the circle operation, the circle power and the fused exponent come from FusedAlgebra.Lean_0_1__Base and FusedAlgebra.Lean_0_2_1__Rungs; the local copies were removed.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_2_1__Rungs
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace DarkSector

open CircleOp


/-! ## 1. Redshifts compose by the circle operation (exact, no model needed)
Light stretched by 1+z₁ and then by 1+z₂ is stretched by (1+z₁)(1+z₂).  So the total redshift is z₁ ◯ z₂.
Geometrically: the (1+z₁)×(1+z₂) rectangle = unit square + two strips z₁, z₂ + corner z₁z₂.
Blueshifts (negative z) are covered by `redshifts_fuse` on the general-relativity page (4.2.1),
proved over every rational. -/
theorem redshift_compose (z₁ z₂ : Nat) : (1 + z₁) * (1 + z₂) = 1 + circ z₁ z₂ := (slope_of_circ_equal_product_of_slopes z₁ z₂).symm
/-- n equal stretches: (1+z)^n = 1 + (z ◯ z ◯ … ◯ z). -/
theorem redshift_power (z n : Nat) : (1 + z) ^ n = 1 + mpow z n :=
  (slope_of_circ_power_equal_power_of_slope z n).symm
/-! ## 2. Matter dilutes as the circle-operation cube of redshift
(1+z)³ = 1 + 3z + 3z² + z³ : unit cube, three slabs, three bars, one small cube (Pascal layers 1,3,3,1). -/
theorem cube_layers (z : Nat) : (1 + z) ^ 3 = 1 + 3 * z + 3 * z ^ 2 + z ^ 3 := by constructive_ring
theorem cube_is_mpow3 (z : Nat) : mpow z 3 = 3 * z + 3 * z ^ 2 + z ^ 3 := by
  have h := redshift_power z 3; rw [cube_layers] at h; constructive_linarith
/-- Flat ΛCDM, exactly:  Ωm(1+z)³ + (1-Ωm) = 1 + Ωm·(z ◯ z ◯ z).
The cosmological constant is the unit cube; matter is the weighted shell of the (1+z) cube around it. -/
theorem lcdm_is_weighted_cube (Om z : Moves.Fraction) :
    Om * (1 + z) ^ 3 + (1 - Om) = 1 + Om * (3 * z + 3 * z ^ 2 + z ^ 3) := by constructive_ring

/-! ## 3. Constant expansion rate = growth fractions that compose by the circle operation (rung 2)
If the fractional growth A(t) over a time t satisfies A(t+s) = A(t) ◯ A(s), the scale factor 1+A grows
exponentially: 1 + A(t) = (1 + A(1))^t.  That is de Sitter expansion, the cosmological constant. -/
theorem circ_growth_is_exponential (A : Nat → Nat) (hA : ∀ t s, A (t + s) = circ (A t) (A s)) :
    ∀ t, A t + 1 = (A 1 + 1) ^ t := by
  have h0 : A 0 = 0 := by
    have := hA 0 0; simp [circ] at this; constructive_linarith
  intro t
  have s := Moves.slope_after_repeated_step (k := 1) (h := A 1) A (fun n => (hA n 1).trans (circK_one _ _).symm) t
  rw [h0] at s
  simpa only [Nat.one_mul, Nat.mul_zero, Nat.zero_add, Nat.add_comm 1] using s

/-! ## 4. No-go one rung up
Expansion cannot compose at the fused-exponent rung.  If growth over t+s were fexp (A t) (A s), in either order,
and nothing has grown at t = 0, then nothing ever grows.  So the ladder tops out at rung 2 for expansion:
the cosmological constant is the highest rung that can carry it. -/
theorem fexp_growth_trivial (A : Nat → Nat) (h0 : A 0 = 0) (hA : ∀ t s, A (t + s) = fexp (A t) (A s)) :
    ∀ t, A t = 0 := by
  intro t
  have := hA 0 t; rw [Nat.zero_add, h0] at this; unfold fexp at this; simpa using this
theorem fexp_growth_trivial' (A : Nat → Nat) (h0 : A 0 = 0) (hA : ∀ t s, A (t + s) = fexp (A s) (A t)) :
    ∀ t, A t = 0 := by
  intro t
  have := hA t 0; rw [Nat.add_zero, h0] at this; unfold fexp at this; simpa using this
/-- The same in the unshifted form: a(t+s) = a(t)^a(s) with a(0) = 1 forces a ≡ 1. -/
theorem pow_growth_trivial (a : Nat → Nat) (h0 : a 0 = 1) (ha : ∀ t s, a (t + s) = a t ^ a s) :
    ∀ t, a t = 1 := by
  intro t; have := ha 0 t; rw [Nat.zero_add, h0, Nat.one_pow] at this; exact this

/-! ## 5. Why the circle operation of gravity points the wrong way
Combining non-negative pulls by the circle operation never gives less than their sum, and the extra is exactly the
product: a corner rectangle a·b.  For many pieces the extra only grows. -/
theorem circ_ge_add (a b : Nat) : a + b ≤ circ a b := by unfold circ; constructive_linarith
theorem foldCirc_ge_sum : ∀ l : List Nat, l.sum ≤ foldCirc l := by
  intro l
  have c := Moves.yield_aggregate_relation_by_stepwise_relation (⟨fun s t => s ≤ t, Nat.le_refl 0, fun h h' => by rw [circK_one]; unfold circ; exact Nat.le_add_right_of_le (Nat.add_le_add h h')⟩ :
    Moves.CompositionCompatibleRelation (· + ·) (0 : Nat) (circK 1) 0) (fun x => x) (fun x => x) l fun _ _ => Nat.le_refl _
  rw [List.map_id', aggregate_one_eq_foldCirc] at c; exact c
/-- The corner is at most a quarter of the square on the sum:  4ab ≤ (a+b)².
In units of the scale s, the extra pull relative to the plain sum is at most (a+b)/4 of it, so it fades as
the fields weaken.  Dark matter shows up in exactly the opposite place: where fields are weakest. -/
theorem corner_le_quarter (a b : Int) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : 0 ≤ (a - b) * (a - b) := by
    rcases Int.le_total 0 (a - b) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have e : (a + b) ^ 2 = (a - b) * (a - b) + 4 * (a * b) := by constructive_ring
  constructive_linarith

/-! ## 6. MOND's simple interpolation is the circle inverse (up to sign)
The circle inverse of x is y = -x/(1+x):  x ◯ y = 0.  MOND's "simple" μ(x) = x/(1+x) is exactly -y.
Stated without division: if x ◯ y = 0 then (1+x)(1+y) = 1 and (1+x)·(-y) = x. -/
theorem minv_lift (x y : Int) (h : x + y + x * y = 0) : (1 + x) * (1 + y) = 1 := by
  rw [← slope_of_circ_equal_product_of_slopes, show circ x y = 0 from h, Int.add_zero]
theorem mu_is_neg_minv (x y : Int) (h : x + y + x * y = 0) : (1 + x) * (-y) = x := by constructive_arith
/-- Simple-MOND law  g_N = g·μ(g/a₀)  written without division is  g·g = g_N·g + g_N·a₀ :
the square on the observed pull equals two rectangles, g_N by g and g_N by a₀. -/
theorem simple_mond_square (g gN a0 : Int) (h : gN * (g + a0) = g * g) : g * g = gN * g + gN * a0 := by constructive_arith
/-- Deep-MOND limit: the observed pull is the side of the square whose area is the rectangle g_N × a₀.
    Note (Dec 8, 2026 review): this is the hypothesis rewritten (g·g = g²), not a derivation of MOND; the
    MOND formulas here are typed in. -/
theorem deep_mond_square (g gN a0 : Nat) (h : g * g = gN * a0) : g ^ 2 = gN * a0 := by rw [Nat.pow_two]; exact h

/-! ## Small kernel checks -/
example : (1 + 2) * (1 + 3) = 1 + circ 2 3 := by decide
example : mpow 1 3 = 7 := by decide
example : mpow 2 3 = 26 := by decide

end DarkSector
