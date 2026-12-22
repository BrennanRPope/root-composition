/-
  MultiplicativePeriodCurve: the multiplicative period curve (the Tate curve) as a formal series (tree 7.4.2.2)
  ============================================================================================================

  Core Lean 4, no mathlib, no `sorry`, no choice, no real numbers. Companion page:
  topics/7__pure-math/7_4_2__elliptic/7_4_2_2__period-curve-series/README.md.

  The picture. Fix a small "period" q. The nonzero numbers, with u and q·u counted as the same point, roll up into a
  torus (page 7.4.2.1), and that torus is a cubic curve
      E_q :  y² + xy = x³ + a₄·x + a₆,
  whose coefficients are formal power series in q with whole-number coefficients:
      a₄ = −5·s₃,   a₆ = −(5·s₃ + 7·s₅)/12,   s_k = Σ_{n ≥ 1} σ_k(n)·qⁿ,
  with σ_k(n) the sum of the k-th powers of the divisors of n. Setting q = 0 leaves y² + xy = x³, the nodal cubic,
  whose chord-and-tangent rule is the circle operation itself (page 2.2.8, `nodal_law_is_circ`). So the curve is a
  q-deformation of the operation's own curve.

  What is here, all over any commutative ring R, with the library's one series object (`FormalPowerSeries`, page
  9.2.5.8):
  1. **The division by 12 is exact, globally.** 5d³ + 7d⁵ = 12·(d³ + 7d·T(d)), where T(d) stacks the square pyramids
     0², 0² + 1², 0² + 1² + 2², … (`twelve_mul_twelfth_of_five_cube_add_seven_fifth_power`). The engine is
     d²·(d² − 1) = 12·T(d): one induction, no remainders mod 12, no cases. So a₆ is defined with no division at all.
  2. **The invariants.** b₂ = 1, b₄ = 2a₄, b₆ = 4a₆; c₄ = E₄ = 1 + 240·s₃ and c₆ = −E₆ = −(1 − 504·s₅); and
     1728·Δ = E₄³ − E₆². Each is one line for the ring prover once 12·a₆ = −(5s₃ + 7s₅) is known.
  3. **The discriminant is q times a unit**: Δ = q·u with u₀ = 1, so q divides Δ and q² does not.
  4. **Setting q = 0 gives the nodal cubic** y² + xy = x³.

  These are the 23 statements of the Mathlib draft `lean-library-mathlib/MathlibCandidates/TateCurve.lean` marked
  "worth rederiving" in the Dec 21, 2026 review, proved here without Mathlib. The draft stays where it is; its other
  statements (minimal models, reduction type, the link to modular forms) still need Mathlib.

  Names (no person names for things): the multiplicative period curve is also called the Tate curve; the long-form cubic
  curve is also called a Weierstrass curve; the weight-four and weight-six modular series are also called the
  Eisenstein series E₄ and E₆; σ_k is the divisor function.

  Known math throughout (Tate 1959, published 1995; Silverman, Advanced Topics in the Arithmetic of Elliptic Curves,
  chapter V). Ours: the global proof of 12 ∣ 5d³ + 7d⁵ through square pyramids, and the core-Lean, choice-free build.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_8__FormalPowerSeries
import FusedAlgebra.Topics.Lean_7_4_2_1__TateDifferential

namespace MultiplicativePeriodCurve

open Lean.Grind

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## 1. Twelve divides 5d³ + 7d⁵, by stacking square pyramids -/

/-- **The square pyramid number** 0² + 1² + ⋯ + d²: the number of balls in a square pyramid of side d. -/
def square_pyramid_number : Nat → Nat
  | 0 => 0
  | d + 1 => square_pyramid_number d + (d + 1) * (d + 1)

/-- Six pyramids fill a d × (d + 1) × (2d + 1) box: 6·(0² + ⋯ + d²) = d(d + 1)(2d + 1). -/
theorem six_mul_square_pyramid_number : ∀ d : Nat, 6 * square_pyramid_number d = d * (d + 1) * (2 * d + 1)
  | 0 => rfl
  | d + 1 => by
    show 6 * (square_pyramid_number d + (d + 1) * (d + 1)) = (d + 1) * (d + 1 + 1) * (2 * (d + 1) + 1)
    rw [show 6 * (square_pyramid_number d + (d + 1) * (d + 1))
        = 6 * square_pyramid_number d + 6 * ((d + 1) * (d + 1)) by constructive_ring,
      six_mul_square_pyramid_number d]
    constructive_ring

/-- **The pyramid stack** T(d): the pyramids of sides 0, 1, …, d − 1 stacked together. -/
def pyramid_stack : Nat → Nat
  | 0 => 0
  | d + 1 => pyramid_stack d + square_pyramid_number d

/-- **d²·(d² − 1) is twelve pyramid stacks**: d²·d² = d² + 12·T(d). Going from d to d + 1 adds
    (d + 1)⁴ − (d + 1)² − d⁴ + d² = 2d(d + 1)(2d + 1), which is twelve pyramids of side d. -/
theorem fourth_power_equal_square_add_twelve_pyramid_stacks :
    ∀ d : Nat, d * d * (d * d) = d * d + 12 * pyramid_stack d
  | 0 => rfl
  | d + 1 => by
    have ih := fourth_power_equal_square_add_twelve_pyramid_stacks d
    have h6 := six_mul_square_pyramid_number d
    show (d + 1) * (d + 1) * ((d + 1) * (d + 1))
      = (d + 1) * (d + 1) + 12 * (pyramid_stack d + square_pyramid_number d)
    calc (d + 1) * (d + 1) * ((d + 1) * (d + 1))
        = d * d * (d * d) + (4 * (d * d * d) + 6 * (d * d) + 4 * d + 1) := by constructive_ring
      _ = d * d + 12 * pyramid_stack d + (4 * (d * d * d) + 6 * (d * d) + 4 * d + 1) := by rw [ih]
      _ = (d + 1) * (d + 1) + 12 * pyramid_stack d + 2 * (d * (d + 1) * (2 * d + 1)) := by constructive_ring
      _ = (d + 1) * (d + 1) + 12 * pyramid_stack d + 2 * (6 * square_pyramid_number d) := by rw [h6]
      _ = (d + 1) * (d + 1) + 12 * (pyramid_stack d + square_pyramid_number d) := by constructive_ring

/-- The twelfth of 5d³ + 7d⁵, written without division: d³ + 7d·T(d). -/
def twelfth_of_five_cube_add_seven_fifth_power (d : Nat) : Nat := d ^ 3 + 7 * d * pyramid_stack d

/-- **12·(d³ + 7d·T(d)) = 5d³ + 7d⁵**, for every d at once: 5d³ + 7d⁵ = 12d³ + 7d·(d⁴ − d²), and d⁴ − d² is twelve
    pyramid stacks. Mathlib draft: `TateCurve.twelve_dvd` (there by checking the twelve remainders mod 12). -/
theorem twelve_mul_twelfth_of_five_cube_add_seven_fifth_power (d : Nat) :
    12 * twelfth_of_five_cube_add_seven_fifth_power d = 5 * d ^ 3 + 7 * d ^ 5 := by
  have h := fourth_power_equal_square_add_twelve_pyramid_stacks d
  unfold twelfth_of_five_cube_add_seven_fifth_power
  calc 12 * (d ^ 3 + 7 * d * pyramid_stack d)
      = 5 * d ^ 3 + 7 * d * (d * d + 12 * pyramid_stack d) := by constructive_ring
    _ = 5 * d ^ 3 + 7 * d * (d * d * (d * d)) := by rw [h]
    _ = 5 * d ^ 3 + 7 * d ^ 5 := by constructive_ring

/-- **Twelve divides 5d³ + 7d⁵.** Mathlib draft: `TateCurve.twelve_dvd`. -/
theorem twelve_divides_five_cube_add_seven_fifth_power (d : Nat) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 :=
  ⟨twelfth_of_five_cube_add_seven_fifth_power d, (twelve_mul_twelfth_of_five_cube_add_seven_fifth_power d).symm⟩

/-! ## 2. Divisor power sums -/

/-- **The divisor power sum** σ_k(n) = Σ_{d ∣ n} dᵏ (σ_k(0) = 0). Standard terms: the divisor function (number
    theory; Mathlib `ArithmeticFunction.sigma`). -/
def divisor_power_sum (k n : Nat) : Nat := ((TateDifferential.divisorList n).map (· ^ k)).sum

/-- The twelfth of 5σ₃(n) + 7σ₅(n), summed divisor by divisor: Σ_{d ∣ n} (d³ + 7d·T(d)). The coefficients of −a₆.
    Mathlib draft: `TateCurve.t` (there by dividing by 12). -/
def twelfth_of_divisor_power_sum_combination (n : Nat) : Nat :=
  ((TateDifferential.divisorList n).map twelfth_of_five_cube_add_seven_fifth_power).sum

theorem twelve_mul_twelfth_sum_over_list : ∀ D : List Nat,
    12 * (D.map twelfth_of_five_cube_add_seven_fifth_power).sum
      = 5 * (D.map (· ^ 3)).sum + 7 * (D.map (· ^ 5)).sum
  | [] => rfl
  | d :: D => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons]
    rw [show 12 * (twelfth_of_five_cube_add_seven_fifth_power d + (D.map twelfth_of_five_cube_add_seven_fifth_power).sum)
        = 12 * twelfth_of_five_cube_add_seven_fifth_power d + 12 * (D.map twelfth_of_five_cube_add_seven_fifth_power).sum
        by constructive_ring,
      twelve_mul_twelfth_of_five_cube_add_seven_fifth_power d, twelve_mul_twelfth_sum_over_list D]
    constructive_ring

/-- **12·t(n) = 5σ₃(n) + 7σ₅(n).** Mathlib draft: `TateCurve.twelve_mul_t`. -/
theorem twelve_mul_twelfth_of_divisor_power_sum_combination (n : Nat) :
    12 * twelfth_of_divisor_power_sum_combination n = 5 * divisor_power_sum 3 n + 7 * divisor_power_sum 5 n :=
  twelve_mul_twelfth_sum_over_list _

/-- **Twelve divides 5σ₃(n) + 7σ₅(n).** Mathlib draft: `TateCurve.twelve_dvd_sigma`. -/
theorem twelve_divides_divisor_power_sum_combination (n : Nat) :
    12 ∣ 5 * divisor_power_sum 3 n + 7 * divisor_power_sum 5 n :=
  ⟨twelfth_of_divisor_power_sum_combination n, (twelve_mul_twelfth_of_divisor_power_sum_combination n).symm⟩

/-- t(0) = 0. Mathlib draft: `TateCurve.t_zero`. -/
theorem twelfth_of_divisor_power_sum_combination_zero : twelfth_of_divisor_power_sum_combination 0 = 0 := by decide

/-- t(1) = 1: (5 + 7)/12. Mathlib draft: `TateCurve.t_one`. -/
theorem twelfth_of_divisor_power_sum_combination_one : twelfth_of_divisor_power_sum_combination 1 = 1 := by decide

theorem divisor_power_sum_zero (k : Nat) : divisor_power_sum k 0 = 0 := by
  show (([] : List Nat).map (· ^ k)).sum = 0
  rfl

/-! ## 3. The coefficient series -/

section Series
variable (R : Type) [CommRing R]

open FormalPowerSeries

/-- **The divisor power series** s_k = Σ σ_k(n)·qⁿ. Mathlib draft: `TateCurve.s`. -/
def divisor_power_series (k : Nat) : FormalPowerSeries R := ⟨fun n => (divisor_power_sum k n : R)⟩

/-- **The weight-four modular series** E₄ = 1 + 240·s₃ (also called the Eisenstein series E₄). -/
def weight_four_modular_series : FormalPowerSeries R := 1 + 240 * divisor_power_series R 3

/-- **The weight-six modular series** E₆ = 1 − 504·s₅ (also called the Eisenstein series E₆). -/
def weight_six_modular_series : FormalPowerSeries R := 1 - 504 * divisor_power_series R 5

/-- The curve's coefficient a₄ = −5·s₃. -/
def a_four : FormalPowerSeries R := -5 * divisor_power_series R 3

/-- The curve's coefficient a₆ = −Σ t(n)·qⁿ, which is −(5·s₃ + 7·s₅)/12 with no division (`twelve_mul_a_six`). -/
def a_six : FormalPowerSeries R := -(⟨fun n => (twelfth_of_divisor_power_sum_combination n : R)⟩ : FormalPowerSeries R)

/-- Mathlib draft: `TateCurve.coeff_s`. -/
theorem coeff_divisor_power_series (k n : Nat) :
    (divisor_power_series R k).coeff n = (divisor_power_sum k n : R) := rfl

/-- s_k has no constant term. Mathlib draft: `TateCurve.constantCoeff_s`. -/
theorem coeff_zero_divisor_power_series (k : Nat) : (divisor_power_series R k).coeff 0 = 0 := by
  rw [coeff_divisor_power_series, divisor_power_sum_zero]; exact Semiring.natCast_zero

/-- A whole number times a series scales its coefficients. Mathlib draft: `TateCurve.coeff_numeral_mul`. -/
theorem coeff_numeral_mul (m n : Nat) (f : FormalPowerSeries R) :
    ((OfNat.ofNat m : FormalPowerSeries R) * f).coeff n = (m : R) * f.coeff n :=
  coeff_ofNat_mul m f n

/-- **12·a₆ = −(5·s₃ + 7·s₅).** Coefficient by coefficient this is 12·t(n) = 5σ₃(n) + 7σ₅(n), carried into R.
    Mathlib draft: `TateCurve.twelve_mul_a₆`. -/
theorem twelve_mul_a_six :
    12 * a_six R = -(5 * divisor_power_series R 3 + 7 * divisor_power_series R 5) := by
  apply ext; intro n
  have h := congrArg (fun m : Nat => (m : R)) (twelve_mul_twelfth_of_divisor_power_sum_combination n)
  simp only [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul] at h
  rw [coeff_numeral_mul, coeff_neg, coeff_add, coeff_numeral_mul, coeff_numeral_mul, a_six, coeff_neg]
  show (12 : Nat) * -((twelfth_of_divisor_power_sum_combination n : Nat) : R)
    = -((5 : Nat) * ((divisor_power_sum 3 n : Nat) : R) + (7 : Nat) * ((divisor_power_sum 5 n : Nat) : R))
  apply Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-1) h
  constructive_ring

/-- a₄ has no constant term. Mathlib draft: `TateCurve.constantCoeff_a₄`. -/
theorem coeff_zero_a_four : (a_four R).coeff 0 = 0 := by
  rw [a_four, show (-5 * divisor_power_series R 3 : FormalPowerSeries R) = -(5 * divisor_power_series R 3) by
    constructive_ring, coeff_neg, coeff_numeral_mul, coeff_zero_divisor_power_series]
  show -(((5 : Nat) : R) * 0) = 0
  rw [Semiring.mul_zero]
  exact (OrderedFieldFacts.eq_neg_of_add_eq_zero (OrderedFieldFacts.add_zero 0)).symm

/-- a₆ has no constant term. Mathlib draft: `TateCurve.constantCoeff_a₆`. -/
theorem coeff_zero_a_six : (a_six R).coeff 0 = 0 := by
  rw [a_six, coeff_neg]
  show -((twelfth_of_divisor_power_sum_combination 0 : Nat) : R) = 0
  rw [twelfth_of_divisor_power_sum_combination_zero, Semiring.natCast_zero]
  exact (OrderedFieldFacts.eq_neg_of_add_eq_zero (OrderedFieldFacts.add_zero 0)).symm

/-- The q-coefficient of a₆ is −1. Mathlib draft: `TateCurve.coeff_one_a₆`. -/
theorem coeff_one_a_six : (a_six R).coeff 1 = -1 := by
  rw [a_six, coeff_neg]
  show -((twelfth_of_divisor_power_sum_combination 1 : Nat) : R) = -1
  rw [twelfth_of_divisor_power_sum_combination_one, Semiring.natCast_one]

end Series

/-! ## 4. The long-form cubic curve and its invariants -/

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

/-! ## 5. The multiplicative period curve -/

section Curve
variable (R : Type) [CommRing R]

open FormalPowerSeries LongFormCubicCurve

/-- **The multiplicative period curve** y² + xy = x³ + a₄x + a₆ over the series in q (also called the Tate curve).
    Mathlib draft: `TateCurve.curve`. -/
def curve : LongFormCubicCurve (FormalPowerSeries R) := ⟨1, 0, 0, a_four R, a_six R⟩

/-- Mathlib draft: `TateCurve.curve_b₂`. -/
theorem curve_b₂ : (curve R).b₂ = 1 := by unfold curve b₂; dsimp only; constructive_ring
/-- Mathlib draft: `TateCurve.curve_b₄`. -/
theorem curve_b₄ : (curve R).b₄ = 2 * a_four R := by unfold curve b₄; dsimp only; constructive_ring
/-- Mathlib draft: `TateCurve.curve_b₆`. -/
theorem curve_b₆ : (curve R).b₆ = 4 * a_six R := by unfold curve b₆; dsimp only; constructive_ring

/-- **c₄ is the weight-four modular series**: c₄ = 1 − 48a₄ = 1 + 240s₃ = E₄. Mathlib draft: `TateCurve.curve_c₄`. -/
theorem curve_c₄ : (curve R).c₄ = weight_four_modular_series R := by
  unfold c₄; rw [curve_b₂, curve_b₄]; unfold weight_four_modular_series a_four; constructive_ring

/-- **c₆ is minus the weight-six modular series**: c₆ = −1 + 72a₄ − 864a₆ = −1 + 504s₅ = −E₆, using
    12a₆ = −(5s₃ + 7s₅). Mathlib draft: `TateCurve.curve_c₆`. -/
theorem curve_c₆ : (curve R).c₆ = -weight_six_modular_series R := by
  unfold c₆; rw [curve_b₂, curve_b₄, curve_b₆]; unfold weight_six_modular_series a_four
  apply Moves.ConstructiveRing.eq_of_sub_eq_mul_sub (-72) (twelve_mul_a_six R)
  constructive_ring

/-- **1728·Δ = E₄³ − E₆²** for the multiplicative period curve. Mathlib draft: `TateCurve.curve_c_relation`. -/
theorem curve_c_relation :
    1728 * (curve R).discriminant = weight_four_modular_series R ^ 3 - weight_six_modular_series R ^ 2 := by
  rw [c_relation, curve_c₄, curve_c₆]; constructive_ring

/-- **E₄ has an inverse among series** (its constant term is 1). Mathlib draft: `TateCurve.isUnit_E₄`. -/
theorem weight_four_modular_series_has_inverse : ∃ g, weight_four_modular_series R * g = 1 := by
  refine ⟨inverse (weight_four_modular_series R) 1, mul_inverse_equal_one _ 1 ?_⟩
  unfold weight_four_modular_series
  rw [coeff_add, coeff_numeral_mul, coeff_zero_divisor_power_series, coeff_one_series_zero]
  show (1 + ((240 : Nat) : R) * 0) * 1 = 1
  constructive_ring

/-- The unit in Δ = q·u: u = −B + q·(A² − 64q·A³ − 432B² + 72A·B), with a₄ = q·A and a₆ = q·B. -/
def discriminant_unit : FormalPowerSeries R :=
  -tail (a_six R) + indeterminate * (tail (a_four R) * tail (a_four R)
    - 64 * indeterminate * (tail (a_four R) * tail (a_four R) * tail (a_four R))
    - 432 * (tail (a_six R) * tail (a_six R)) + 72 * tail (a_four R) * tail (a_six R))

/-- Δ = q·u. -/
theorem discriminant_equal_indeterminate_mul_unit : (curve R).discriminant = indeterminate * discriminant_unit R := by
  have h4 := eq_indeterminate_mul_tail_of_coeff_zero (coeff_zero_a_four R)
  have h6 := eq_indeterminate_mul_tail_of_coeff_zero (coeff_zero_a_six R)
  have hc : curve R = ⟨1, 0, 0, indeterminate * tail (a_four R), indeterminate * tail (a_six R)⟩ := by
    show (⟨1, 0, 0, a_four R, a_six R⟩ : LongFormCubicCurve (FormalPowerSeries R)) = _
    rw [← h4, ← h6]
  rw [hc, discriminant_of_multiple_coefficients]
  rfl

/-- u has constant term 1. -/
theorem coeff_zero_discriminant_unit : (discriminant_unit R).coeff 0 = 1 := by
  unfold discriminant_unit
  rw [coeff_add, coeff_indeterminate_mul_zero, coeff_neg, coeff_tail, coeff_one_a_six]
  constructive_ring

/-- **The discriminant is q times a unit**: Δ = q·u with u invertible. Mathlib draft: `TateCurve.curve_Δ`. -/
theorem discriminant_equal_indeterminate_mul_invertible :
    ∃ u : FormalPowerSeries R, (∃ v, u * v = 1) ∧ (curve R).discriminant = indeterminate * u := by
  refine ⟨discriminant_unit R, ⟨inverse (discriminant_unit R) 1, mul_inverse_equal_one _ 1 ?_⟩,
    discriminant_equal_indeterminate_mul_unit R⟩
  rw [coeff_zero_discriminant_unit]; constructive_ring

/-- **q divides Δ.** Mathlib draft: `TateCurve.X_dvd_Δ`. -/
theorem indeterminate_divides_discriminant : ∃ u, (curve R).discriminant = indeterminate * u :=
  ⟨discriminant_unit R, discriminant_equal_indeterminate_mul_unit R⟩

/-- **q² does not divide Δ** (when 1 ≠ 0 in R): the q-coefficient of Δ is u₀ = 1, while every multiple of q² has
    q-coefficient 0. Mathlib draft: `TateCurve.not_X_sq_dvd_Δ`. -/
theorem indeterminate_squared_not_divides_discriminant (h10 : (1 : R) ≠ 0) :
    ¬ ∃ g : FormalPowerSeries R, (curve R).discriminant = (indeterminate : FormalPowerSeries R) ^ 2 * g := by
  intro ⟨g, hg⟩
  have h1 : (curve R).discriminant.coeff 1 = ((indeterminate : FormalPowerSeries R) ^ 2 * g).coeff 1 := by rw [hg]
  rw [discriminant_equal_indeterminate_mul_unit, coeff_indeterminate_mul_succ, coeff_zero_discriminant_unit,
    show (indeterminate ^ 2 * g : FormalPowerSeries R) = indeterminate * (indeterminate * g) by constructive_ring,
    coeff_indeterminate_mul_succ, coeff_indeterminate_mul_zero] at h1
  exact h10 h1

/-- **Setting q = 0 gives the nodal cubic** y² + xy = x³, whose chord-and-tangent rule is the circle operation
    (page 2.2.8). Mathlib draft: `TateCurve.curve_map_constantCoeff`. -/
theorem curve_at_zero_period : (curve R).map (fun f => f.coeff 0) = ⟨1, 0, 0, 0, 0⟩ := by
  show (⟨(1 : FormalPowerSeries R).coeff 0, (0 : FormalPowerSeries R).coeff 0, (0 : FormalPowerSeries R).coeff 0,
    (a_four R).coeff 0, (a_six R).coeff 0⟩ : LongFormCubicCurve R) = _
  rw [coeff_one_series_zero, coeff_zero_series, coeff_zero_a_four, coeff_zero_a_six]

end Curve

end MultiplicativePeriodCurve
