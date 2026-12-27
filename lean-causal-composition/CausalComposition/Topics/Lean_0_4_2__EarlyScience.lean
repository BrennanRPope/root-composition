/-
  Fused Hyperoperation Algebra: early science, era by era, on the landscape.
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports the library.

  Two kinds of law:
    * combination laws (two things of one kind make one thing of that kind) get a point (k, q);
    * product laws (y = c·x^m·z^n: Ohm, Newton's F = ma, Boyle, Kepler III, gravity) are not
      points. They are the circle operation (called mult-add before 1.0) itself, read on percent changes: every product law makes
      percent changes combine by the circle operation, and its exponents are circle powers.

  LIBRARY NOTE: copied from simple-laws/lean/EarlyScience.lean (Nov 25) as Topics/Lean_0_4_2__EarlyScience.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SimpleLaws
open CircleOp

/-! ## Measurement -/

/-- relative errors in a product combine by the circle operation, exactly (the textbook rule "they add"
    is the k = 0 shadow that drops the corner e₁e₂) -/
theorem product_error (x y e1 e2 : Int) :
    (x * (1 + e1)) * (y * (1 + e2)) = (x * y) * (1 + circ e1 e2) := by
  rw [slope_of_circ_equal_product_of_slopes]; constructive_ring

/-- the corner that the first-order rule drops -/
theorem product_error_corner (e1 e2 : Int) : circ e1 e2 - (e1 + e2) = e1 * e2 := by
  unfold circ; constructive_ring

/-! ## Archimedes' lever and Boyle's law: products held constant -/

/-- if one factor of a constant product grows by a, the other must change by b with a ◯ b = 0:
    the lever (weight × arm) and Boyle (pressure × volume) are the same picture -/
theorem constant_product (P V a b : Int) (hPV : P * V ≠ 0) :
    (P * (1 + a)) * (V * (1 + b)) = P * V ↔ circ a b = 0 := by
  have e : (P * (1 + a)) * (V * (1 + b)) = P * V + P * V * circ a b := by
    calc (P * (1 + a)) * (V * (1 + b)) = P * V * ((1 + a) * (1 + b)) := by constructive_ring
      _ = P * V + P * V * circ a b := by rw [← slope_of_circ_equal_product_of_slopes]; constructive_ring
  rw [e]
  constructor
  · intro h
    have h0 : P * V * circ a b = 0 := by constructive_linarith
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hPV
    · exact h1
  · intro h; rw [h]; constructive_ring

/-- on a field the partner change is the circle inverse −a/(1 + a) -/
theorem boyle_partner {K : Type} [Lean.Grind.Field K] (a b : K) (ha : 1 + a ≠ 0)
    (h : circ a b = 0) : b = circInv a :=
  (circ_eq_zero_iff_eq_circInv ha).mp h

/-- pressure gains combine at k = +1 while the matching volume losses combine at k = −1:
    if (1 + a)(1 − d₁) = 1 and (1 + b)(1 − d₂) = 1 then the totals match the same way -/
theorem boyle_gain_loss (a b d1 d2 : Int) (h1 : (1 + a) * (1 - d1) = 1) (h2 : (1 + b) * (1 - d2) = 1) :
    (1 + circ a b) * (1 - circK (-1) d1 d2) = 1 := by
  rw [slope_of_circ_equal_product_of_slopes, circK_either]
  have : (1 + a) * (1 + b) * (1 - (1 - (1 - d1) * (1 - d2))) = ((1 + a) * (1 - d1)) * ((1 + b) * (1 - d2)) := by constructive_ring
  rw [this, h1, h2]; constructive_ring

/-! ## Kepler's third law and Newton's inverse square: circle powers -/

/-- T² ∝ a³ on percent changes: (1 + t)² = (1 + α)³ is t ◯ t = α ◯ α ◯ α
    (the square's gnomon equals the cube's layers) -/
theorem kepler_third (t α : Int) :
    (1 + t) * (1 + t) = (1 + α) * (1 + α) * (1 + α) ↔ circ t t = circ (circ α α) α := by
  rw [← slope_of_circ_equal_product_of_slopes, ← slope_of_circ_equal_product_of_slopes, ← slope_of_circ_equal_product_of_slopes]
  constructor
  · intro h; exact Int.le_antisymm (by constructive_linarith) (by constructive_linarith)
  · intro h; rw [h]

/-- four times as far out, eight times as long a year -/
example : (1 + 7) * (1 + 7) = (1 + 3) * (1 + 3) * (1 + 3) := by decide

/-- gravity: when the distance grows by ρ the force changes by the circle inverse of ρ ◯ ρ -/
theorem inverse_square {K : Type} [Lean.Grind.Field K] (ρ : K) (h : 1 + circ ρ ρ ≠ 0) :
    ((1 + ρ) * (1 + ρ))⁻¹ = 1 + circInv (circ ρ ρ) := by
  rw [← slope_of_circ_equal_product_of_slopes]; exact inv_one_add _ h

/-! ## Newton's law of cooling: the gap left behind compounds at k = −1 -/

/-- each step closes a fraction a of the temperature gap; after n steps the part closed is
    1 − (1 − a)ⁿ, the union-of-failures power -/
theorem cooling (a : Int) (n : Nat) : wpow (-1) a n = 1 - (1 - a) ^ n := wpow_neg_one a n

/-! ## Optics: lenses in contact add; lenses apart are the circle operation with k = −d -/

/-- a thin lens of power P, and a gap of length d, as ray matrices: a ray's height and angle go in and come out, and
the bottom left entry is minus the power -/
def lens (P : Int) : TwoByTwoMatrix Int := ⟨1, 0, -P, 1⟩
def gap (d : Int) : TwoByTwoMatrix Int := ⟨1, d, 0, 1⟩

/-- two lenses in contact: powers add (the point (0, 0)) -/
theorem lenses_in_contact (P1 P2 : Int) : ((lens P2).mul (lens P1)).bottomLeft = -(P1 + P2) := by
  simp only [TwoByTwoMatrix.mul, lens]; constructive_ring

/-- two lenses a distance d apart: total power P₁ + P₂ − d·P₁P₂, the circle operation at k = −d -/
theorem lenses_apart (P1 d P2 : Int) :
    ((lens P2).mul ((gap d).mul (lens P1))).bottomLeft = -(circK (-d) P1 P2) := by
  simp only [TwoByTwoMatrix.mul, lens, gap, circK]; constructive_ring

/-- each lens's squeeze factor 1 − d·P (how much a parallel beam narrows over the gap) multiplies -/
theorem squeeze_multiplies (P1 d P2 : Int) :
    1 - d * circK (-d) P1 P2 = (1 - d * P1) * (1 - d * P2) := by
  -- In moves (9.2.5): a squeeze factor is a slope on dial −d; carry the lift through, slopes multiply.
  rw [← Moves.slope_view_as_affine_map_neg]; view_as_composed_affine_maps [Moves.slope_view_as_affine_map_neg]

/-- the wall: a first lens that focuses exactly on the second (d·P₁ = 1) makes the second lens
    change nothing: the field lens of telescope eyepieces -/
theorem field_lens (P1 d P2 : Int) (h : d * P1 = 1) : circK (-d) P1 P2 = P1 :=
  -- In moves (9.2.5): the first lens's line is flat (squeeze 1 − d·P₁ = 0), and a flat line absorbs.
  (Moves.yield_composition_with_absorbing_element_equal_absorbing_element
    (by rw [Moves.slope_view_as_affine_map_neg, h, Int.sub_self]) P2).1

/-! ## Circuits and springs: series and parallel -/

/-- parallel resistors (or springs in series, capacitors in series) are addition read through
    the inversion lens x ↦ 1/x: (RS/(R + S))·(1/R + 1/S) = 1 -/
theorem parallel_is_inverted_addition {K : Type} [Lean.Grind.Field K] (R S : K)
    (hR : R ≠ 0) (hS : S ≠ 0) (hRS : R + S ≠ 0) :
    (R * S / (R + S)) * (R⁻¹ + S⁻¹) = 1 := by
  have e1 := OrderedFieldFacts.mul_inv_cancel R hR
  have e2 := OrderedFieldFacts.mul_inv_cancel S hS
  -- the two reciprocals share the denominator R·S: 1/R + 1/S = (R + S)/(R·S)
  have hsum : R⁻¹ + S⁻¹ = (R + S) * (R⁻¹ * S⁻¹) := calc
    R⁻¹ + S⁻¹ = (R * R⁻¹) * S⁻¹ + (S * S⁻¹) * R⁻¹ := by rw [e1, e2]; constructive_ring
    _ = (R + S) * (R⁻¹ * S⁻¹) := by constructive_ring
  calc (R * S / (R + S)) * (R⁻¹ + S⁻¹) = (R * S / (R + S) * (R + S)) * (R⁻¹ * S⁻¹) := by
        rw [hsum]; constructive_ring
    _ = (R * R⁻¹) * (S * S⁻¹) := by rw [OrderedFieldFacts.div_mul_cancel hRS]; constructive_ring
    _ = 1 := by rw [e1, e2]; constructive_ring

-- The resistor ladder (1 Ω in series, then 1 Ω across, repeated) is a counting recurrence, so its facts are pure
-- mathematics and are proved in `Lean_9_2_4__Patterns` under the same names (`ladderStep`, `ladder`, `fib`, `ladder_values_equal_consecutive_terms_of_sequence_adding_previous_two`,
-- `ladder_walls`, `ladder_hyperbola`). So is the count of non-empty choices (`nonempty_subsets`).

end SimpleLaws
