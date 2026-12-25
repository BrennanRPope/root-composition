/-
  7.2.9 The jet solver
  ====================

  Companion: topics/7__pure-math/7_2_9__jet-solver/README.md, jets.py and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `constructive_arith` does the ring arithmetic.

  Brennan (Dec 1, 2026): a usable algebra, with a geometric view, for solving differential
  equations, with the tools as simple as they can be.

  A jet of order 1 with step k is a value and a rate, a + b·ε with ε² = k·ε; it is the same thing
  as two samples k apart, a and a + k·b. What is proved here, all at order 1:

    1. The corner (`eps_corner`): with ε² = k·ε, (a + bε)(c + dε) = ac + (ad + bc + k·bd)ε.
    2. Samples (`sample_hom`): reading the far sample a + k·b turns that product into plain
       multiplication, so the jet ring is two copies of the number line side by side.
    3. The discrete product rule (`product_rule_step`): one step of f·g grows by
       f·Δg + g·Δf + Δf·Δg, the rectangle and its corner.
    4. The operation (`rates_by_law`): stepping by relative rates r and s multiplies the values, and
       the product steps by the relative rate r ∘ₖ s = r + s + k·r·s.
    5. The steps of an equation y' = λy (over a field):
       - the implicit step's slope is the lift of the operation's inverse (`backward_is_law_inverse`),
         and the operation's inverse undoes the operation (`law_inv_cancel`) away from the wall;
       - the explicit step is not undone by running time backwards (`forward_reversed`), the
         symmetric step is (`symmetric_reversed`).

  What is not proved here: the higher orders (Newton's form, the falling-factorial product, the
  exact power rule D t^(j) = j t^(j−1), the inverse's sample pivots) and every numerical claim
  (the oscillator, the heat equation, the contest integrals). Those are checked in checks.py.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

namespace JetSolver

open Lean.Grind
open CircleOp

set_option linter.unusedSectionVars false

section Ring
variable {R : Type} [CommRing R]

/-- The step's corner: if ε² = k·ε then (a + bε)(c + dε) = ac + (ad + bc + k·bd)ε. -/
theorem eps_corner (k a b c d e : R) (h : e * e = k * e) :
    (a + b * e) * (c + d * e) = a * c + (a * d + b * c + k * b * d) * e := by
  have h1 : (a + b * e) * (c + d * e) = a * c + (a * d + b * c) * e + b * d * (e * e) := by constructive_ring
  rw [h1, h]
  constructive_ring

/-- Reading the far sample a + k·b is a ring map: the corner product becomes plain multiplication. -/
theorem sample_hom (k a b c d : R) :
    a * c + k * (a * d + b * c + k * b * d) = (a + k * b) * (c + k * d) := by
  constructive_ring

/-- One step of a rectangle f × g: Δ(fg) = f·Δg + g·Δf + Δf·Δg. -/
theorem product_rule_step (f0 f1 g0 g1 : R) :
    f1 * g1 - f0 * g0 = f0 * (g1 - g0) + g0 * (f1 - f0) + (f1 - f0) * (g1 - g0) := by
  constructive_ring

/-- Relative rates on one step combine by the operation: if f steps by rate r and g by rate s, then
    f·g steps by rate r ∘ₖ s. -/
theorem rates_by_law (k f g r s : R) :
    (f + k * (r * f)) * (g + k * (s * g)) = f * g + k * (circK k r s * (f * g)) := by
  unfold circK
  constructive_ring

/-- The explicit step run forward and then with time reversed leaves 1 − k²λ², not 1. -/
theorem forward_reversed (k l : R) : (1 + k * l) * (1 + k * (-l)) = 1 - k * k * l * l := by
  constructive_ring

end Ring

section Field
variable {K : Type} [Field K]

/-- The operation's inverse with dial k (Brennan's div-minus): −a/(1 + k·a). -/
def lawInv (k a : K) : K := -a / (1 + k * a)

/-- The operation's inverse undoes the operation, everywhere off the wall 1 + k·a = 0. -/
theorem law_inv_cancel (k a : K) (h : 1 + k * a ≠ 0) : circK k a (lawInv k a) = 0 := by
  rw [lawInv, ← inverse_ofSlopeNeZero_eq_div k a h]; exact InvertibleOnDial.comp_inverse _

/-- The implicit (backward) step y(t) = y(t + k) − k·λ·y(t + k) has slope 1/(1 − kλ); that slope
    is the lift of the operation's inverse of −λ. -/
theorem backward_is_law_inverse (k l : K) (h : 1 - k * l ≠ 0) :
    (1 + k * lawInv k (-l)) * (1 - k * l) = 1 := by
  unfold lawInv
  constructive_arith

/-- The symmetric step (half forward, half back, written here with the half step k) is undone by
    running time backwards: m(λ)·m(−λ) = 1. -/
theorem symmetric_reversed (k l : K) (h1 : 1 - k * l ≠ 0) (h2 : 1 + k * l ≠ 0) :
    ((1 + k * l) / (1 - k * l)) * ((1 + k * (-l)) / (1 - k * (-l))) = 1 := by
  constructive_arith

end Field

/-! ## Stability: the explicit step and the wall (claim C34, Dec 1, 2026)

One explicit step of y' = λy multiplies y by its lift m = 1 + kλ. For a real rate the step neither
grows nor flips past −1 exactly when −1 ≤ m ≤ 1, that is −2 ≤ kλ ≤ 0: the unit interval centred on
the wall kλ = −1 (the real slice of the unit disc). The heat equation on a grid of spacing h has top
wiggle rate λ = −4/h², written here as λ·s = −4 with s = h²: it lands on the wall (m = 0, erased in
one step) at k = s/4, reaches m = −1 at k = s/2, and blows up past it. Not proved here: Kovalevskaya's
divergent series at k = 0, which checks.py shows by numbers. -/

section Stability

/-- The step stays within the unit interval exactly when −2 ≤ kλ ≤ 0. -/
theorem stable_iff (k l : Moves.Fraction) : (-1 ≤ 1 + k * l ∧ 1 + k * l ≤ 1) ↔ (-2 ≤ k * l ∧ k * l ≤ 0) := by
  constructor <;> intro h <;> constructor <;> constructive_linarith

/-- The interval is centred on the wall: the lift is within 1 of 0 exactly when kλ is within 1 of −1. -/
theorem centred_on_wall (k l : Moves.Fraction) :
    (-1 ≤ 1 + k * l ∧ 1 + k * l ≤ 1) ↔ (-1 ≤ k * l - (-1) ∧ k * l - (-1) ≤ 1) := by
  constructor <;> intro h <;> constructor <;> constructive_linarith

/-- The heat equation's top wiggle (λ·h² = −4) lands on the wall at k = h²/4: one step erases it. -/
theorem heat_top_wall (s l : Moves.Fraction) (hl : l * s = -4) : 1 + (s / 4) * l = 0 := by
  constructive_linarith

/-- At k = h²/2 the top wiggle's lift is −1: it flips sign each step without shrinking. -/
theorem heat_top_edge (s l : Moves.Fraction) (hl : l * s = -4) : 1 + (s / 2) * l = -1 := by
  constructive_linarith

/-- Past k = h²/2 the top wiggle's lift is below −1, so the step blows up. -/
theorem heat_top_blowup (s k l : Moves.Fraction) (hs : 0 < s) (hl : l * s = -4) (hk : s / 2 < k) :
    1 + k * l < -1 := by
  have hkl : k * (l * s) = k * (-4) := by rw [hl]
  by_cases hc : 1 + k * l < -1
  · exact hc
  · have hX : 0 ≤ 1 + k * l + 1 := by constructive_linarith
    have hm := OrderedFieldFacts.mul_nonneg hX (show (0 : Moves.Fraction) ≤ s by constructive_linarith)
    constructive_linarith

/-- Up to k = h²/4 the top wiggle's lift stays in [0, 1]: it decays without flipping. -/
theorem heat_top_calm (s k l : Moves.Fraction) (hs : 0 < s) (hl : l * s = -4) (hk0 : 0 ≤ k) (hk : k ≤ s / 4) :
    0 ≤ 1 + k * l ∧ 1 + k * l ≤ 1 := by
  have hkl : k * (l * s) = k * (-4) := by rw [hl]
  constructor
  · by_cases hc : 0 ≤ 1 + k * l
    · exact hc
    · have hm := OrderedRing.mul_lt_mul_of_pos_left (show (0 : Moves.Fraction) < -(1 + k * l) by constructive_linarith) hs
      constructive_linarith
  · have hl0 : l ≤ 0 := by
      by_cases hc : l ≤ 0
      · exact hc
      · have hm := OrderedFieldFacts.mul_nonneg (show (0 : Moves.Fraction) ≤ l by constructive_linarith) (show (0 : Moves.Fraction) ≤ s by constructive_linarith)
        constructive_linarith
    have hm := OrderedFieldFacts.mul_nonneg hk0 (show (0 : Moves.Fraction) ≤ -l by constructive_linarith)
    constructive_linarith

end Stability

end JetSolver
