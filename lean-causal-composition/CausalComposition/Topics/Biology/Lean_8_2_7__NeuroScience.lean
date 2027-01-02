/-
  Fused Hyperoperation Algebra: neuroscience (synaptic summation on passive dendrites).
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports FusedAlgebra.Lean_0_1__Base and composing on
  two dials (FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber).
  Intended library path: CausalComposition/Topics/Biology/Lean_8_2_7__NeuroScience.lean

  1. One compartment: two conductance synapses with a shared reversal potential (units of
     the reversal, leak = 1) compose on the dials (−2, 1), (a + b − 2ab)/(1 − ab); in odds v/(1 − v)
     they simply add, and the reversal potential v = 1 absorbs.
  2. Any passive linear network: the soma response to two conductance synapses obeys the
     exact composition on two dials V₁₂ = (a + b + k·ab)/(1 − q·ab) with
       k = −Z_ij(1/(E_j Z_si) + 1/(E_i Z_sj)),  q = Z_ij²/(E_i E_j Z_si Z_sj),
     proved here from the two-port equations in cleared form.
  3. Writing k = −(A + B), q = A·B, the operation factorises: 1 − A·V₁₂ = (1 − Aa)(1 − Ab)/(1 − ABab),
     so T(v) = (1 − Av)/(1 − Bv) turns summation into multiplication. With q = 0 it
     is the dial a + b + k·ab, the rule Hao et al. (2009) measured in CA1 pyramidal cells.
  4. Release from n sites, each with chance p, is wpow(−1).
  LIBRARY NOTE: first compiled in the shared library. 3 exact twins removed (star_def,
  release, weber); each is marked where it stood. No proof step or statement changed. Later removed the same way: div_mul_cancel'.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts

namespace NeuroScience
open CircleOp

set_option linter.unusedSectionVars false

open scoped CircleOp

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

-- LIBRARY: star_def was an exact twin of ShapeDependencies.circ_needs_add_and_mul and is removed.

-- LIBRARY: release (Chance that at least one of n release sites fires: the "or" power) was an exact twin of Metabolism.limitation_pow and is removed.

-- LIBRARY: weber (Weber steps: n just-noticeable steps of relative size w multiply the stimulus by (1 + w)ⁿ) was an exact twin of MolecularBiology.mwc_R and is removed.

/-- In the soma-line case B = 1 the two constants sum to −1. -/
theorem soma_line (A : R) : -(A + 1) + A * 1 = -1 := by constructive_ring

/-- **The two-port theorem, cleared form.** Currents I₁ (synapse i alone), J₂ (synapse j alone)
    and I, J (both on) solve the network equations of a passive linear network with transfer
    impedances Z. Then the soma voltage V = Z_si I + Z_sj J composes on two dials with the
    constants above, multiplied through by E_i E_j. -/
theorem twoport (Zsi Zsj Zii Zjj Zij gi gj Ei Ej I1 J2 I J : R)
    (h1 : I1 * (1 + gi * Zii) = gi * Ei)
    (h2 : J2 * (1 + gj * Zjj) = gj * Ej)
    (hI : I * (1 + gi * Zii) + gi * Zij * J = gi * Ei)
    (hJ : J * (1 + gj * Zjj) + gj * Zij * I = gj * Ej) :
    (Zsi * I + Zsj * J) * (Ei * Ej - Zij ^ 2 * I1 * J2)
      = Ei * Ej * (Zsi * I1 + Zsj * J2) - Zij * (Ei * Zsj + Ej * Zsi) * I1 * J2 := by
  constructive_arith

/-- Bookkeeping for the divided two-port theorem: clearing the numerator. -/
theorem clear_num (P Q x y EE r₁ r₂ : R) (t₁ : x * P * Q * EE = r₁) (t₂ : y * P * Q * EE = r₂) :
    (P + Q + -(x + y) * P * Q) * EE = EE * (P + Q) - (r₁ + r₂) := by
  rw [← t₁, ← t₂]; constructive_ring

/-- Bookkeeping for the divided two-port theorem: clearing the denominator. -/
theorem clear_den (P Q z EE r : R) (t : z * P * Q * EE = r) : (1 - z * P * Q) * EE = EE - r := by
  rw [← t]; constructive_ring

end Ring

section Field
variable {K : Type} [Lean.Grind.Field K]

-- `div_mul_cancel'` (x / y · y = x for y ≠ 0): same statement as `OrderedFieldFacts.div_mul_cancel`, kept there (one proof per fact, Dec 26, 2026).

/-- With no second dial the two inputs compose on dial k: Hao et al.'s bilinear rule, a + b + k·ab. -/
theorem composeOnTwoDials_zero_eq_add_add_mul (k a b : K) : composeOnTwoDials k 0 a b = a + b + k * a * b :=
  (composeOnTwoDials_zero_eq_circK k a b).trans (circK_eq_add_add_mul k a b)

/-- Steady-state voltage of one compartment (leak 1, reversal 1) with conductance g. -/
def vss (g : K) : K := g / (1 + g)

/-- **One compartment.** Two synapses compose on the dials (−2, 1). -/
theorem one_compartment (g₁ g₂ : K) (h₁ : 1 + g₁ ≠ 0) (h₂ : 1 + g₂ ≠ 0)
    (h : 1 + (g₁ + g₂) ≠ 0) :
    vss (g₁ + g₂) = composeOnTwoDials (-2) 1 (vss g₁) (vss g₂) := by
  unfold vss; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- In odds v/(1 − v) the conductance comes back: inputs add, dial 0. -/
theorem odds_vss (g : K) (h : 1 + g ≠ 0) : vss g / (1 - vss g) = g := by
  unfold vss; constructive_arith

/-- **Reversal absorbs.** A synapse holding the compartment at its reversal potential makes
    every other input irrelevant: v = 1 is the wall. -/
theorem reversal_absorbs (a : K) (h : 1 - a ≠ 0) : composeOnTwoDials (-2) 1 a 1 = 1 := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- **Factorisation.** With k = −(A + B), q = AB: 1 − A·V = (1 − Aa)(1 − Ab)/(1 − ABab). -/
theorem factor_A (A B a b : K) (h : 1 - A * B * a * b ≠ 0) :
    1 - A * composeOnTwoDials (-(A + B)) (A * B) a b = (1 - A * a) * (1 - A * b) / (1 - A * B * a * b) := by
  rw [← QuadraticNumber.distance_of_composition_from_value_without_undo_equal_product_of_distances A B a b]
  unfold composeOnTwoDials; constructive_arith

/-- The same factorisation with A and B exchanged. -/
theorem factor_B (A B a b : K) (h : 1 - A * B * a * b ≠ 0) :
    1 - B * composeOnTwoDials (-(A + B)) (A * B) a b = (1 - B * a) * (1 - B * b) / (1 - A * B * a * b) := by
  rw [Lean.Grind.Semiring.add_comm A B, Lean.Grind.CommSemiring.mul_comm A B] at *; exact factor_A B A a b h

/-- **Summation becomes multiplication.** In T(v) = (1 − Av)/(1 − Bv) composing is a product. -/
theorem T_mul (A B a b : K) (h : 1 - A * B * a * b ≠ 0) (ha : 1 - B * a ≠ 0) (hb : 1 - B * b ≠ 0) :
    (1 - A * composeOnTwoDials (-(A + B)) (A * B) a b) / (1 - B * composeOnTwoDials (-(A + B)) (A * B) a b)
      = ((1 - A * a) / (1 - B * a)) * ((1 - A * b) / (1 - B * b)) := by
  rw [factor_A A B a b h, factor_B A B a b h]
  have i1 := Lean.Grind.Field.inv_mul_cancel ha
  have i2 := Lean.Grind.Field.inv_mul_cancel hb
  have hY : (1 - B * a) * (1 - B * b) ≠ 0 := by
    intro c
    have : (1 - B * a)⁻¹ * (1 - B * b)⁻¹ * ((1 - B * a) * (1 - B * b)) = 1 := by constructive_arith
    rw [c] at this; constructive_arith
  have iY := Lean.Grind.Field.inv_mul_cancel hY
  have iD := Lean.Grind.Field.inv_mul_cancel h
  have e : (1 - B * a) * (1 - B * b) / (1 - A * B * a * b) ≠ 0 := by
    intro c
    have := OrderedFieldFacts.div_mul_cancel (a := (1 - B * a) * (1 - B * b)) h
    rw [c] at this; constructive_arith
  have iE := Lean.Grind.Field.inv_mul_cancel e
  simp only [Lean.Grind.Field.div_eq_mul_inv] at *
  constructive_arith

/-- **Reversal at the soma absorbs, on any tree.** On the soma line (B = 1, reversal units)
    an input clamping the soma to its reversal fixes the response at 1. -/
theorem soma_reversal_absorbs (A a : K) (h : 1 - A * a ≠ 0) :
    composeOnTwoDials (-(A + 1)) (A * 1) a 1 = 1 := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- **The two-port theorem, divided form.** With nonzero reversals and transfer impedances,
    the soma voltage composes exactly on two dials, the geometric constants k and q. -/
theorem mul_add_mul_eq_composeOnTwoDials (Zsi Zsj Zii Zjj Zij gi gj Ei Ej I1 J2 I J : K)
    (first_alone : I1 * (1 + gi * Zii) = gi * Ei)
    (second_alone : J2 * (1 + gj * Zjj) = gj * Ej)
    (first_beside_second : I * (1 + gi * Zii) + gi * Zij * J = gi * Ei)
    (second_beside_first : J * (1 + gj * Zjj) + gj * Zij * I = gj * Ej)
    (first_voltage_nonzero : Ei ≠ 0) (second_voltage_nonzero : Ej ≠ 0) (first_transfer_nonzero : Zsi ≠ 0) (second_transfer_nonzero : Zsj ≠ 0)
    (bottom_nonzero : Ei * Ej - Zij ^ 2 * I1 * J2 ≠ 0) :
    Zsi * I + Zsj * J
      = composeOnTwoDials (-(Zij / (Ej * Zsi) + Zij / (Ei * Zsj))) (Zij ^ 2 / (Ei * Ej * Zsi * Zsj))
          (Zsi * I1) (Zsj * J2) := by
  have c := twoport Zsi Zsj Zii Zjj Zij gi gj Ei Ej I1 J2 I J first_alone second_alone first_beside_second second_beside_first
  have iEi := Lean.Grind.Field.inv_mul_cancel first_voltage_nonzero
  have iEj := Lean.Grind.Field.inv_mul_cancel second_voltage_nonzero
  have isi := Lean.Grind.Field.inv_mul_cancel first_transfer_nonzero
  have isj := Lean.Grind.Field.inv_mul_cancel second_transfer_nonzero
  -- the three pieces, times Ei·Ej
  have t1 : Zij / (Ej * Zsi) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej) = Zij * Ei * Zsj * I1 * J2 := by
    have : Zij / (Ej * Zsi) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej)
        = Zij * Ei * Zsj * I1 * J2 * ((Ej⁻¹ * Ej) * (Zsi⁻¹ * Zsi)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv, OrderedFieldFacts.mul_inv_of_ne_zero second_voltage_nonzero first_transfer_nonzero]; constructive_ring
    rw [this, iEj, isi]; constructive_ring
  have t2 : Zij / (Ei * Zsj) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej) = Zij * Ej * Zsi * I1 * J2 := by
    have : Zij / (Ei * Zsj) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej)
        = Zij * Ej * Zsi * I1 * J2 * ((Ei⁻¹ * Ei) * (Zsj⁻¹ * Zsj)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv, OrderedFieldFacts.mul_inv_of_ne_zero first_voltage_nonzero second_transfer_nonzero]; constructive_ring
    rw [this, iEi, isj]; constructive_ring
  have t3 : Zij ^ 2 / (Ei * Ej * Zsi * Zsj) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej) = Zij ^ 2 * I1 * J2 := by
    have : Zij ^ 2 / (Ei * Ej * Zsi * Zsj) * (Zsi * I1) * (Zsj * J2) * (Ei * Ej)
        = Zij ^ 2 * I1 * J2 * ((Ei⁻¹ * Ei) * (Ej⁻¹ * Ej) * (Zsi⁻¹ * Zsi) * (Zsj⁻¹ * Zsj)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv,
        OrderedFieldFacts.mul_inv_of_ne_zero (OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.mul_ne_zero first_voltage_nonzero second_voltage_nonzero) first_transfer_nonzero) second_transfer_nonzero,
        OrderedFieldFacts.mul_inv_of_ne_zero (OrderedFieldFacts.mul_ne_zero first_voltage_nonzero second_voltage_nonzero) first_transfer_nonzero, OrderedFieldFacts.mul_inv_of_ne_zero first_voltage_nonzero second_voltage_nonzero]; constructive_ring
    rw [this, iEi, iEj, isi, isj]; constructive_ring
  have eN : (Zsi * I1 + Zsj * J2 + -(Zij / (Ej * Zsi) + Zij / (Ei * Zsj)) * (Zsi * I1) * (Zsj * J2))
      * (Ei * Ej) = Ei * Ej * (Zsi * I1 + Zsj * J2) - Zij * (Ei * Zsj + Ej * Zsi) * I1 * J2 := by
    rw [clear_num _ _ _ _ _ _ _ t1 t2]; constructive_ring
  have eD : (1 - Zij ^ 2 / (Ei * Ej * Zsi * Zsj) * (Zsi * I1) * (Zsj * J2)) * (Ei * Ej)
      = Ei * Ej - Zij ^ 2 * I1 * J2 := by
    rw [clear_den _ _ _ _ _ t3]
  have hDn : 1 - Zij ^ 2 / (Ei * Ej * Zsi * Zsj) * (Zsi * I1) * (Zsj * J2) ≠ 0 := by
    intro z; rw [z] at eD; apply bottom_nonzero; constructive_arith
  have iDn := Lean.Grind.Field.inv_mul_cancel hDn
  simp only [composeOnTwoDials_eq_div]
  generalize hn : Zsi * I1 + Zsj * J2 + -(Zij / (Ej * Zsi) + Zij / (Ei * Zsj)) * (Zsi * I1) * (Zsj * J2) = N at *
  generalize hd : 1 - Zij ^ 2 / (Ei * Ej * Zsi * Zsj) * (Zsi * I1) * (Zsj * J2) = Dn at *
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have : (Zsi * I + Zsj * J) * Dn * (Ei * Ej) = N * (Ei * Ej) := by
    rw [Lean.Grind.Semiring.mul_assoc, eD, eN]; exact c
  have hEE : Ei * Ej ≠ 0 := OrderedFieldFacts.mul_ne_zero first_voltage_nonzero second_voltage_nonzero
  have iEE := Lean.Grind.Field.inv_mul_cancel hEE
  have h3 : (Zsi * I + Zsj * J) * Dn = N := by
    have e2 : (Zsi * I + Zsj * J) * Dn * ((Ei * Ej) * (Ei * Ej)⁻¹) = N * ((Ei * Ej) * (Ei * Ej)⁻¹) := by
      generalize (Ei * Ej)⁻¹ = w
      rw [← Lean.Grind.Semiring.mul_assoc, this, Lean.Grind.Semiring.mul_assoc]
    rw [Lean.Grind.Field.mul_inv_cancel hEE] at e2; constructive_arith
  constructive_arith

end Field

end NeuroScience
