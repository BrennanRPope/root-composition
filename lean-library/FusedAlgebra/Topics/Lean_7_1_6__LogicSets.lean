/-
  Logic and set theory through the circle operation (called mult-add before 1.0)
  =====================================

  Companion page and checks: ../index.html, ../checks.py.
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports FusedAlgebra.Lean_0_1__Base and FusedAlgebra.Lean_0_2_1__Rungs.
  Intended module path: FusedAlgebra/Topics/Lean_7_1_6__LogicSets.lean.

  Builds on the statistics page (truth tables, De Morgan, inclusion–exclusion are in
  Topics/Lean_7_2_8__Statistics and are not repeated here). What is new here:

    1. Why only OR and XOR: for idempotents a, b (a² = a, b² = b) the dial
       a ◯[k] b is idempotent again up to the defect (k + 1)(k + 2)·ab. The two roots are
       k = −1 (OR, the Boolean lattice) and k = −2 (XOR, the Boolean ring). In q-number
       terms q = k + 1 is 0 or −1, and n trues fold to [n]_0 = 1 or [n]_{−1} = n mod 2.
    2. Distributivity and absorption fail by a defect k·abc(1 − a) and ab(1 − a): both
       vanish exactly on idempotents. So the Boolean laws are the dial restricted to 0, 1.
    3. Walls as truth values: OR's wall is 1 (true); XOR's wall is 1/2, the fair coin
       (the one-time pad).
    4. Fuzzy logic: Hamacher's t-conorms are the landscape line p + q = −1, and in the
       odds coordinate x/(1 − x) every one of them is the dial with k = γ. The t-norms are
       their De Morgan mirrors.
    5. Logic of the rungs: the fused exponent alone defines the circle operation, shifted add and 0
       (so it carries all of arithmetic), while the circle operation alone is multiplication in
       disguise (decidable, Skolem/Mostowski).
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_1_6__LogicSets.lean; merged unchanged; no exact twins.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Lean_0_2_1__Rungs
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace LogicSets
open CircleOp Lean.Grind

open scoped CircleOp

set_option linter.unusedSectionVars false

/-! ## 1. The dial on idempotents: only k = −1 and k = −2 keep truth values -/

section Ring
variable {R : Type} [CommRing R]

/-- The dial's table on 0 and 1, for every weight k. Only the corner moves: 1 ◯[k] 1 = 2 + k. -/
theorem dial_table (k : R) :
    circK k (0:R) 0 = 0 ∧ circK k (0:R) 1 = 1 ∧ circK k (1:R) 0 = 1 ∧ circK k (1:R) 1 = 2 + k := by
  unfold circK; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- **The idempotent defect.** For a² = a and b² = b,
    (a ◯[k] b)² − (a ◯[k] b) = (k + 1)(k + 2)·ab. -/
theorem idem_defect (k a b : R) (ha : a * a = a) (hb : b * b = b) :
    circK k a b * circK k a b - circK k a b = (k + 1) * (k + 2) * (a * b) := by
  simp only [circK_eq_add_add_mul]
  have e : (a + b + k * a * b) * (a + b + k * a * b)
      = a * a + b * b + 2 * (a * b) + 2 * k * (a * a) * b + 2 * k * a * (b * b)
        + k * k * (a * a) * (b * b) := by constructive_ring
  rw [e, ha, hb]; constructive_ring

/-- At k = −1 (OR) idempotents stay idempotent. -/
theorem or_keeps_idem (a b : R) (ha : a * a = a) (hb : b * b = b) :
    circK (-1) a b * circK (-1) a b = circK (-1) a b := by
  have h := idem_defect (-1) a b ha hb; constructive_arith

/-- At k = −2 (XOR) idempotents stay idempotent. -/
theorem xor_keeps_idem (a b : R) (ha : a * a = a) (hb : b * b = b) :
    circK (-2) a b * circK (-2) a b = circK (-2) a b := by
  have h := idem_defect (-2) a b ha hb; constructive_arith

/-- AND (the product, the corner cell) keeps idempotents for free. -/
theorem and_keeps_idem (a b : R) (ha : a * a = a) (hb : b * b = b) :
    (a * b) * (a * b) = a * b := by
  have : (a * b) * (a * b) = (a * a) * (b * b) := by constructive_ring
  rw [this, ha, hb]

/-- The distributivity defect: a(b ◯[k] c) − (ab ◯[k] ac) = k·abc(1 − a). -/
theorem dist_defect (k a b c : R) :
    a * circK k b c - circK k (a * b) (a * c) = k * a * b * c * (1 - a) := by
  unfold circK; constructive_ring

/-- On an idempotent, AND distributes over every dial value (so over OR and over XOR). -/
theorem dist_on_idem (k a b c : R) (ha : a * a = a) :
    a * circK k b c = circK k (a * b) (a * c) := by
  have h := dist_defect k a b c
  have : k * a * b * c * (1 - a) = k * b * c * (a - a * a) := by constructive_ring
  rw [ha] at this; constructive_arith

/-- The absorption defect: a ◯[−1] (ab) = a + ab(1 − a). -/
theorem absorb_defect (a b : R) : circK (-1) a (a * b) = a + a * b * (1 - a) := by
  unfold circK; constructive_ring

/-- Absorption, both ways, on idempotents: a ∨ (a ∧ b) = a and a ∧ (a ∨ b) = a. -/
theorem absorb_on_idem (a b : R) (ha : a * a = a) :
    circK (-1) a (a * b) = a ∧ a * circK (-1) a b = a := by
  constructor
  · rw [absorb_defect]
    have : a * b * (1 - a) = b * (a - a * a) := by constructive_ring
    rw [this, ha]; constructive_ring
  · have : a * circK (-1) a b = a * a + b * (a - a * a) := by
      rw [show circK (-1) a b = (1 + -1 * a) * b + a from Moves.compose_apply (-1) a b]; constructive_ring
    rw [this, ha]; constructive_ring

/-- OR is idempotent exactly on idempotents: a ◯[−1] a − a = a − a². -/
theorem or_self (a : R) : circK (-1) a a - a = a - a * a := by
  unfold circK; constructive_ring

/-- XOR of a thing with itself: a ◯[−2] a = 2(a − a²), zero on idempotents (self-inverse). -/
theorem xor_self (a : R) : circK (-2) a a = 2 * (a - a * a) := by
  unfold circK; constructive_ring

theorem xor_self_idem (a : R) (ha : a * a = a) : circK (-2) a a = 0 := by
  rw [xor_self, ha]; constructive_ring

/-- OR is XOR corrected by AND: a ∨ b = (a ⊕ b) ⊕ (a ∧ b) on idempotents. -/
theorem or_from_xor_and (a b : R) (ha : a * a = a) (hb : b * b = b) :
    circK (-1) a b = circK (-2) (circK (-2) a b) (a * b) := by
  simp only [circK_eq_add_add_mul]
  have e : a + b + -2 * a * b + a * b + -2 * (a + b + -2 * a * b) * (a * b)
      = a + b - a * b - 2 * ((a * a) * b) - 2 * (a * (b * b)) + 4 * ((a * a) * (b * b)) := by constructive_ring
  rw [e, ha, hb]; constructive_ring

/-- XOR from OR and AND: a ⊕ b = (a ∨ b)·(1 − ab) on idempotents. -/
theorem xor_from_or_and (a b : R) (ha : a * a = a) (hb : b * b = b) :
    circK (-2) a b = circK (-1) a b * (1 - a * b) := by
  simp only [circK_eq_add_add_mul]
  have e : (a + b + -1 * a * b) * (1 - a * b)
      = a + b - a * b - (a * a) * b - a * (b * b) + (a * a) * (b * b) := by constructive_ring
  rw [e, ha, hb]; constructive_ring

/-- OR's wall is "true": 1 absorbs everything under ◯[−1]. -/
theorem or_wall (b : R) : circK (-1) 1 b = 1 :=
  (Moves.yield_composition_with_absorbing_element_equal_absorbing_element
    (show 1 + -1 * 1 = (0 : R) by constructive_ring) b).1

/-- The order of the Boolean lattice, read on the dial: on idempotents
    a ◯[−1] b = b exactly when a·b = a. -/
theorem order_iff (a b : R) :
    circK (-1) a b - b = a - a * b := by
  unfold circK; constructive_ring

end Ring

/-- On the integers: 1 ◯[k] 1 is a truth value exactly at k = −1 and k = −2. -/
theorem bits_closed_iff (k : Int) :
    (circK k (1:Int) 1 = 0 ∨ circK k (1:Int) 1 = 1) ↔ (k = -2 ∨ k = -1) := by
  unfold circK; constructor <;> intro h <;> constructive_linarith_cases

/-- n trues folded with OR give 1: [n]_q at q = 0. -/
theorem fold_or_trues (n : Nat) : wpow (-1 : Int) 1 (n + 1) = 1 := by
  rw [wpow_neg_one, show (1 : Int) - 1 = 0 from rfl, Semiring.pow_succ, Semiring.mul_zero]; rfl

/-- n trues folded with XOR give n mod 2: [n]_q at q = −1. -/
theorem fold_xor_trues (n : Nat) : wpow (-2 : Int) 1 n = (n % 2 : Nat) := by
  induction n with
  | zero => simp [wpow]
  | succ n ih =>
    simp only [wpow] at *; rw [ih]; unfold circK
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, WholeNumberFacts.succ_mod_two_of_mod_two_eq_zero h]; decide
    · rw [h, WholeNumberFacts.succ_mod_two_of_mod_two_eq_one h]; decide

/-! ## 2. XOR's wall is the fair coin: the one-time pad -/

/-- XOR's wall sits at 1/2: a fair key bit hides any message bit (Shannon's one-time pad).
    This is the library's `circK_wall` at k = −2, read as a truth value. -/
theorem one_time_pad (m : Moves.Fraction) : circK (-2) m (1 / 2) = 1 / 2 := by
  have h := circK_wall (-2 : Moves.Fraction) m (by decide)
  have e : (-1 : Moves.Fraction) / (-2) = 1 / 2 := by constructive_arith
  rw [e] at h; exact h

/-! ## 3. Fuzzy logic: Hamacher's family on the landscape -/

/-- Hamacher's t-conorm with parameter γ (Hamacher 1978). -/
def hamS (γ a b : Moves.Fraction) : Moves.Fraction := (a + b + (γ - 2) * a * b) / (1 + (γ - 1) * a * b)

/-- Hamacher's t-norm with parameter γ. -/
def hamT (γ a b : Moves.Fraction) : Moves.Fraction := a * b / (γ + (1 - γ) * (a + b - a * b))

/-- Odds: x/(1 − x). -/
def odds (x : Moves.Fraction) : Moves.Fraction := x / (1 - x)

/-- Every Hamacher t-conorm composes on two dials, k = γ − 2 and d = 1 − γ. -/
theorem hamS_eq_composeOnTwoDials (γ a b : Moves.Fraction) : hamS γ a b = composeOnTwoDials (γ - 2) (1 - γ) a b := by
  unfold hamS; simp only [composeOnTwoDials_eq_div]
  have : 1 + (γ - 1) * a * b = 1 - (1 - γ) * a * b := by constructive_ring
  rw [this]

/-- And they all sit on the line p + q = −1. -/
theorem hamacher_line (γ : Moves.Fraction) : (γ - 2) + (1 - γ) = -1 := by constructive_ring

/-- γ = 1 is the probabilistic sum, the dial at k = −1 (no bend). -/
theorem ham_one (a b : Moves.Fraction) : hamS 1 a b = circK (-1) a b := by
  unfold hamS circK; constructive_arith

/-- γ = 2 is the Einstein sum (a + b)/(1 + ab): relativity's point (0, −1). -/
theorem ham_two (a b : Moves.Fraction) : hamS 2 a b = composeOnTwoDials 0 (-1) a b := by
  unfold hamS; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- γ = 0 sits at (−2, 1), on the border parabola p² = 4q (a double wall). -/
theorem ham_zero_cusp : hamS 0 = composeOnTwoDials (-2) 1 ∧ (-2 : Moves.Fraction) * (-2) = 4 * 1 := by
  refine ⟨?_, by constructive_ring⟩
  funext a b; unfold hamS; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- The miss of a Hamacher t-conorm does not depend on γ:
    1 − S_γ(a, b) = (1 − a)(1 − b)/(1 + (γ − 1)ab). -/
theorem hamS_miss (γ a b : Moves.Fraction) (h : 1 + (γ - 1) * a * b ≠ 0) :
    1 - hamS γ a b = (1 - a) * (1 - b) / (1 + (γ - 1) * a * b) := by
  unfold hamS; constructive_arith

/-- **Hamacher is the dial on odds.** odds(S_γ(a, b)) = odds a ◯[γ] odds b. -/
theorem hamS_odds (γ a b : Moves.Fraction) (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0)
    (h : 1 + (γ - 1) * a * b ≠ 0) :
    odds (hamS γ a b) = circK γ (odds a) (odds b) := by
  unfold odds
  rw [hamS_miss γ a b h]
  have hab : (1 - a) * (1 - b) ≠ 0 := by
    intro e
    have : (1 - a) * (1 - b) / (1 - b) = 0 := by rw [e]; constructive_linarith
    have : (1 - a) * (1 - b) / (1 - b) = 1 - a := by constructive_arith
    constructive_arith
  have s1 : hamS γ a b / ((1 - a) * (1 - b) / (1 + (γ - 1) * a * b))
      = (a + b + (γ - 2) * a * b) / ((1 - a) * (1 - b)) := by
    unfold hamS; constructive_arith
  have s2 : circK γ (a / (1 - a)) (b / (1 - b))
      = (a + b + (γ - 2) * a * b) / ((1 - a) * (1 - b)) := by
    unfold circK
    have e1 : a / (1 - a) = a * (1 - b) / ((1 - a) * (1 - b)) := by constructive_arith
    have e2 : b / (1 - b) = b * (1 - a) / ((1 - a) * (1 - b)) := by constructive_arith
    rw [e1, e2]; constructive_arith
  rw [s1, s2]

/-- De Morgan: Hamacher's t-norm is the mirror of its t-conorm, T(a, b) = 1 − S(1 − a, 1 − b). -/
theorem hamT_mirror (γ a b : Moves.Fraction) (h : γ + (1 - γ) * (a + b - a * b) ≠ 0) :
    hamT γ a b = 1 - hamS γ (1 - a) (1 - b) := by
  unfold hamT hamS
  have e : 1 + (γ - 1) * (1 - a) * (1 - b) = γ + (1 - γ) * (a + b - a * b) := by constructive_ring
  rw [e]; constructive_arith

/-- On truth values every Hamacher t-conorm with γ ≠ 0 is OR. -/
theorem hamS_bits (γ : Moves.Fraction) (hγ : γ ≠ 0) :
    hamS γ 0 0 = 0 ∧ hamS γ 0 1 = 1 ∧ hamS γ 1 0 = 1 ∧ hamS γ 1 1 = 1 := by
  unfold hamS
  refine ⟨by constructive_linarith, by constructive_arith, by constructive_arith, ?_⟩
  have : (1 : Moves.Fraction) + 1 + (γ - 2) * 1 * 1 = γ := by constructive_ring
  have h2 : (1 : Moves.Fraction) + (γ - 1) * 1 * 1 = γ := by constructive_ring
  rw [this, h2]; constructive_arith

/-! ## 4. Logic of the rungs: the fused exponent carries arithmetic -/

/-- The fused exponent at base 1 is 2^(n+1) − 1, so it tells exponents apart. -/
theorem fexp_one_inj (m n : Nat) : fexp 1 m = fexp 1 n ↔ m = n := by
  constructor
  · intro h
    have hm := fexp_lift 1 m
    have hn := fexp_lift 1 n
    have : (1 + 1) ^ (m + 1) = (1 + 1) ^ (n + 1) := by constructive_linarith
    have := (WholeNumberFacts.pow_right_inj (a := 2) (by decide)).mp this
    constructive_linarith
  · intro h; rw [h]

/-- The circle operation is definable from the fused exponent alone:
    b ◯ c = d exactly when fexp (fexp a b) c = fexp a d for every a (the tower law). -/
theorem circ_definable (b c d : Nat) :
    b ◯ c = d ↔ ∀ a, fexp (fexp a b) c = fexp a d := by
  constructor
  · intro h a; rw [fexp_tower, h]
  · intro h
    have := h 1
    rw [fexp_tower] at this
    exact (fexp_one_inj _ _).mp this

/-- Shifted add (rung 0) is definable from the fused exponent and the circle operation:
    b + c + 1 = d exactly when fexp a b ◯ fexp a c = fexp a d for every a. -/
theorem sadd_definable (b c d : Nat) :
    sadd b c = d ↔ ∀ a, (fexp a b) ◯ (fexp a c) = fexp a d := by
  constructor
  · intro h a; rw [← fexp_sadd, h]
  · intro h
    have := h 1
    rw [← fexp_sadd] at this
    exact (fexp_one_inj _ _).mp this

/-- Zero is definable from the fused exponent: the only right identity. -/
theorem zero_definable (y : Nat) : (∀ a, fexp a y = a) ↔ y = 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [← fexp_zero_right 1] at h1
    exact (fexp_one_inj _ _).mp h1
  · intro h a; rw [h, fexp_zero_right]

/-- With 0 in hand the successor is shifted add with 0, and plain + is shifted add, shifted back. -/
theorem succ_and_add (x y z : Nat) : sadd x 0 = x + 1 ∧ (x + y = z ↔ sadd x y = z + 1) := by
  unfold sadd; exact ⟨rfl, Nat.add_right_cancel_iff.symm⟩

/-- The circle operation alone is multiplication in disguise: the lift x ↦ x + 1 carries (Nat, ◯, 0)
    onto the positive numbers under ×, one-to-one. -/
theorem lift_iso (a b : Nat) : (a ◯ b) + 1 = (a + 1) * (b + 1) ∧ (a + 1 = b + 1 → a = b) :=
  ⟨circ_add_one a b, fun h => by constructive_linarith⟩

end LogicSets
