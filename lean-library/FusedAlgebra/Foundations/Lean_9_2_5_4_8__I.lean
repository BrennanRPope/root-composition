/-
# i from the operation (9.2.5.4.8)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_8__i/

  Brennan (Dec 12, 2026, call): "after we get pi, I'm looking to uh, go for i next. Even though you just said we
  didn't need complex numbers, I'm kind of curious if we could derive i as well."

  The story in four steps:
  1. On the line the operation has no half of the half turn: no fraction q has q ∘ q = −2 (dial 1), because
     1 + q ∘ q = (1 + q)² is never negative (`no_fraction_halves_the_half_turn`).
  2. cos's sign pattern 1, 0, −1, 0, … and sin's 0, 1, 0, −1, … are one pattern seen twice: one step takes the pair
     (cos's sign, sin's sign) to the next by the quarter turn (x, y) ↦ (−y, x) (`quarter_turn_steps_the_patterns`).
     That turn done twice is −1 (`quarter_turn_twice`): it is the missing half of the half turn, written in pairs.
  3. Call the pair (0, 1) i and multiply pairs so that multiplying by i is the quarter turn. Then i · i = −1 and the
     n-th power of i is (cos's n-th sign, sin's n-th sign) (`i_squared_equal_neg_one`, `i_pow_equal_signs`).
  4. So the series of exp at i·t splits term by term into cos t's terms and sin t's terms, and its sums land in the
     brackets of cos t and sin t: e^(it) = cos t + i sin t (`exp_i_t_lands_in_cos_sin`). At t = π the check
     `exp_i_pi_four_places` puts cos at −1 and sin through 0 at both ends of π's four-place bracket.

  Known math: all of it (Euler 1748; i² = −1 as the quarter turn, Wessel 1799, Argand 1806). Ours: the reading of i
  as the missing half of the operation's half turn, the patterns cw/sw of page 9.2.5.4.5, and the brackets.
  The integer version (q = −1 + i lifts to i) is `q_lifts_to_i` on page 3.1.5 (EIPi). Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_7__Pi
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber

namespace Moves.Limits.QuarterTurn

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.Trig
open CircleOp (ComplexNumber)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-! ## 1. The line has no half of the half turn -/

/-- On the line, no fraction done twice by the operation (dial 1) gives −2, the half turn (its lift is −1):
    1 + (q + q + q·q) = (1 + q)² ≥ 0 > −1. -/
theorem no_fraction_halves_the_half_turn (q : α) : q + q + q * q ≠ -2 := by
  intro h
  have := Moves.Missing.sq_nonneg (1 + q)
  have := OrderedFieldFacts.zero_lt_one (α := α)
  constructive_linarith

/-! ## 2. Points of the plane and the quarter turn -/

/-- A pair of fractions (x, y): a point of the plane, read x + y·i once i is found. It is the shared
    complex record of page 7.2.2 with fraction parts (in any ordered field), so sums and products are `ComplexNumber.add` and
    `ComplexNumber.mul`. -/
abbrev Pt (α : Type) : Type := ComplexNumber α

namespace Pt

def neg (u : Pt α) : Pt α := ⟨-u.re, -u.im⟩
/-- A fraction on the line: (c, 0). -/
def ofRat (c : α) : Pt α := ⟨c, 0⟩
/-- Stretch by a fraction. -/
def scale (c : α) (u : Pt α) : Pt α := ⟨c * u.re, c * u.im⟩

/-- **The quarter turn** (x, y) ↦ (−y, x). -/
def turn (u : Pt α) : Pt α := ⟨-u.im, u.re⟩

/-- The quarter turn done twice is −1: the half turn of the line, now with a half. -/
theorem quarter_turn_twice (u : Pt α) : turn (turn u) = neg u := rfl

/-- Four quarter turns come back. -/
theorem quarter_turn_four (u : Pt α) : turn (turn (turn (turn u))) = u :=
  ComplexNumber.ext (OrderedFieldFacts.neg_neg u.re) (OrderedFieldFacts.neg_neg u.im)

/-- The quarter turn keeps length: (−y)² + x² = x² + y². -/
theorem quarter_turn_keeps_length (u : Pt α) :
    (turn u).re * (turn u).re + (turn u).im * (turn u).im = u.re * u.re + u.im * u.im := by
  show -u.im * -u.im + u.re * u.re = _; constructive_ring

/-- **The two sign patterns are one**: the pair (cos's n-th sign, sin's n-th sign) steps to the next by the quarter
    turn (from cw (n + 1) = −sw n and sw (n + 1) = cw n on page 9.2.5.4.5). -/
theorem quarter_turn_steps_the_patterns (n : Nat) :
    turn (⟨cw n, sw n⟩ : Pt α) = ⟨cw (n + 1), sw (n + 1)⟩ := by
  show (⟨-sw n, cw n⟩ : Pt α) = _
  rw [cw_succ, sw_succ]

/-! ## 3. i, and multiplying pairs -/

/-! **i** = (0, 1) is `ComplexNumber.imaginaryUnit` of page 7.2.2, the quarter turn's image of 1. Multiplying pairs is `ComplexNumber.mul`:
    (a, b)(c, d) = (ac − bd, ad + bc), the one rule that is the fraction product on the line and makes
    multiplying by i the quarter turn. -/

theorem i_equal_turn_of_one : (ComplexNumber.imaginaryUnit : Pt α) = turn (ofRat (1 : α)) :=
  ComplexNumber.ext (show (0 : α) = -0 by constructive_ring) rfl

theorem mul_i_equal_quarter_turn (u : Pt α) : ComplexNumber.mul ComplexNumber.imaginaryUnit u = turn u := by
  apply ComplexNumber.ext <;> simp only [ComplexNumber.mul, ComplexNumber.imaginaryUnit, turn] <;> constructive_ring

theorem mul_on_the_line (a c : α) : ComplexNumber.mul (ofRat a) (ofRat c) = ofRat (a * c) := by
  apply ComplexNumber.ext <;> simp only [ComplexNumber.mul, ofRat] <;> constructive_ring

/-- **i · i = −1.** -/
theorem i_squared_equal_neg_one : ComplexNumber.mul ComplexNumber.imaginaryUnit ComplexNumber.imaginaryUnit = ofRat (-1 : α) := ComplexNumber.mul_imaginaryUnit_imaginaryUnit_eq_wall

/-- iⁿ. -/
def ipow : Nat → Pt α
  | 0 => ofRat (1 : α)
  | n + 1 => ComplexNumber.mul ComplexNumber.imaginaryUnit (ipow n)

/-- **iⁿ = (cos's n-th sign, sin's n-th sign)**: the patterns 1, 0, −1, 0 and 0, 1, 0, −1 are the two parts of
    the powers of i. -/
theorem i_pow_equal_signs : ∀ n, (ipow n : Pt α) = ⟨cw n, sw n⟩
  | 0 => rfl
  | n + 1 => by
    simp only [ipow]; rw [i_pow_equal_signs n, mul_i_equal_quarter_turn, quarter_turn_steps_the_patterns]

end Pt

/-! ## 4. e^(it) = cos t + i sin t, in brackets -/

/-- The n-th term of exp's series at i·t: (it)ⁿ/n! = iⁿ · tⁿ/n!. -/
def expITerm (t : α) (n : Nat) : Pt α := Pt.scale (expTerm t n) (Pt.ipow n)

/-- The sum of the first N terms of exp's series at i·t. -/
def expISum (t : α) : Nat → Pt α
  | 0 => Pt.ofRat (0 : α)
  | N + 1 => ComplexNumber.add (expISum t N) (expITerm t N)

/-- Term by term, exp at i·t is cos t's term plus i times sin t's term. -/
theorem expITerm_parts (t : α) (n : Nat) : expITerm t n = ⟨cp t n, sp t n⟩ := by
  simp only [expITerm, cp, sp]; rw [Pt.i_pow_equal_signs]
  apply ComplexNumber.ext <;> simp only [Pt.scale] <;> constructive_ring

/-- The sums split the same way. -/
theorem expISum_parts (t : α) : ∀ N, expISum t N = ⟨rsum (cp t) N, rsum (sp t) N⟩
  | 0 => rfl
  | N + 1 => by
    simp only [expISum, rsum]; rw [expISum_parts t N, expITerm_parts]; rfl

/-- **e^(it) = cos t + i sin t**: for every step m, from some point on every sum of exp's series at i·t has its
    first part inside cos t's step-m cuts and its second part inside sin t's. -/
theorem exp_i_t_lands_in_cos_sin (t : α) (m : Nat) :
    ∃ N0, ∀ N, N0 ≤ N → (cos t).Holds m (expISum t N).re ∧ (sin t).Holds m (expISum t N).im := by
  obtain ⟨A, hA⟩ := cos_holds t m
  obtain ⟨B, hB⟩ := sin_holds t m
  refine ⟨A + B, fun N hN => ?_⟩
  rw [expISum_parts]
  exact ⟨hA N (by constructive_linarith), hB N (by constructive_linarith)⟩

end Generic

/-- **e^(iπ) = −1, checked to four places**: at both ends of π's four-place bracket (3.1415 ≤ π ≤ 3.1416), cos is
    within 0.0001 of −1, and sin is above 0 at the left end and below 0 at the right, so it passes through 0 inside
    the bracket. A check at two fractions, not cos π = −1 itself, computed on the fractions of page 9.2.5.7. -/
theorem exp_i_pi_four_places :
    ofRat (31415 / 10000 : Moves.Fraction) ≤ pi ∧ pi ≤ ofRat (31416 / 10000 : Moves.Fraction) ∧
    ofRat (-10001 / 10000 : Moves.Fraction) ≤ cos (31415 / 10000 : Moves.Fraction) ∧ cos (31415 / 10000 : Moves.Fraction) ≤ ofRat (-9999 / 10000 : Moves.Fraction) ∧
    ofRat (-10001 / 10000 : Moves.Fraction) ≤ cos (31416 / 10000 : Moves.Fraction) ∧ cos (31416 / 10000 : Moves.Fraction) ≤ ofRat (-9999 / 10000 : Moves.Fraction) ∧
    ofRat (9 / 100000 : Moves.Fraction) ≤ sin (31415 / 10000) ∧ sin (31416 / 10000) ≤ ofRat (-7 / 1000000 : Moves.Fraction) := by
  have hl : (0 : Moves.Fraction) ≤ 31415 / 10000 := by decide +kernel
  have hr : (0 : Moves.Fraction) ≤ 31416 / 10000 := by decide +kernel
  obtain ⟨p1, p2⟩ := pi_four_places (α := Moves.Fraction)
  refine ⟨p1, p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (-10001 / 10000 : Moves.Fraction) ≤ altSum (cosTerm (31415 / 10000 : Moves.Fraction)) (2 * cosStart (31415 / 10000 : Moves.Fraction) + 2 * 1) := by
      decide +kernel
    have := (cos (31415 / 10000 : Moves.Fraction)).lo_le_hi_any 1 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (31415 / 10000 : Moves.Fraction)) (2 * cosStart (31415 / 10000 : Moves.Fraction) + (2 * 1 + 1)) ≤ (-9999 / 10000 : Moves.Fraction) := by
      decide +kernel
    have := (cos (31415 / 10000 : Moves.Fraction)).lo_le_hi_any m 1
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (-10001 / 10000 : Moves.Fraction) ≤ altSum (cosTerm (31416 / 10000 : Moves.Fraction)) (2 * cosStart (31416 / 10000 : Moves.Fraction) + 2 * 1) := by
      decide +kernel
    have := (cos (31416 / 10000 : Moves.Fraction)).lo_le_hi_any 1 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (31416 / 10000 : Moves.Fraction)) (2 * cosStart (31416 / 10000 : Moves.Fraction) + (2 * 1 + 1)) ≤ (-9999 / 10000 : Moves.Fraction) := by
      decide +kernel
    have := (cos (31416 / 10000 : Moves.Fraction)).lo_le_hi_any m 1
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu
  · simp only [sin, hl, ↓reduceDIte]
    apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (9 / 100000 : Moves.Fraction) ≤ altSum (sinTerm (31415 / 10000)) (2 * expStart (31415 / 10000 : Moves.Fraction) + 2 * 1) := by
      decide +kernel
    have := (sinOfNonneg (31415 / 10000) hl).lo_le_hi_any 1 m
    have he : (sinOfNonneg (31415 / 10000) hl).lo 1 =
        altSum (sinTerm (31415 / 10000)) (2 * expStart (31415 / 10000 : Moves.Fraction) + 2 * 1) := ofAlternatingFrom_lo _ _ _ _ 1
    rw [he] at this
    exact OrderedFieldFacts.le_trans hs this
  · simp only [sin, hr, ↓reduceDIte]
    apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (sinTerm (31416 / 10000)) (2 * expStart (31416 / 10000 : Moves.Fraction) + (2 * 1 + 1)) ≤ (-7 / 1000000 : Moves.Fraction) := by
      decide +kernel
    have := (sinOfNonneg (31416 / 10000) hr).lo_le_hi_any m 1
    have he : (sinOfNonneg (31416 / 10000) hr).hi 1 =
        altSum (sinTerm (31416 / 10000)) (2 * expStart (31416 / 10000 : Moves.Fraction) + (2 * 1 + 1)) := ofAlternatingFrom_hi _ _ _ _ 1
    rw [he] at this
    exact OrderedFieldFacts.le_trans this hu

end Moves.Limits.QuarterTurn
