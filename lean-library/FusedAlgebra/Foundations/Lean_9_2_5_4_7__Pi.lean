import FusedAlgebra.Topics.Lean_0_3_2__Pi
import FusedAlgebra.Foundations.Lean_9_2_5_4_6__Log
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

/-!
# π as a number (9.2.5.4.7)

Page 0.3.2 builds Machin's brackets for π from the circle operation over the Gaussian numbers: four steps of
i/5 and one step back of i/239 land exactly on the 45° ray, and Gregory's sums measure each step. It proves
the brackets nest. Here they close: the gap after N rounds is at most 20/(4N + 1), so the brackets are one
number, `pi`, and the 50 places proved there are places of that number.

Everything here holds in any ordered field whose whole numbers are unbounded. The digit checks are computed once
on the fractions (page 9.2.5.7) and carried into the field by the embedding of the fractions, so they cost no
axiom of choice.
-/

namespace Moves.Limits

open Bracket PiCircle Moves.ProofGolf.Alternating

section PiGeneric
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast

namespace PiNumber

-- `pow_le_one'`: same statement as `Moves.Limits.pow_le_one_of_le_one`, kept there (one proof per fact, Dec 17, 2026).

/-- Gregory's k-th term times 2k + 1 is x^(2k+1), at most 1 for 0 ≤ x ≤ 1. -/
theorem gt_mul_le_one {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) :
    gt x k * ((2 * k + 1 : Nat) : α) ≤ 1 := by
  unfold gt
  have hd : ((2 * k + 1 : Nat) : α) ≠ 0 :=
    OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.mpr (Nat.succ_pos (2 * k)))
  rw [OrderedFieldFacts.div_mul_cancel hd]
  exact Moves.Limits.pow_le_one_of_le_one h0 h1 _

/-- One more term of Gregory's sum at an even count adds the term itself. -/
theorem greg_even_succ (x : α) (N : Nat) : greg x (2 * N + 1) = greg x (2 * N) + gt x (2 * N) := by
  rw [greg, neg_one_pow_even]; constructive_ring

/-- The gap of the Machin bracket after N rounds: 16 times one Gregory term at 1/5 plus 4 times one at 1/239. -/
theorem machin_gap (N : Nat) :
    machinHi N - machinLo N = 16 * gt (1 / 5 : α) (2 * N) + 4 * gt (1 / 239) (2 * N) := by
  unfold machinHi machinLo
  rw [greg_even_succ (1 / 5), greg_even_succ (1 / 239)]
  constructive_ring

/-- So the gap times 4N + 1 is at most 20. -/
theorem machin_gap_mul_le (N : Nat) : (machinHi N - machinLo N) * ((4 * N + 1 : Nat) : α) ≤ 20 := by
  rw [machin_gap]
  have hc : ((4 * N + 1 : Nat) : α) = ((2 * (2 * N) + 1 : Nat) : α) := by rw [← Nat.mul_assoc]
  have a := gt_mul_le_one (x := (1 / 5 : α)) (one_div_succ_bounds 4).1 (one_div_succ_bounds 4).2 (2 * N)
  have b := gt_mul_le_one (x := (1 / 239 : α)) (one_div_succ_bounds 238).1 (one_div_succ_bounds 238).2 (2 * N)
  rw [hc]
  constructive_linarith

end PiNumber

open PiNumber in
/-- **π** as a number: Machin's brackets from the circle operation over the Gaussian numbers (page 0.3.2),
    16·(Gregory at 1/5) − 4·(Gregory at 1/239), even sums below and odd sums above. The gap after N rounds is
    at most 20/(4N + 1), so they close. -/
def pi [OrderedFieldFacts.WholeNumbersUnbounded α] : Bracket α where
  lo := machinLo
  hi := machinHi
  lo_le_hi := machin_lo_le_hi
  lo_up n := (machin_nested n).1
  hi_down n := (machin_nested n).2
  narrows ε hε := by
    let N := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (20 * ε⁻¹)
    have hN : 20 * ε⁻¹ ≤ (N : α) := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _
    have hεN : 20 ≤ ε * (N : α) := by
      have h : ε * (20 * ε⁻¹) ≤ ε * (N : α) :=
        yield_product_monotone_in_one_input .weak .second hN (yield_weak_bound_from_strict_bound hε)
      have hm : ε * ε⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hε)
      constructive_linarith
    refine ⟨N, ?_⟩
    have hg := machin_gap_mul_le (α := α) N
    have hc : ((4 * N + 1 : Nat) : α) = 4 * (N : α) + 1 := by
      rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul, Lean.Grind.Semiring.natCast_one,
        ← Lean.Grind.Semiring.ofNat_eq_natCast 4]
    rw [hc] at hg
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := N)
    have hpos : (0 : α) < 4 * (N : α) + 1 := by constructive_linarith
    have h3 : 0 ≤ ε * (3 * (N : α) + 1) :=
      yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hε) (by constructive_linarith)
    have hfin : (machinHi N - machinLo N) * (4 * (N : α) + 1) ≤ ε * (4 * (N : α) + 1) := by
      constructive_linarith
    exact OrderedFieldFacts.le_of_mul_le_mul_right hfin hpos

/-- Reads a check on the Machin ends, done on fractions, as the same check in the field. -/
private theorem le_lo_of_fraction {q : Moves.Fraction} {N : Nat} (h : q ≤ machinLo N) :
    Moves.Fraction.cast (α := α) q ≤ machinLo N := by
  have := Moves.Fraction.cast_le (α := α) h; rwa [cast_machinLo] at this

private theorem hi_le_of_fraction {q : Moves.Fraction} {N : Nat} (h : machinHi N ≤ q) :
    machinHi N ≤ Moves.Fraction.cast (α := α) q := by
  have := Moves.Fraction.cast_le (α := α) h; rwa [cast_machinHi] at this

variable [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- π to four places, 3.1415 ≤ π ≤ 3.1416, by yield floor and yield upper bound of limit by every lower bracket end.
    The two end checks are computed on fractions and carried into the field. -/
theorem pi_four_places : ofRat (31415 / 10000 : α) ≤ pi ∧ pi ≤ ofRat (31416 / 10000 : α) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (31415 / 10000 : α) ≤ pi.lo 2 := by
      have := le_lo_of_fraction (α := α) (q := 31415 / 10000) (N := 2) (by decide +kernel)
      rwa [Moves.Fraction.cast_div, Moves.Fraction.cast_ofNat, Moves.Fraction.cast_ofNat] at this
    exact OrderedFieldFacts.le_trans hs (pi.lo_le_hi_any 2 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : pi.hi 2 ≤ (31416 / 10000 : α) := by
      have := hi_le_of_fraction (α := α) (q := 31416 / 10000) (N := 2) (by decide +kernel)
      rwa [Moves.Fraction.cast_div, Moves.Fraction.cast_ofNat, Moves.Fraction.cast_ofNat] at this
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 2) hu

/-- π to fifty places: the bracket of page 0.3.2 after 22 rounds, now places of the number itself. -/
theorem pi_fifty_places :
    ofRat (314159265358979323846264338327950288419716939937510 / 10 ^ 50 : α) ≤ pi ∧
    pi ≤ ofRat (314159265358979323846264338327950288419716939937511 / 10 ^ 50 : α) := by
  obtain ⟨hl, hh⟩ := machin_50_digits
  have hl' := le_lo_of_fraction (α := α) (OrderedFieldFacts.le_of_lt hl)
  have hh' := hi_le_of_fraction (α := α) (OrderedFieldFacts.le_of_lt hh)
  rw [Moves.Fraction.cast_div, Moves.Fraction.cast_pow, Moves.Fraction.cast_ofNat, Moves.Fraction.cast_ofNat]
    at hl' hh'
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    exact OrderedFieldFacts.le_trans hl' (pi.lo_le_hi_any 22 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 22) hh'

end PiGeneric

/-- A check against cos at two fractions: cos is above 0 at 1.5707 and below 0 at 1.5708, and 2 · 1.5707 ≤ π ≤
    2 · 1.5708. So cos changes sign where π/2 sits, to four places. A check, not the identity cos (π/2) = 0, computed
    on the fractions of page 9.2.5.7. -/
theorem cos_changes_sign_beside_half_pi :
    ofRat (1 / 1000000 : Moves.Fraction) ≤ cos (15707 / 10000 : Moves.Fraction) ∧ cos (15708 / 10000 : Moves.Fraction) ≤ ofRat (-1 / 1000000 : Moves.Fraction) ∧
    ofRat (2 * (15707 / 10000) : Moves.Fraction) ≤ pi ∧ pi ≤ ofRat (2 * (15708 / 10000) : Moves.Fraction) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (1 / 1000000 : Moves.Fraction) ≤ altSum (cosTerm (15707 / 10000 : Moves.Fraction)) (2 * cosStart (15707 / 10000 : Moves.Fraction) + 2 * 5) := by
      decide +kernel
    have := (cos (15707 / 10000 : Moves.Fraction)).lo_le_hi_any 5 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (15708 / 10000 : Moves.Fraction)) (2 * cosStart (15708 / 10000 : Moves.Fraction) + (2 * 5 + 1)) ≤ (-1 / 1000000 : Moves.Fraction) := by
      decide +kernel
    have := (cos (15708 / 10000 : Moves.Fraction)).lo_le_hi_any m 5
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (2 * (15707 / 10000) : Moves.Fraction) ≤ pi.lo 2 := by show (2 * (15707 / 10000) : Moves.Fraction) ≤ machinLo 2; decide +kernel
    exact OrderedFieldFacts.le_trans hs (pi.lo_le_hi_any 2 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : pi.hi 2 ≤ (2 * (15708 / 10000) : Moves.Fraction) := by show machinHi 2 ≤ (2 * (15708 / 10000) : Moves.Fraction); decide +kernel
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 2) hu

end Moves.Limits
