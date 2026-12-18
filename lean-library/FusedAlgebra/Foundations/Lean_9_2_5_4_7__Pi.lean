import FusedAlgebra.Topics.Lean_0_3_2__Pi
import FusedAlgebra.Foundations.Lean_9_2_5_4_6__Log
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

/-!
# π as a number (9.2.5.4.7)

Page 0.3.2 builds Machin's brackets for π from the circle operation over the Gaussian numbers: four steps of
i/5 and one step back of i/239 land exactly on the 45° ray, and Gregory's sums measure each step. It proves
the brackets nest. Here they close: the gap after N rounds is at most 20/(4N + 1), so the brackets are one
number, `pi`, and the 50 places proved there are places of that number.
-/

namespace Moves.Limits

open Bracket PiCircle Moves.ProofGolf.Alternating

namespace PiNumber

-- `pow_le_one'`: same statement as `Moves.Limits.pow_le_one_of_le_one`, kept there (one proof per fact, Dec 17, 2026).

/-- Gregory's k-th term times 2k + 1 is x^(2k+1), at most 1 for 0 ≤ x ≤ 1. -/
theorem gt_mul_le_one {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) :
    gt x k * ((2 * k + 1 : Nat) : Rat) ≤ 1 := by
  unfold gt
  have hd : ((2 * k + 1 : Nat) : Rat) ≠ 0 :=
    OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.mpr (by constructive_linarith : 0 < 2 * k + 1))
  rw [OrderedFieldFacts.div_mul_cancel hd]
  exact Moves.Limits.pow_le_one_of_le_one h0 h1 _

/-- One more term of Gregory's sum at an even count adds the term itself. -/
theorem greg_even_succ (x : Rat) (N : Nat) : greg x (2 * N + 1) = greg x (2 * N) + gt x (2 * N) := by
  rw [greg, neg_one_pow_even]; constructive_ring

/-- The gap of the Machin bracket after N rounds: 16 times one Gregory term at 1/5 plus 4 times one at 1/239. -/
theorem machin_gap (N : Nat) :
    machinHi N - machinLo N = 16 * gt (1 / 5) (2 * N) + 4 * gt (1 / 239) (2 * N) := by
  unfold machinHi machinLo
  rw [greg_even_succ (1 / 5), greg_even_succ (1 / 239)]
  constructive_ring

/-- So the gap times 4N + 1 is at most 20. -/
theorem machin_gap_mul_le (N : Nat) : (machinHi N - machinLo N) * ((4 * N + 1 : Nat) : Rat) ≤ 20 := by
  rw [machin_gap]
  have hc : ((4 * N + 1 : Nat) : Rat) = ((2 * (2 * N) + 1 : Nat) : Rat) := by congr 1; constructive_linarith
  have a := gt_mul_le_one (x := 1 / 5) (by decide +kernel) (by decide +kernel) (2 * N)
  have b := gt_mul_le_one (x := 1 / 239) (by decide +kernel) (by decide +kernel) (2 * N)
  rw [hc]
  constructive_linarith

end PiNumber

open PiNumber in
/-- **π** as a number: Machin's brackets from the circle operation over the Gaussian numbers (page 0.3.2),
    16·(Gregory at 1/5) − 4·(Gregory at 1/239), even sums below and odd sums above. The gap after N rounds is
    at most 20/(4N + 1), so they close. -/
def pi : Bracket Rat where
  lo := machinLo
  hi := machinHi
  lo_le_hi := machin_lo_le_hi
  lo_up n := (machin_nested n).1
  hi_down n := (machin_nested n).2
  narrows ε hε := by
    let N := OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove (20 * ε⁻¹)
    have hN : 20 * ε⁻¹ ≤ (N : Rat) := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _
    have hεN : 20 ≤ ε * (N : Rat) := by
      have h : ε * (20 * ε⁻¹) ≤ ε * (N : Rat) :=
        yield_product_monotone_in_one_input .weak .second hN (yield_weak_bound_from_strict_bound hε)
      have hm : ε * ε⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hε)
      constructive_linarith
    refine ⟨N, ?_⟩
    have hg := machin_gap_mul_le N
    have hc : ((4 * N + 1 : Nat) : Rat) = 4 * (N : Rat) + 1 := by
      rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul, Lean.Grind.Semiring.natCast_one,
        ← Lean.Grind.Semiring.ofNat_eq_natCast 4]
    rw [hc] at hg
    have hn := OrderedFieldFacts.natCast_nonneg (α := Rat) (a := N)
    have hpos : (0 : Rat) < 4 * (N : Rat) + 1 := by constructive_linarith
    have h3 : 0 ≤ ε * (3 * (N : Rat) + 1) :=
      yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hε) (by constructive_linarith)
    have hfin : (machinHi N - machinLo N) * (4 * (N : Rat) + 1) ≤ ε * (4 * (N : Rat) + 1) := by
      constructive_linarith
    exact OrderedFieldFacts.le_of_mul_le_mul_right hfin hpos

/-- π to four places, 3.1415 ≤ π ≤ 3.1416, by yield floor and yield upper bound of limit by every lower bracket end. -/
theorem pi_four_places : ofRat (31415 / 10000 : Rat) ≤ pi ∧ pi ≤ ofRat (31416 / 10000 : Rat) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (31415 / 10000 : Rat) ≤ pi.lo 2 := by show (31415 / 10000 : Rat) ≤ machinLo 2; decide +kernel
    exact OrderedFieldFacts.le_trans hs (pi.lo_le_hi_any 2 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : pi.hi 2 ≤ (31416 / 10000 : Rat) := by show machinHi 2 ≤ (31416 / 10000 : Rat); decide +kernel
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 2) hu

/-- π to fifty places: the bracket of page 0.3.2 after 22 rounds, now places of the number itself. -/
theorem pi_fifty_places :
    ofRat (314159265358979323846264338327950288419716939937510 / 10 ^ 50 : Rat) ≤ pi ∧
    pi ≤ ofRat (314159265358979323846264338327950288419716939937511 / 10 ^ 50 : Rat) := by
  obtain ⟨hl, hh⟩ := machin_50_digits
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    exact OrderedFieldFacts.le_trans (yield_weak_bound_from_strict_bound hl) (pi.lo_le_hi_any 22 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 22) (yield_weak_bound_from_strict_bound hh)

/-- A check against cos at two fractions: cos is above 0 at 1.5707 and below 0 at 1.5708, and 2 · 1.5707 ≤ π ≤
    2 · 1.5708. So cos changes sign where π/2 sits, to four places. A check, not the identity cos (π/2) = 0. -/
theorem cos_changes_sign_beside_half_pi :
    ofRat (1 / 1000000 : Rat) ≤ cos (15707 / 10000 : Rat) ∧ cos (15708 / 10000 : Rat) ≤ ofRat (-1 / 1000000 : Rat) ∧
    ofRat (2 * (15707 / 10000)) ≤ pi ∧ pi ≤ ofRat (2 * (15708 / 10000)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (1 / 1000000 : Rat) ≤ altSum (cosTerm (15707 / 10000 : Rat)) (2 * cosStart (15707 / 10000 : Rat) + 2 * 5) := by
      decide +kernel
    have := (cos (15707 / 10000 : Rat)).lo_le_hi_any 5 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (15708 / 10000 : Rat)) (2 * cosStart (15708 / 10000 : Rat) + (2 * 5 + 1)) ≤ (-1 / 1000000 : Rat) := by
      decide +kernel
    have := (cos (15708 / 10000 : Rat)).lo_le_hi_any m 5
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (2 * (15707 / 10000) : Rat) ≤ pi.lo 2 := by show (2 * (15707 / 10000) : Rat) ≤ machinLo 2; decide +kernel
    exact OrderedFieldFacts.le_trans hs (pi.lo_le_hi_any 2 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : pi.hi 2 ≤ (2 * (15708 / 10000) : Rat) := by show machinHi 2 ≤ (2 * (15708 / 10000) : Rat); decide +kernel
    exact OrderedFieldFacts.le_trans (pi.lo_le_hi_any m 2) hu

end Moves.Limits
