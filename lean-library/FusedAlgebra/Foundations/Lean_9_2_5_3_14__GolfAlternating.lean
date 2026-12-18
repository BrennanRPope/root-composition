/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_14__GolfAlternating: proof golf, the alternating-sum bracket in moves
  (tree 9.2.5.3.14)

  Brennan, Dec 11, 2026 (call, relayed): "I think we're gonna have to build it up from proving different things, the
  pieces, from other proofs." This is the second bound of that round, picked because the Lee–Yang hand proof below
  p = 4 leans on it: there the cosine's Taylor series is cut after a plus term to bound from above and after a minus
  term to bound from below (page 2.2.5, "The middle of the axis closes").

  **The bracket** (Leibniz's estimate for alternating series, finite form): if the sizes a 0 ≥ a 1 ≥ … are not
  negative, the alternating sum a 0 − a 1 + a 2 − … of any length lies between 0 and its first term a 0. Cutting
  a longer sum after k terms therefore misses by at most the first term dropped, a k, and the sign of the miss is
  the sign of that term: cut after a plus term and the cut sum is too big, after a minus term and it is too small.

  **The proof in moves, global (no cases).** One induction: the sum of length n + 1 is a 0 minus the sum of the
  shifted sizes, which by the same fact lies between 0 and a 1 ≤ a 0. The new candidate is
  **yield alternating sum between zero and first term**.

  Known math: Leibniz's alternating series estimate (1682–1705 letters; any analysis text). Ours: the move and its
  use as the shared step of the Lee–Yang near bound. Over the fractions this covers finite sums; the cosine and
  exponential series themselves are not in core Lean (no real numbers), a gap noted on docs/LEE-YANG-BOUNDS.md.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.ProofGolf.Alternating

open Lean.Grind

/-- The alternating sum a 0 − a 1 + a 2 − … of the first n sizes (in any commutative ring). -/
def altSum {α : Type _} [CommRing α] (a : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => a 0 - altSum (fun i => a (i + 1)) n

section OrderedField
variable {α : Type _} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- **yield alternating sum between zero and first term** (candidate): for sizes that are not negative and never
    grow, every alternating sum a 0 − a 1 + a 2 − … lies between 0 and a 0. Interface: takes a : Nat → α (any
    ordered field, fractions included) with 0 ≤ a i and a (i + 1) ≤ a i for all i, and a length n; returns
    0 ≤ altSum a n ≤ a 0. Familiar name: Leibniz's alternating series estimate.
    Plain words: Adding and taking away shrinking amounts in turn always leaves you between zero and the first amount.
    Formal: for a : Nat → α with 0 ≤ a i and a (i+1) ≤ a i: 0 ≤ a 0 − a 1 + a 2 − … (n terms) ≤ a 0.
Mathlib: `Antitone.alternating_series_le_tendsto` (infinite form only). -/
theorem yield_alternating_sum_between_zero_and_first_term :
    ∀ (n : Nat) (a : Nat → α), (∀ i, 0 ≤ a i) → (∀ i, a (i + 1) ≤ a i) →
      0 ≤ altSum a n ∧ altSum a n ≤ a 0
  | 0, a, hpos, _ => ⟨OrderedFieldFacts.le_refl, hpos 0⟩
  | n + 1, a, hpos, hdec => by
    have ih := yield_alternating_sum_between_zero_and_first_term n (fun i => a (i + 1))
      (fun i => hpos (i + 1)) (fun i => hdec (i + 1))
    have h01 := hdec 0
    show 0 ≤ a 0 - altSum (fun i => a (i + 1)) n ∧ a 0 - altSum (fun i => a (i + 1)) n ≤ a 0
    obtain ⟨i1, i2⟩ := ih
    exact ⟨by constructive_linarith, by constructive_linarith⟩

end OrderedField

section Ring
variable {α : Type _} [CommRing α]

/-- Cutting after k terms: the long sum is the cut sum plus ± the alternating sum of what was dropped. -/
theorem altSum_cut : ∀ (k n : Nat) (a : Nat → α),
    altSum a (k + n) = altSum a k + (-1) ^ k * altSum (fun i => a (k + i)) n
  | 0, n, a => by
    rw [Nat.zero_add, OrderedFieldFacts.pow_zero]
    show altSum a n = 0 + 1 * altSum (fun i => a (0 + i)) n
    simp only [Nat.zero_add]; constructive_ring
  | k + 1, n, a => by
    rw [Nat.add_right_comm, altSum, altSum_cut k n (fun i => a (i + 1)), altSum, view_as_power_with_one_factor_split_off]
    have : (fun i => a (k + i + 1)) = fun i => a (k + 1 + i) := by
      funext i; rw [Nat.add_right_comm]
    rw [this]; constructive_ring

theorem neg_one_pow_mul_self : ∀ k : Nat, ((-1 : α) ^ k) * (-1) ^ k = 1
  | 0 => by rw [OrderedFieldFacts.pow_zero]; constructive_ring
  | k + 1 => by
    rw [view_as_power_with_one_factor_split_off]
    have : ((-1 : α) ^ k) * (-1) ^ k = 1 := neg_one_pow_mul_self k
    rw [show (-1 : α) ^ k * -1 * ((-1) ^ k * -1) = (-1) ^ k * (-1) ^ k by constructive_ring, this]

end Ring

/-- The bracket: cut after k terms, and the miss lies between 0 and the first dropped size a k, with the sign of
    that term ((−1)^k). -/
theorem altSum_bracket {α : Type _} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [OrderedRing α] [DecidableLE α] (k n : Nat) (a : Nat → α) (hpos : ∀ i, 0 ≤ a i) (hdec : ∀ i, a (i + 1) ≤ a i) :
    0 ≤ (-1) ^ k * (altSum a (k + n) - altSum a k) ∧ (-1) ^ k * (altSum a (k + n) - altSum a k) ≤ a k := by
  have h := yield_alternating_sum_between_zero_and_first_term n (fun i => a (k + i))
    (fun i => hpos (k + i)) (fun i => by rw [← Nat.add_assoc]; exact hdec (k + i))
  have hsq := neg_one_pow_mul_self (α := α) k
  have e : (-1) ^ k * (altSum a (k + n) - altSum a k) = altSum (fun i => a (k + i)) n := by
    rw [altSum_cut]
    generalize ((-1 : α) ^ k) = c at hsq ⊢
    generalize altSum (fun i => a (k + i)) n = T
    rw [show c * (altSum a k + c * T - altSum a k) = (c * c) * T by constructive_ring, hsq]; constructive_ring
  rw [e]
  simp only [Nat.add_zero] at h
  exact h

end Moves.ProofGolf.Alternating
