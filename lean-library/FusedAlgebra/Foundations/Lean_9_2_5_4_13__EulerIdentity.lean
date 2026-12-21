/-
# Euler's identity at the number π (9.2.5.4.13)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_13__euler-identity/

  Brennan (Dec 13, 2026): "Build it" (Euler's identity next, after cos (π/2) = 0). His words on the call: Euler's
  identity is "the most beautiful thing in math", and "a major milestone ... that it's all derivable from root
  composition language".

  The story in three steps:
  1. Page 9.2.5.4.8 split exp's series at i·t, term by term, into cos t's series plus i times sin t's
     (`expISum_parts`). Page 9.2.5.4.10 put cos's and sin's partial sums at any fraction inside a number's bracket
     inside the brackets of cos and sin of that number. Together: exp's series at i·s, for s inside X's step-n
     bracket and taken far enough, lands inside cos X + i sin X, step n (`exp_i_series_lands_in_cos_sin_of_number`).
  2. Page 9.2.5.4.12 showed cos π = −1 and sin π = 0 for π the number built from Gregory's sums.
  3. So **e^(iπ) + 1 = 0**: for any tolerance ε, there is a step n of π's bracket and a length N0 so that for every
     fraction s inside π's step-n bracket and every N past N0, the sum of the first N terms of exp's series at i·s
     is within ε of −1 in both parts (`exp_i_pi_add_one_equal_zero`). One argument, no case split.

  Known math: all of it (Euler 1748). Ours: the route, π and cos built from fractions in core Lean with no real
  numbers, i as the missing half of the operation's half turn (page 9.2.5.4.8), and the statement as a limit of
  brackets. Other versions in the repo: the compound-interest proof on 0.3.4 and the discrete version on 3.1.5.
  Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi

namespace Moves.Limits.EulerIdentity

open Moves.Limits Moves.Limits.Bracket Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.Trig Moves.Limits.QuarterTurn Moves.Limits.CosOfNumber Moves.Limits.CosHalfPi

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-- **e^(iX) lands in cos X + i sin X**: for a number X, at any fraction s inside X's step-n bracket, the sum of
    the first N terms of exp's series at i·s, N past n + start, has its first part inside cos X's step-n bracket
    and its second part inside sin X's. -/
theorem exp_i_series_lands_in_cos_sin_of_number (X : Bracket α) {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) :
    (cosOfNumber X).Holds n (expISum s N).re ∧ (sinOfNumber X).Holds n (expISum s N).im := by
  rw [expISum_parts]
  exact ⟨cosOfNumber_holds X hs hN, sinOfNumber_holds X hs hN⟩

end Generic

/-- **Euler's identity, e^(iπ) + 1 = 0**: for every tolerance ε > 0 there are a step n of π's bracket and a length
    N0 such that, for every fraction s inside π's step-n bracket and every N ≥ N0, the sum of the first N terms of
    exp's series at i·s is within ε of −1: its first part within ε of −1 and its second part within ε of 0. -/
theorem exp_i_pi_add_one_equal_zero (ε : Rat) (hε : 0 < ε) :
    ∃ n N0, ∀ s, (pi (α := Rat)).Holds n s → ∀ N, N0 ≤ N →
      (-ε ≤ (expISum s N).re + 1 ∧ (expISum s N).re + 1 ≤ ε) ∧
      (-ε ≤ (expISum s N).im ∧ (expISum s N).im ≤ ε) := by
  obtain ⟨hc, hs⟩ := cos_pi_equal_neg_one
  obtain ⟨n, hwc, hws⟩ := narrows_both (cosOfNumber (pi (α := Rat))) (sinOfNumber (pi (α := Rat))) ε hε
  refine ⟨n, n + expStart (cutBound (pi (α := Rat))), fun s hsn N hN => ?_⟩
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := exp_i_series_lands_in_cos_sin_of_number (pi (α := Rat)) hsn hN
  obtain ⟨c1, c2⟩ := (equal_ofRat_iff _ _).mp hc n
  obtain ⟨s1, s2⟩ := (equal_ofRat_iff _ _).mp hs n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_linarith

end Moves.Limits.EulerIdentity
