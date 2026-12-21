import FusedAlgebra.Foundations.Lean_9_2_5_4_17__ToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5_4_19__NumberCurveRules

/-!
# The far end's sum: ∫_X^∞ e^(−t) dt = e^(−X)

Page 9.2.5.4.52, the far ends' sums on rung 7 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md). Far out
along the Lee–Yang path each point adds at most e^(−x) (from log(1 + x) ≤ x); adding those points up is the area
under e^(−t) from the far end X out to infinity, and that area is e^(−X).

The proof is one global argument, no real numbers: the curve e^(−t) on [X, X + j] is the curve of page 9.2.5.4.16
restricted to that piece, its area is e^(−X) − e^(−(X + j)) by **yield area equal by antiderivative**, the leftover
e^(−(X + j)) is at most 2/(1 + j), and **yield area to infinity equal by shrinking bound** gives the whole tail.

Known math: the tail of the exponential integral. Settings of existing moves only.
-/

namespace Moves.Limits.ExpTail

open Moves.Limits Moves.Limits.Bracket Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.NumberCurveRules Moves.Limits.ToInfinity CircleOp.E Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

/-- **e^(−t) on a piece [A, B]** with 0 ≤ A ≤ B: the curve of page 9.2.5.4.16 on [0, B], restricted. -/
def expNegPiece (A B : α) (hA : 0 ≤ A) (hAB : A ≤ B) : NumberCurve A B :=
  (expNegCurve B (OrderedFieldFacts.le_trans hA hAB)).restrict A B hA OrderedFieldFacts.le_refl

/-- The two end values hold the antiderivative's rise: e^(−A) − e^(−B) holds −F(B) + F(A) far enough along. -/
theorem expNegAntiderivative_piece_ends_hold (A B : α) : ∀ n, ∃ N0, ∀ k, N0 ≤ k →
    (sub (exp (-A)) (exp (-B))).Holds n (expNegAntiderivative B k B - expNegAntiderivative B k A) := by
  intro n
  obtain ⟨NA, hNA⟩ := expSum_holds_in_exp (-A) n
  obtain ⟨NB, hNB⟩ := expSum_holds_in_exp (-B) n
  refine ⟨NA + NB, fun k hk => ?_⟩
  have h := sub_holds (hNA (expStart B + k + 1) (by constructive_linarith)) (hNB (expStart B + k + 1) (by constructive_linarith))
  have e : expNegAntiderivative B k B - expNegAntiderivative B k A =
      expSum (-A) (expStart B + k + 1) - expSum (-B) (expStart B + k + 1) := by
    unfold expNegAntiderivative; constructive_ring
  rw [e]; exact h

/-- **∫_A^B e^(−t) dt = e^(−A) − e^(−B)** for fractions 0 ≤ A ≤ B, a setting of **yield area equal by
    antiderivative**. -/
theorem area_under_exp_neg_on_piece (A B : α) (hA : 0 ≤ A) (hAB : A ≤ B) :
    (expNegPiece A B hA hAB).area hAB ≈ sub (exp (-A)) (exp (-B)) :=
  yield_area_equal_by_antiderivative (expNegPiece A B hA hAB) hAB (expNegAntiderivative B)
    (fun k => by
      obtain ⟨M, hM, h⟩ := expNegAntiderivative_close B (OrderedFieldFacts.le_trans hA hAB) k
      exact ⟨M, hM, fun x y hx hxy hy => h x y (OrderedFieldFacts.le_trans hA hx) hxy hy⟩)
    _ (expNegAntiderivative_piece_ends_hold A B)

section FarEnd

variable (X : α) (hX : 0 ≤ X)

theorem le_end (j : Nat) : X ≤ X + (j : α) := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith

/-- The area under e^(−t) from the far end X out to X + j. -/
def tailArea (j : Nat) : Bracket α := (expNegPiece X (X + (j : α)) hX (le_end X j)).area (le_end X j)

/-- Each area out to X + j is within 2/(1 + j) of e^(−X): the leftover e^(−(X + j)) is at least 0 and at most
    2/(1 + X + j) ≤ 2/(1 + j). -/
theorem tailArea_near (j : Nat) :
    tailArea X hX j ≤ add (exp (-X)) (ofRat (expNegTailBound j)) ∧
      exp (-X) ≤ add (tailArea X hX j) (ofRat (expNegTailBound j)) := by
  have hA := area_under_exp_neg_on_piece X (X + (j : α)) hX (le_end X j)
  have hjn := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hb := exp_neg_between_zero_and_two_over (X + (j : α)) (by constructive_linarith)
  have hi := OrderedFieldFacts.inv_le_inv_of_le (show (0 : α) < 1 + (j : α) by constructive_linarith)
    (show 1 + (j : α) ≤ 1 + (X + (j : α)) by constructive_linarith)
  constructor
  · refine le_trans hA.1 ?_
    intro n
    have h1 := hb.1 n
    have h2 := (exp (-X)).lo_le_hi n
    have h3 := expNegTailBound_nonneg (α := α) j
    simp only [sub, add, neg, ofRat] at h1 ⊢
    constructive_linarith
  · refine le_trans ?_ (add_le_add hA.2 (le_refl _))
    intro n
    have h1 := hb.2 n
    have h2 := (exp (-X)).lo_le_hi n
    simp only [sub, add, neg, ofRat, expNegTailBound] at h1 ⊢
    constructive_linarith

/-- The areas under e^(−t) from X out to X, X + 1, X + 2, …, settling within 4/(1 + j). -/
def tailOutward : OutwardAreas α where
  area := tailArea X hX
  tail j := 2 * expNegTailBound j
  tail_nonneg j := by have := expNegTailBound_nonneg (α := α) j; constructive_linarith
  tail_small := expNegTailBound_small
  settle := settle_of_shared_bound (tailArea X hX) (exp (-X)) expNegTailBound expNegTailBound_shrinks
    (tailArea_near X hX)

/-- **∫_X^∞ e^(−t) dt = e^(−X)** for every fraction X ≥ 0: the far end's sum, by **yield area to infinity equal by
    shrinking bound** (its tail-bound setting). -/
theorem area_under_exp_neg_from_point_to_infinity : (tailOutward X hX).toInfinity ≈ exp (-X) := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have h := tailArea_near X hX j
  have h0 := expNegTailBound_nonneg (α := α) j
  constructor
  · refine le_trans h.1 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; constructive_linarith
  · refine le_trans h.2 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; constructive_linarith

end FarEnd

end Generic

end Moves.Limits.ExpTail
