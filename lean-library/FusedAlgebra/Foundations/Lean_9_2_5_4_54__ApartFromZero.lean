/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_54__ApartFromZero: when a product of constructive reals is 0 (tree 9.2.5.4.54)
  ====================================================================================================================

  Over the constructive reals a product can be 0 without telling which factor is. A factor that is apart from 0 can be divided out
  (`eq_zero_of_mul_eq_zero_of_apart`), so when z₁, z₂, … stand a known gap apart and (x − z₁)(x − z₂)⋯ = 0, x is one of them and
  the proof finds which (`mem_of_prodL_sub_eq_zero`). First used on page 7.2.12, to count the zeros of Chebyshev's polynomials.

  Known: constructive analysis (Bishop). Over any ordered field of fractions.
  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative

namespace Moves.Limits.ComplexFromConstructiveReals

open CircleOp Lean.Grind Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- A number at least a fraction c > 0 is apart from 0. -/
theorem apart_of_nonneg_sub {y : BracketConstructiveReal α} {c : α} (positive : 0 < c)
    (above : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y - BracketConstructiveReal.ofQ c)) : Apart y := by
  induction y using BracketConstructiveReal.ind with
  | h Y =>
    have low : ofRat c ≤ Y := (NonnegPart.le_iff_nonneg _ _).2 above
    obtain ⟨n, hn⟩ := Y.narrows (c / 2) (by constructive_linarith)
    have : c ≤ Y.hi n := low n
    exact ⟨Y, n, rfl, .inl (by constructive_linarith)⟩

/-- A product of numbers that are all apart from 0 can be undone. -/
theorem exists_prodL_mul_eq_one : ∀ l : List (BracketConstructiveReal α), (∀ y ∈ l, Apart y) → ∃ w, prodL l * w = 1
  | [], _ => ⟨1, by show (1 : BracketConstructiveReal α) * 1 = 1; constructive_ring⟩
  | y :: l, h => by
    obtain ⟨v, hv⟩ := exists_mul_eq_one_of_apart (h y List.mem_cons_self)
    obtain ⟨w, hw⟩ := exists_prodL_mul_eq_one l fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨v * w, by
      calc y * prodL l * (v * w) = (y * v) * (prodL l * w) := by constructive_ring
        _ = 1 := by rw [hv, hw]; constructive_ring⟩

theorem eq_zero_of_mul_eq_zero_of_apart {y z : BracketConstructiveReal α} (apart : Apart y) (product : y * z = 0) : z = 0 := by
  obtain ⟨v, hv⟩ := exists_mul_eq_one_of_apart apart
  calc z = (y * v) * z := by rw [hv]; constructive_ring
    _ = (y * z) * v := by constructive_ring
    _ = 0 := by rw [product]; constructive_ring

/-- **When (x − z₁)(x − z₂)⋯ is 0 and the z's stand apart, x is one of them, and the proof says which.**
    Plain words: look at x closely enough and it can be near at most one of the z's; the other factors aren't 0, so that one is.
    Formal: for a list falling by at least a fraction δ > 0 between any two of its entries. Over the constructive reals a product
    can be 0 without telling which factor is, so the gap is needed. Standard terms: a product of factors, all but at most one of
    them apart from zero (Bishop). -/
theorem mem_of_prodL_sub_eq_zero {δ : α} (positive : 0 < δ) (x : BracketConstructiveReal α) : ∀ zeros : List (BracketConstructiveReal α),
    zeros.Pairwise (fun z w => (NonnegPart.ofConstructiveReals (α := α)).nonneg (z - w - BracketConstructiveReal.ofQ δ)) →
    prodL (zeros.map fun z => x - z) = 0 → x ∈ zeros
  | [], _, h => by
    have one_zero : ofRat (1 : α) ≈ ofRat 0 := BracketConstructiveReal.exact h
    have : (1 : α) ≤ 0 := one_zero.1 0
    exact absurd this (by constructive_linarith)
  | z :: zeros, falls, h => by
    obtain ⟨below, rest⟩ := List.pairwise_cons.mp falls
    have h : (x - z) * prodL (zeros.map fun w => x - w) = 0 := h
    have onwards : Apart (x - z) → x ∈ z :: zeros := fun apart =>
      List.mem_cons_of_mem _ (mem_of_prodL_sub_eq_zero positive x zeros rest (eq_zero_of_mul_eq_zero_of_apart apart h))
    obtain ⟨W, hW⟩ : ∃ W, BracketConstructiveReal.mk W = x - z := by
      generalize x - z = y; induction y using BracketConstructiveReal.ind with | h Y => exact ⟨Y, rfl⟩
    obtain ⟨n, hn⟩ := W.narrows (δ / 2) (by constructive_linarith)
    letI := OrderedFieldFacts.decLtOfDecLE (α := α)
    by_cases left : W.hi n < 0
    · exact onwards ⟨W, n, hW, .inr left⟩
    -- x is at most δ/2 below z, so it is at least δ/2 above every later zero, and those factors divide out
    have near : (NonnegPart.ofConstructiveReals (α := α)).nonneg (x - z - BracketConstructiveReal.ofQ (-(δ / 2))) := by
      rw [← hW]
      refine (NonnegPart.le_iff_nonneg (ofRat (-(δ / 2))) W).1 (yield_lower_bound_of_limit_by_every_upper_bracket_end _ _ fun m => ?_)
      have := W.lo_le_hi_any n m
      have := OrderedFieldFacts.not_lt.mp left
      constructive_linarith
    have others : ∀ y ∈ zeros.map (fun w => x - w), Apart y := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      refine apart_of_nonneg_sub (c := δ / 2) (by constructive_linarith) ?_
      have sum := (NonnegPart.ofConstructiveReals (α := α)).add near (below w hw)
      have halves : BracketConstructiveReal.ofQ (δ / 2) = BracketConstructiveReal.ofQ (-(δ / 2)) + BracketConstructiveReal.ofQ δ := by
        rw [← BracketConstructiveReal.ofQ_add]; exact congrArg _ (by constructive_field)
      rw [halves]
      rwa [show x - w - (BracketConstructiveReal.ofQ (-(δ / 2)) + BracketConstructiveReal.ofQ δ) =
        x - z - BracketConstructiveReal.ofQ (-(δ / 2)) + (z - w - BracketConstructiveReal.ofQ δ) by constructive_ring]
    obtain ⟨v, hv⟩ := exists_prodL_mul_eq_one _ others
    have : x = z := by
      calc x = (x - z) * (prodL (zeros.map fun w => x - w) * v) + z := by rw [hv]; constructive_ring
        _ = ((x - z) * prodL (zeros.map fun w => x - w)) * v + z := by constructive_ring
        _ = z := by rw [h]; constructive_ring
    exact this ▸ List.mem_cons_self

end Moves.Limits.ComplexFromConstructiveReals
