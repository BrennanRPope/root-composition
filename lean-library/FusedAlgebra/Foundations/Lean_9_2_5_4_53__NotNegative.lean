/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative: one notion of "not negative" (tree 9.2.5.4.53)
  =====================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  Many proofs end the same way: a sum of squares equals zero, so each square is zero. That step needs very little about
  numbers, and in particular it never needs to decide whether a given number is negative, which nobody can always do for
  a constructive real. `NonnegPart` lists exactly what the step needs, and both kinds of numbers in the library have it:
  every linearly ordered field (`NonnegPart.ofLinearOrder`) and the constructive reals (`NonnegPart.ofConstructiveReals`).

  Known: a positive cone, or ring preordering (real algebra). Core Lean only.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NonnegPart
import FusedAlgebra.Foundations.Lean_9_2_5_4_17__ToInfinity

namespace Moves.Limits

open Lean.Grind CircleOp

attribute [local instance] Semiring.natCast Ring.intCast

namespace NonnegPart
variable {R : Type} [CommRing R] (P : NonnegPart R)

/-- A sum of terms that are not negative is not negative: `NonnegPart.rsum_le` against the zero terms. -/
theorem rsum {f : Nat → R} (h : ∀ j, P.nonneg (f j)) (n : Nat) : P.nonneg (E.rsum f n) := by
  have b := P.rsum_le (fun _ => 0) f n (fun k _ => by rw [show f k - 0 = f k by constructive_ring]; exact h k)
  rwa [E.rsum_zero, show E.rsum f n - 0 = E.rsum f n by constructive_ring] at b

/-- Every positive number is two equal positive steps. -/
private theorem exists_half {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [OrderedRing α] [DecidableLE α] {x : α} (h : 0 < x) : ∃ e : α, 0 < e ∧ e + e = x := by
  have two : (0 : α) < 2 := by constructive_linarith
  refine ⟨x * (1 / 2), OrderedFieldFacts.mul_pos h (OrderedFieldFacts.one_div_pos two), ?_⟩
  calc x * (1 / 2) + x * (1 / 2) = x * (2 * (1 / 2)) := by constructive_ring
    _ = x := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt two)]; constructive_ring

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals in
/-- **The constructive reals**, with "no upper cut is below 0". Whether a given number is negative can't always be
    decided, and nothing here asks. -/
def ofConstructiveReals {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    [DecidableLE α] : NonnegPart (BracketConstructiveReal α) where
  nonneg a := ∃ x : Bracket α, BracketConstructiveReal.mk x = a ∧ ∀ n, 0 ≤ x.hi n
  add := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨Bracket.add x y, rfl, fun n => OrderedFieldFacts.add_nonneg (hx n) (hy n)⟩
  mul := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨Bracket.mul x y, rfl, fun n => ?_⟩
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg (hx n) (hy n))
      (mul_holds (x := x) (y := y) ⟨x.lo_le_hi n, OrderedFieldFacts.le_refl⟩ ⟨y.lo_le_hi n, OrderedFieldFacts.le_refl⟩).2
  mul_self a := by
    induction a using BracketConstructiveReal.ind with
    | h x => exact ⟨Bracket.mul x x, rfl, fun n => OrderedFieldFacts.le_trans (Moves.Missing.sq_nonneg (x.lo n))
        (mul_holds (holds_lo x n) (holds_lo x n)).2⟩
  eq_zero := by
    rintro _ ⟨x, rfl, hx⟩ ⟨y, hy, hy0⟩
    refine BracketConstructiveReal.sound ((equal_ofRat_iff x 0).2 fun n => ⟨?_, hx n⟩)
    have e : y ≈ Bracket.neg x := BracketConstructiveReal.exact hy
    refine if h : x.lo n ≤ 0 then h else ?_
    have h := OrderedFieldFacts.lt_of_not_le h
    obtain ⟨e', he, h6⟩ := exists_half h
    obtain ⟨m, hm⟩ := y.narrows e' he
    obtain ⟨p, hp, hq⟩ := shared_point_of_equal e (n + m)
    have h1 : y.lo m ≤ y.lo (n + m) := (holds_lo_later y (Nat.le_add_left m n)).1
    have h2 : x.lo n ≤ x.lo (n + m) := (holds_lo_later x (Nat.le_add_right n m)).1
    have h3 : p ≤ -x.lo (n + m) := hq.2
    have h4 := hy0 m
    have h5 := hp.1
    constructive_linarith
  eq_zero_of_mul_self := by
    intro a
    induction a using BracketConstructiveReal.ind with
    | h x =>
      intro h
      have hold := (equal_ofRat_iff (Bracket.mul x x) 0).1 (BracketConstructiveReal.exact h)
      -- a bracket that stays a distance l from 0 has squares that stay l² from 0, and the squares narrow onto 0
      have far : ∀ n (l : α), 0 < l * l → (∀ p, x.Holds n p → l * l ≤ p * p) → False := by
        intro n l hl hp
        obtain ⟨e, he, h5⟩ := exists_half hl
        obtain ⟨m, hm⟩ := (Bracket.mul x x).narrows e he
        have h1 := hp _ (holds_lo_later x (Nat.le_add_right n m))
        have h2 := mul_holds (holds_lo_later x (Nat.le_add_left m n)) (holds_lo_later x (Nat.le_add_left m n))
        have h3 := (hold m).1
        have h4 := h2.2
        constructive_linarith
      refine BracketConstructiveReal.sound ((equal_ofRat_iff x 0).2 fun n => ⟨?_, ?_⟩)
      · refine if h : x.lo n ≤ 0 then h else ?_
        have h := OrderedFieldFacts.lt_of_not_le h
        exact (far n (x.lo n) (OrderedFieldFacts.mul_pos h h) fun p hp => by
          have := OrderedFieldFacts.mul_nonneg (a := p - x.lo n) (b := p + x.lo n) (by have := hp.1; constructive_linarith)
            (by have := hp.1; constructive_linarith)
          rw [show (p - x.lo n) * (p + x.lo n) = p * p - x.lo n * x.lo n by constructive_ring] at this
          constructive_linarith).elim
      · refine if h : 0 ≤ x.hi n then h else ?_
        have h := OrderedFieldFacts.lt_of_not_le h
        have h' : 0 < -x.hi n := by constructive_linarith
        exact (far n (-x.hi n) (OrderedFieldFacts.mul_pos h' h') fun p hp => by
          have := OrderedFieldFacts.mul_nonneg (a := x.hi n - p) (b := -(p + x.hi n))
            (by have := hp.2; constructive_linarith) (by have := hp.2; constructive_linarith)
          rw [show (x.hi n - p) * -(p + x.hi n) = p * p - -x.hi n * -x.hi n by constructive_ring] at this
          constructive_linarith).elim

open Moves.Limits.BracketConstructiveReals in
/-- A sum of fractions, glued: Σ ofQ (g k) = ofQ (Σ g k). -/
theorem ofQ_rsum {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    [DecidableLE α] (g : Nat → α) : ∀ N, E.rsum (fun k => BracketConstructiveReal.ofQ (g k)) N = BracketConstructiveReal.ofQ (E.rsum g N)
  | 0 => rfl
  | N + 1 => by
    show E.rsum _ N + _ = BracketConstructiveReal.ofQ (E.rsum g N + g N)
    rw [ofQ_rsum g N, BracketConstructiveReal.ofQ_add]

open Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals in
/-- **A bracket inequality, read as not negative**: x ≤ y between bracket numbers says exactly that y − x is not
    negative among the constructive reals. Plain words: "x is at most y" and "y take away x is not below zero" are the
    same statement. Formal: x ≤ y ↔ (ofConstructiveReals).nonneg (mk y − mk x). Shape: every cut of x sits at or below
    the matching cut of y, so the bracket for y − x never has its top below 0. This lets a move stated over any notion
    of not negative work on bracket numbers. -/
theorem le_iff_nonneg {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    [DecidableLE α] (x y : Bracket α) :
    x ≤ y ↔ (ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.mk y - BracketConstructiveReal.mk x) := by
  constructor
  · intro h
    exact ⟨sub y x, (BracketConstructiveReal.mk_sub y x).symm, fun n => by
      have := h n; show 0 ≤ y.hi n + -x.lo n; constructive_linarith⟩
  · rintro ⟨z, hz, hz0⟩
    have e : z ≈ sub y x := BracketConstructiveReal.exact (hz.trans (BracketConstructiveReal.mk_sub y x))
    have h0 : ofRat (0 : α) ≤ z := fun n => hz0 n
    have t := le_trans h0 e.1
    intro n; have := t n; change (0 : α) ≤ y.hi n + -x.lo n at this; constructive_linarith

section BracketSizes
open Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- A half among the constructive reals: ofQ (1/2) + ofQ (1/2) = 1. -/
theorem half_add_half : BracketConstructiveReal.ofQ (1 / 2 : α) + BracketConstructiveReal.ofQ (1 / 2) = 1 := by
  rw [← BracketConstructiveReal.ofQ_add]
  have two : (0 : α) < 2 := by constructive_linarith
  have c := OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt two)
  rw [show (1 / 2 : α) + 1 / 2 = 2 * (1 / 2) by constructive_ring, c]; rfl

/-- Two bracket numbers within c of each other, read among the constructive reals: |X − Z| ≤ c. -/
theorem sizeAtMost_of_le_add {X Z : Bracket α} {c : α} (h1 : X ≤ Bracket.add Z (ofRat c)) (h2 : Z ≤ Bracket.add X (ofRat c)) :
    (ofConstructiveReals (α := α)).sizeAtMost (BracketConstructiveReal.mk X - BracketConstructiveReal.mk Z)
      (BracketConstructiveReal.ofQ c) := by
  have a := (le_iff_nonneg _ _).1 h1
  have b := (le_iff_nonneg _ _).1 h2
  rw [← BracketConstructiveReal.mk_add, show BracketConstructiveReal.mk (ofRat c) = BracketConstructiveReal.ofQ c from rfl] at a b
  exact ⟨(congrArg _ (by constructive_ring)).mp a, (congrArg _ (by constructive_ring)).mp b⟩

/-- Bracket numbers whose difference has size under every ε > 0 are equal. -/
theorem equal_of_sizeAtMost_small [OrderedFieldFacts.WholeNumbersUnbounded α] {X Z : Bracket α}
    (h : ∀ ε : α, 0 < ε → (ofConstructiveReals (α := α)).sizeAtMost
      (BracketConstructiveReal.mk X - BracketConstructiveReal.mk Z) (BracketConstructiveReal.ofQ ε)) : X ≈ Z := by
  constructor
  · refine ToInfinity.le_of_le_add_small fun ε hε => (le_iff_nonneg _ _).2 ?_
    rw [← BracketConstructiveReal.mk_add, show BracketConstructiveReal.mk (ofRat ε) = BracketConstructiveReal.ofQ ε from rfl]
    exact (congrArg _ (by constructive_ring)).mp (h ε hε).1
  · refine ToInfinity.le_of_le_add_small fun ε hε => (le_iff_nonneg _ _).2 ?_
    rw [← BracketConstructiveReal.mk_add, show BracketConstructiveReal.mk (ofRat ε) = BracketConstructiveReal.ofQ ε from rfl]
    exact (congrArg _ (by constructive_ring)).mp (h ε hε).2

end BracketSizes

end NonnegPart

end Moves.Limits
