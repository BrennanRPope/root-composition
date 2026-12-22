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

namespace Moves.Limits

open Lean.Grind CircleOp

attribute [local instance] Semiring.natCast Ring.intCast

/-- **A notion of not negative on a commutative ring**: which numbers count as zero or more.
    Plain words: sums, products and squares are never negative, and a number that is not negative either way is zero.
    Formal: a cone P with P + P ⊆ P, P·P ⊆ P, all squares in P, P ∩ −P = {0}, on a ring where x² = 0 forces x = 0. It
    need not decide, for a given x, whether x or −x is in P, so it fits the constructive reals.
    Standard terms: a positive cone, a ring preordering (real algebra). -/
structure NonnegPart (R : Type) [CommRing R] where
  /-- **nonneg**: x counts as zero or more.
      Plain words: x is not below zero.
      Formal: membership in the cone P. -/
  nonneg : R → Prop
  add : ∀ {x y}, nonneg x → nonneg y → nonneg (x + y)
  mul : ∀ {x y}, nonneg x → nonneg y → nonneg (x * y)
  mul_self : ∀ x, nonneg (x * x)
  eq_zero : ∀ {x}, nonneg x → nonneg (-x) → x = 0
  eq_zero_of_mul_self : ∀ {x : R}, x * x = 0 → x = 0

namespace NonnegPart
variable {R : Type} [CommRing R] (P : NonnegPart R)

theorem one : P.nonneg 1 := by have := P.mul_self 1; rwa [show (1 : R) * 1 = 1 from Semiring.one_mul 1] at this
theorem zero : P.nonneg 0 := by have := P.mul_self 0; rwa [show (0 : R) * 0 = 0 from Semiring.zero_mul 0] at this
theorem two_mul {x : R} (h : P.nonneg x) : P.nonneg (2 * x) := by
  have := P.add h h; rwa [show x + x = 2 * x by constructive_ring] at this
theorem natCast : ∀ n : Nat, P.nonneg (n : R)
  | 0 => by rw [Semiring.natCast_zero]; exact P.zero
  | n + 1 => by rw [Semiring.natCast_succ]; exact P.add (natCast n) P.one
theorem rsum {f : Nat → R} (h : ∀ j, P.nonneg (f j)) : ∀ n, P.nonneg (E.rsum f n)
  | 0 => P.zero
  | n + 1 => P.add (rsum h n) (h n)

/-- If two numbers that are not negative add to zero, the first is zero. -/
theorem eq_zero_of_add {x y : R} (hx : P.nonneg x) (hy : P.nonneg y) (h : x + y = 0) : x = 0 :=
  P.eq_zero hx (by rwa [show -x = y by rw [show -x = y - (x + y) by constructive_ring, h]; constructive_ring])

/-- Any linearly ordered field, with its own 0 ≤ x. -/
def ofLinearOrder {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableEq K] [DecidableLE K] : NonnegPart K where
  nonneg x := 0 ≤ x
  add := OrderedFieldFacts.add_nonneg
  mul := OrderedFieldFacts.mul_nonneg
  mul_self := Moves.Missing.sq_nonneg
  eq_zero h1 h2 := Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) h1
  eq_zero_of_mul_self h := (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim (fun h => h) (fun h => h)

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

end NonnegPart

end Moves.Limits
