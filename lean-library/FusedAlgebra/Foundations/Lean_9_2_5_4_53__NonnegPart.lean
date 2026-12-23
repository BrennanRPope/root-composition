/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__NonnegPart: the notion of not negative, before the constructive reals
  (tree 9.2.5.4.53)
  ===============================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  `NonnegPart` lists the little that order facts need from "not negative": sums, products and squares stay not
  negative, and a number not negative either way is zero. Every linearly ordered field has it
  (`NonnegPart.ofLinearOrder`, here); the constructive reals have it too (`NonnegPart.ofConstructiveReals`, page
  9.2.5.4.53's main file). It sits low in the library so that moves stated over it (yield composition monotone in
  both inputs, yield chain bound by stepwise bound) serve fractions and constructive reals with one proof.

  Known: a positive cone, or ring preordering (real algebra). Core Lean only.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing

namespace Moves.Limits

open Lean.Grind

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

end NonnegPart

end Moves.Limits
