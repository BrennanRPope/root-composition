/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__NonnegPart: the notion of not negative, before the constructive reals
  (tree 9.2.5.4.53)
  ===============================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  `NonnegPart` lists the little that order facts need from "not negative": sums, products and squares stay not
  negative, and a number not negative either way is zero. Every linearly ordered field has it
  (`NonnegPart.ofLinearOrder`, here); the constructive reals have it too (`NonnegPart.ofConstructiveReals`, page
  9.2.5.4.53's main file). It sits low in the library so that moves stated over it (yield composition monotone in
  both inputs, yield aggregate bound by stepwise bound) serve fractions and constructive reals with one proof.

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

/-! ### Sizes: two-sided bounds -/

/-- **x has size at most e**: −e ≤ x ≤ e, read as e − x and e + x both not negative.
    Plain words: x lies within e of zero, on either side.
    Formal: P.nonneg (e − x) ∧ P.nonneg (e + x). It never asks whether x itself is negative.
    Standard terms: |x| ≤ e (an absolute-value bound); a two-sided error bound (numerical analysis). -/
def sizeAtMost (x e : R) : Prop := P.nonneg (e - x) ∧ P.nonneg (e + x)

/-- With a half h (h + h = 1), twice a number not negative makes the number not negative: h itself is h² + h². -/
theorem nonneg_of_two {h : R} (hh : h + h = 1) {x : R} (hx : P.nonneg (x + x)) : P.nonneg x := by
  have hpos : P.nonneg h := by
    have := P.add (P.mul_self h) (P.mul_self h)
    rwa [show h * h + h * h = h * (h + h) by constructive_ring, hh, show h * 1 = h by constructive_ring] at this
  have := P.mul hpos hx
  rwa [show h * (x + x) = (h + h) * x by constructive_ring, hh, show (1 : R) * x = x by constructive_ring] at this

/-- A size bound read through equal numbers and equal bounds. -/
theorem sizeAtMost_congr {x x' e e' : R} (hx : x = x') (he : e = e') (h : P.sizeAtMost x e) : P.sizeAtMost x' e' :=
  hx ▸ he ▸ h

/-- Sizes add: |x + y| ≤ e + f. -/
theorem sizeAtMost_add {x y e f : R} (hx : P.sizeAtMost x e) (hy : P.sizeAtMost y f) : P.sizeAtMost (x + y) (e + f) :=
  ⟨by have := P.add hx.1 hy.1; rwa [show e - x + (f - y) = e + f - (x + y) by constructive_ring] at this,
   by have := P.add hx.2 hy.2; rwa [show e + x + (f + y) = e + f + (x + y) by constructive_ring] at this⟩

/-- A size bound holds for the opposite number too: |−x| ≤ e. -/
theorem sizeAtMost_neg {x e : R} (hx : P.sizeAtMost x e) : P.sizeAtMost (-x) e :=
  ⟨by rw [show e - -x = e + x by constructive_ring]; exact hx.2,
   by rw [show e + -x = e - x by constructive_ring]; exact hx.1⟩

/-- A size bound can be raised: |x| ≤ e and e ≤ f give |x| ≤ f. -/
theorem sizeAtMost_mono {x e f : R} (hx : P.sizeAtMost x e) (hf : P.nonneg (f - e)) : P.sizeAtMost x f :=
  ⟨by have := P.add hf hx.1; rwa [show f - e + (e - x) = f - x by constructive_ring] at this,
   by have := P.add hf hx.2; rwa [show f - e + (e + x) = f + x by constructive_ring] at this⟩

/-- **A product of two bounded numbers is bounded by the product of the bounds**, whatever their signs: |u| ≤ s and
    |v| ≤ t give |u·v| ≤ s·t. Plain words: a box with sides at most s and t has area at most s·t. Formal: from
    2(st − uv) = (s − u)(t + v) + (s + u)(t − v) and 2(st + uv) = (s + u)(t + v) + (s − u)(t − v), every factor not
    negative, so no case split on signs; a half h (h + h = 1) takes the 2 away. Shape: the s-by-t box around the
    corner (u, v), cut into four corner pieces. Standard terms: |uv| = |u|·|v| ≤ s·t (Mathlib `abs_mul`,
    `mul_le_mul`); interval multiplication (computer science). -/
theorem sizeAtMost_mul {h : R} (hh : h + h = 1) {u v s t : R} (hu : P.sizeAtMost u s) (hv : P.sizeAtMost v t) :
    P.sizeAtMost (u * v) (s * t) := by
  constructor
  · apply P.nonneg_of_two hh
    have := P.add (P.mul hu.1 hv.2) (P.mul hu.2 hv.1)
    rwa [show (s - u) * (t + v) + (s + u) * (t - v) = s * t - u * v + (s * t - u * v) by constructive_ring] at this
  · apply P.nonneg_of_two hh
    have := P.add (P.mul hu.2 hv.2) (P.mul hu.1 hv.1)
    rwa [show (s + u) * (t + v) + (s - u) * (t - v) = s * t + u * v + (s * t + u * v) by constructive_ring] at this

end NonnegPart

end Moves.Limits
