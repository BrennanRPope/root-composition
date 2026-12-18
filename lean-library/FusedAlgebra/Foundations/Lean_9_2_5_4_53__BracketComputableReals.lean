/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketComputableReals: computable reals, equal brackets glued into one number (tree 9.2.5.4.53)

  Brennan, Dec 17, 2026, picking how numbers should carry complex numbers: glue equal brackets first,
  "the one that's better later".

  **The picture.** Two brackets that share a point at every step are two descriptions of one number
  (page 9.2.5.4.3). Here they are glued: a computable real is the whole class of brackets equal to one
  bracket. Sums, negatives and products of brackets respect equality, so they pass to the classes,
  and every identity of fractions that holds bracket by bracket becomes a plain equation `=` between
  computable reals. With the ring laws in hand, computable reals are a commutative ring in core Lean's own
  sense (`Lean.Grind.CommRing`), so the shared complex record `ComplexAnalysis.Cx` (page 7.2.2) works
  over them unchanged and `grind` reasons about them like any ring: complex numbers whose parts are
  numbers, with i² = −1.

  What this adds over brackets: `=` instead of `≈`, so rewriting, `grind` and every generic ring
  structure in the library apply without carrying equality proofs by hand.

  Known math: the reals as a quotient of Cauchy sequences or nested intervals (Cantor, Méray; Mathlib
  `Real` is a quotient of Cauchy sequences, `Real.instField`); the complex numbers as pairs of reals
  (Hamilton, 1837). Ours: the same quotient built on brackets of fractions in core Lean, with no
  Mathlib and no Lean `Real` (the real-free check runs on it). Reframing, not new math.
  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis

namespace Moves.Limits.BracketComputableReals

open Moves.Limits Moves.Limits.Bracket

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

variable (α) in
/-- Equality of brackets as a setoid. Not an instance, so `≈` on brackets keeps its meaning. -/
def bracketSetoid : Setoid (Bracket α) where
  r := fun x y => x ≈ y
  iseqv := ⟨equal_refl, equal_symm, equal_trans⟩

variable (α) in
/-- **A computable real** (name: Brennan, Dec 17, 2026: "maybe right now they're computable reals, but then our
    target, our goal is constructive reals"). The Lean name carries `Bracket` so it never reads as Alex Meiburg's
    `ComputableReal` package; the goal is constructive reals, reached once every definition and proof about these
    numbers is free of `Classical.choice` and a check proves it (docs/CHOICE-FREE.md).

    Plain words: a number given by fractions that close in on it from both sides, step by step. Two
    descriptions that never come apart (they share a point at every step) are the same number, so
    computable reals add, negate and multiply like ordinary numbers, with plain `=`.

    Formal: the quotient of brackets (nested fraction intervals `[lo n, hi n]` that shrink to zero
    width, page 9.2.5.4.1) by the equivalence `≈` of page 9.2.5.4.3; with the sums, negatives and
    products of page 9.2.5.4.2 it is a `Lean.Grind.CommRing`.

    Standard terms: constructive reals and computable reals (a number with an algorithm for
    ever-closer fraction bounds); the reals as a quotient of Cauchy sequences or nested intervals
    (Cantor, Méray; Mathlib's `Real`); in Lean, Alex Meiburg's `Computableℝ` (ComputableReal
    package), the same quotient built on Mathlib's `ℝ`, so not used here; in Coq, CoRN's reals.
    Unlike those, no real-number type stands behind it: the fractions are the number.
    The fractions are any ordered field's (`BracketComputableReal Rat` for the usual fractions), so
    nothing here reaches `Classical.choice`; only core's own fraction arithmetic does.
    Was: composable real, glued number (both Dec 17, 2026). -/
def BracketComputableReal : Type := Quotient (bracketSetoid α)

namespace BracketComputableReal

/-- The computable real of a bracket. -/
def mk (x : Bracket α) : BracketComputableReal α := Quotient.mk (bracketSetoid α) x

/-- Equal brackets give the same computable real. -/
theorem sound {x y : Bracket α} (h : x ≈ y) : mk x = mk y := Quotient.sound h

/-- Brackets with the same computable real are equal. -/
theorem exact {x y : Bracket α} (h : mk x = mk y) : x ≈ y := Quotient.exact h

/-- The same computable real exactly when the brackets are equal. -/
theorem mk_eq_mk_iff (x y : Bracket α) : mk x = mk y ↔ x ≈ y := ⟨exact, sound⟩

/-- Every computable real comes from a bracket. -/
theorem ind {P : BracketComputableReal α → Prop} (h : ∀ x, P (mk x)) (a : BracketComputableReal α) : P a := Quotient.ind h a

/-- A fraction as a computable real. -/
def ofQ (q : α) : BracketComputableReal α := mk (ofRat q)

/-- A bracket read as the number it describes, so `(x : BracketComputableReal α)` is `mk x`: older pages state their
    identities of brackets as plain equations this way. -/
instance : Coe (Bracket α) (BracketComputableReal α) := ⟨mk⟩

instance : Add (BracketComputableReal α) :=
  ⟨Quotient.lift₂ (fun x y => mk (add x y)) fun _ _ _ _ hx hy => sound (add_congr hx hy)⟩
instance : Neg (BracketComputableReal α) :=
  ⟨Quotient.lift (fun x => mk (neg x)) fun _ _ hx => sound (neg_congr hx)⟩
instance : Mul (BracketComputableReal α) :=
  ⟨Quotient.lift₂ (fun x y => mk (mul x y)) fun _ _ _ _ hx hy => sound (mul_congr hx hy)⟩
instance : Sub (BracketComputableReal α) := ⟨fun a b => a + -b⟩
instance : NatCast (BracketComputableReal α) := ⟨fun n => ofQ (n : α)⟩
instance : IntCast (BracketComputableReal α) := ⟨fun i => ofQ (i : α)⟩
instance (n : Nat) : OfNat (BracketComputableReal α) n := ⟨ofQ (OfNat.ofNat n : α)⟩

/-- Whole powers by repeated products. -/
def pow (a : BracketComputableReal α) : Nat → BracketComputableReal α
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow (BracketComputableReal α) Nat (BracketComputableReal α) := ⟨pow⟩
instance : SMul Nat (BracketComputableReal α) := ⟨fun n a => (n : BracketComputableReal α) * a⟩
instance : SMul Int (BracketComputableReal α) := ⟨fun i a => (i : BracketComputableReal α) * a⟩

theorem mk_add (x y : Bracket α) : mk x + mk y = mk (add x y) := rfl
theorem mk_neg (x : Bracket α) : -mk x = mk (neg x) := rfl
theorem mk_mul (x y : Bracket α) : mk x * mk y = mk (mul x y) := rfl
theorem mk_sub (x y : Bracket α) : mk x - mk y = mk (sub x y) := rfl

/-- Glue both sides of an identity of brackets: reduce a computable-real equation to `≈` of brackets. -/
macro "bracket_computable_real_ring" : tactic => `(tactic| (apply sound; bracket_ring))

/-! ## The ring laws, each the bracket law of page 9.2.5.4.3 glued -/

theorem add_zero (a : BracketComputableReal α) : a + 0 = a := by
  induction a using ind
  exact sound (Bracket.add_zero _)
theorem add_comm (a b : BracketComputableReal α) : a + b = b + a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.add_comm _ _)
theorem add_assoc (a b c : BracketComputableReal α) : a + b + c = a + (b + c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.add_assoc _ _ _)
theorem mul_assoc (a b c : BracketComputableReal α) : a * b * c = a * (b * c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_assoc _ _ _)
theorem mul_one (a : BracketComputableReal α) : a * 1 = a := by
  induction a using ind
  exact sound (Bracket.mul_one _)
theorem mul_comm (a b : BracketComputableReal α) : a * b = b * a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.mul_comm _ _)
theorem left_distrib (a b c : BracketComputableReal α) : a * (b + c) = a * b + a * c := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_add _ _ _)
theorem zero_mul (a : BracketComputableReal α) : 0 * a = 0 := by
  induction a using ind
  bracket_computable_real_ring
theorem neg_add_cancel (a : BracketComputableReal α) : -a + a = 0 := by
  induction a using ind
  bracket_computable_real_ring

theorem ofNat_succ (n : Nat) : (OfNat.ofNat (n + 1) : BracketComputableReal α) = OfNat.ofNat n + 1 := by
  show mk (ofRat (OfNat.ofNat (n + 1) : α)) = mk (add (ofRat (OfNat.ofNat n : α)) (ofRat (1 : α)))
  apply sound; apply equal_of_points; intro k
  exact ⟨(OfNat.ofNat (n + 1) : α), (OfNat.ofNat n : α) + 1, ofRat_holds _ k, add_holds (ofRat_holds _ k) (ofRat_holds _ k),
    Semiring.ofNat_succ n⟩

theorem intCast_neg (i : Int) : ((-i : Int) : BracketComputableReal α) = -((i : Int) : BracketComputableReal α) := by
  show mk (ofRat ((-i : Int) : α)) = mk (neg (ofRat (i : α)))
  apply sound; apply equal_of_points; intro k
  exact ⟨((-i : Int) : α), -(i : α), ofRat_holds _ k, neg_holds (ofRat_holds _ k), Ring.intCast_neg i⟩

theorem neg_zsmul (i : Int) (a : BracketComputableReal α) : (-i : Int) • a = -(i • a) := by
  show ((-i : Int) : BracketComputableReal α) * a = -((i : BracketComputableReal α) * a)
  rw [intCast_neg]
  induction a using ind
  bracket_computable_real_ring

/-- **Computable reals are a commutative ring** in core Lean's sense, so every generic ring structure
    (and `grind`'s ring reasoning) applies to them. -/
instance : Lean.Grind.CommRing (BracketComputableReal α) where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  left_distrib := left_distrib
  zero_mul := zero_mul
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := ofNat_succ
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg _ _ := rfl
  neg_zsmul := neg_zsmul
  mul_comm := mul_comm
  ofNat_eq_natCast n := by
    show ofQ (OfNat.ofNat n : α) = ofQ (n : α)
    rw [Semiring.ofNat_eq_natCast]
  zsmul_natCast_eq_nsmul n a := by
    show ofQ ((n : Int) : α) * a = ofQ (n : α) * a
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    show ofQ ((OfNat.ofNat n : Int) : α) = ofQ (OfNat.ofNat n : α)
    rw [Ring.intCast_ofNat]
  intCast_neg := intCast_neg

end BracketComputableReal

/-! ## Complex numbers whose parts are numbers -/

open ComplexAnalysis

variable (α) in
/-- **Complex numbers over computable reals**: the shared complex record, parts computable reals. -/
abbrev ComplexNumber : Type := Cx (BracketComputableReal α)

end Generic

open ComplexAnalysis in
/-- Usage: i² = −1 for complex numbers whose parts are numbers, as a setting of page 7.2.2's `I_mul_I`. -/
example : Cx.mul (Cx.I : ComplexNumber Rat) Cx.I = Cx.wall := I_mul_I

end Moves.Limits.BracketComputableReals
