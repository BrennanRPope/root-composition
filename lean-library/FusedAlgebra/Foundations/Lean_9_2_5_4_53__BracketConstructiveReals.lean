/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals: constructive reals, equal brackets glued into one number (tree 9.2.5.4.53)

  The decision on how numbers carry complex numbers (Dec 17, 2026): glue equal brackets first, because it is the better
  choice in the long run.

  **The picture.** Two brackets that share a point at every step are two descriptions of one number
  (page 9.2.5.4.3). Here they are glued: a constructive real is the whole class of brackets equal to one
  bracket. Sums, negatives and products of brackets respect equality, so they pass to the classes,
  and every identity of fractions that holds bracket by bracket becomes a plain equation `=` between
  constructive reals. With the ring laws in hand, constructive reals are a commutative ring in core Lean's own
  sense (`Lean.Grind.CommRing`), so the shared complex record `ComplexNumber` (page 7.2.2) works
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
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace Moves.Limits.BracketConstructiveReals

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
/-- **A constructive real** (named so on Dec 18, 2026, once the page was free of choice; before that, a computable real).
    The Lean name carries `Bracket` so it never reads as Alex Meiburg's `ComputableReal` package. Constructive here
    means every definition and proof about these numbers is free of `Classical.choice`, and a check proves it on every
    build (docs/CHOICE-FREE.md).

    Plain words: a number given by fractions that close in on it from both sides, step by step. Two
    descriptions that never come apart (they share a point at every step) are the same number, so
    constructive reals add, negate and multiply like ordinary numbers, with plain `=`.

    Formal: the quotient of brackets (nested fraction intervals `[lo n, hi n]` that shrink to zero
    width, page 9.2.5.4.1) by the equivalence `≈` of page 9.2.5.4.3; with the sums, negatives and
    products of page 9.2.5.4.2 it is a `Lean.Grind.CommRing`.

    Standard terms: constructive reals and computable reals (a number with an algorithm for
    ever-closer fraction bounds); the reals as a quotient of Cauchy sequences or nested intervals
    (Cantor, Méray; Mathlib's `Real`); in Lean, Alex Meiburg's `Computableℝ` (ComputableReal
    package), the same quotient built on Mathlib's `ℝ`, so not used here; in Coq, CoRN's reals.
    Unlike those, no real-number type stands behind it: the fractions are the number.
    The fractions are any ordered field's, so nothing here reaches `Classical.choice`. The constructive reals
    proper are `BracketConstructiveReal Fraction`, on the fractions of page 9.2.5.7 (named `ConstructiveReal` on
    page 9.2.5.4.54), and are free of choice all the way down; `BracketConstructiveReal Rat`, on core Lean's
    fractions, reaches choice through core's lowest-terms lemmas.
    Was: computable real, `BracketComputableReal`, tactic `bracket_computable_real_ring` (Dec 17 to 18, 2026);
    composable real, glued number (both Dec 17, 2026). -/
def BracketConstructiveReal : Type := Quotient (bracketSetoid α)

namespace BracketConstructiveReal

/-- The constructive real of a bracket. -/
def mk (x : Bracket α) : BracketConstructiveReal α := Quotient.mk (bracketSetoid α) x

/-- Equal brackets give the same constructive real. -/
theorem sound {x y : Bracket α} (h : x ≈ y) : mk x = mk y := Quotient.sound h

/-- Brackets with the same constructive real are equal. -/
theorem exact {x y : Bracket α} (h : mk x = mk y) : x ≈ y := Quotient.exact h

/-- The same constructive real exactly when the brackets are equal. -/
theorem mk_eq_mk_iff (x y : Bracket α) : mk x = mk y ↔ x ≈ y := ⟨exact, sound⟩

/-- Every constructive real comes from a bracket. -/
theorem ind {P : BracketConstructiveReal α → Prop} (h : ∀ x, P (mk x)) (a : BracketConstructiveReal α) : P a := Quotient.ind h a

/-- A fraction as a constructive real. -/
def ofQ (q : α) : BracketConstructiveReal α := mk (ofRat q)

/-- A bracket read as the number it describes, so `(x : BracketConstructiveReal α)` is `mk x`: older pages state their
    identities of brackets as plain equations this way. -/
instance : Coe (Bracket α) (BracketConstructiveReal α) := ⟨mk⟩

instance : Add (BracketConstructiveReal α) :=
  ⟨Quotient.lift₂ (fun x y => mk (add x y)) fun _ _ _ _ hx hy => sound (add_congr hx hy)⟩
instance : Neg (BracketConstructiveReal α) :=
  ⟨Quotient.lift (fun x => mk (neg x)) fun _ _ hx => sound (neg_congr hx)⟩
instance : Mul (BracketConstructiveReal α) :=
  ⟨Quotient.lift₂ (fun x y => mk (mul x y)) fun _ _ _ _ hx hy => sound (mul_congr hx hy)⟩
instance : Sub (BracketConstructiveReal α) := ⟨fun a b => a + -b⟩
instance : NatCast (BracketConstructiveReal α) := ⟨fun n => ofQ (n : α)⟩
instance : IntCast (BracketConstructiveReal α) := ⟨fun i => ofQ (i : α)⟩
instance (n : Nat) : OfNat (BracketConstructiveReal α) n := ⟨ofQ (OfNat.ofNat n : α)⟩

/-- Whole powers by repeated products. -/
def pow (a : BracketConstructiveReal α) : Nat → BracketConstructiveReal α
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow (BracketConstructiveReal α) Nat (BracketConstructiveReal α) := ⟨pow⟩
instance : SMul Nat (BracketConstructiveReal α) := ⟨fun n a => (n : BracketConstructiveReal α) * a⟩
instance : SMul Int (BracketConstructiveReal α) := ⟨fun i a => (i : BracketConstructiveReal α) * a⟩

theorem mk_add (x y : Bracket α) : mk x + mk y = mk (add x y) := rfl
theorem mk_neg (x : Bracket α) : -mk x = mk (neg x) := rfl
theorem mk_mul (x y : Bracket α) : mk x * mk y = mk (mul x y) := rfl
theorem mk_sub (x y : Bracket α) : mk x - mk y = mk (sub x y) := rfl

/-- A bracket stretched by a fraction c, as a number: c·x. -/
theorem mk_scale (c : α) (x : Bracket α) : mk (scale c x) = ofQ c * mk x := sound (equal_symm (mul_ofRat_eq_scale c x))

/-- A fraction's sum, glued: ofQ (a + b) = ofQ a + ofQ b. -/
theorem ofQ_add (a b : α) : ofQ (a + b) = ofQ a + ofQ b :=
  sound ⟨fun n => by show a + b ≤ a + b; constructive_linarith, fun n => by show a + b ≤ a + b; constructive_linarith⟩

/-- A fraction's product, glued: ofQ (a·b) = ofQ a · ofQ b. -/
theorem ofQ_mul (a b : α) : ofQ (a * b) = ofQ a * ofQ b := sound (equal_symm (mul_ofRat_equal a b))

/-- A fraction's difference, glued: ofQ (a − b) = ofQ a − ofQ b. -/
theorem ofQ_sub (a b : α) : ofQ (a - b) = ofQ a - ofQ b :=
  sound ⟨fun n => by show a - b ≤ a + -b; constructive_linarith, fun n => by show a + -b ≤ a - b; constructive_linarith⟩

/-- Glue both sides of an identity of brackets: reduce a constructive-real equation to `≈` of brackets. -/
macro "bracket_constructive_real_ring" : tactic => `(tactic| (apply sound; bracket_ring))

/-! ## The ring laws, each the bracket law of page 9.2.5.4.3 glued -/

theorem add_zero (a : BracketConstructiveReal α) : a + 0 = a := by
  induction a using ind
  exact sound (Bracket.add_zero _)
theorem add_comm (a b : BracketConstructiveReal α) : a + b = b + a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.add_comm _ _)
theorem add_assoc (a b c : BracketConstructiveReal α) : a + b + c = a + (b + c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.add_assoc _ _ _)
theorem mul_assoc (a b c : BracketConstructiveReal α) : a * b * c = a * (b * c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_assoc _ _ _)
theorem mul_one (a : BracketConstructiveReal α) : a * 1 = a := by
  induction a using ind
  exact sound (Bracket.mul_one _)
theorem mul_comm (a b : BracketConstructiveReal α) : a * b = b * a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.mul_comm _ _)
theorem left_distrib (a b c : BracketConstructiveReal α) : a * (b + c) = a * b + a * c := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_add _ _ _)
theorem zero_mul (a : BracketConstructiveReal α) : 0 * a = 0 := by
  induction a using ind
  bracket_constructive_real_ring
theorem neg_add_cancel (a : BracketConstructiveReal α) : -a + a = 0 := by
  induction a using ind
  bracket_constructive_real_ring

theorem ofNat_succ (n : Nat) : (OfNat.ofNat (n + 1) : BracketConstructiveReal α) = OfNat.ofNat n + 1 := by
  show mk (ofRat (OfNat.ofNat (n + 1) : α)) = mk (add (ofRat (OfNat.ofNat n : α)) (ofRat (1 : α)))
  apply sound; apply equal_of_points; intro k
  exact ⟨(OfNat.ofNat (n + 1) : α), (OfNat.ofNat n : α) + 1, ofRat_holds _ k, add_holds (ofRat_holds _ k) (ofRat_holds _ k),
    Semiring.ofNat_succ n⟩

theorem intCast_neg (i : Int) : ((-i : Int) : BracketConstructiveReal α) = -((i : Int) : BracketConstructiveReal α) := by
  show mk (ofRat ((-i : Int) : α)) = mk (neg (ofRat (i : α)))
  apply sound; apply equal_of_points; intro k
  exact ⟨((-i : Int) : α), -(i : α), ofRat_holds _ k, neg_holds (ofRat_holds _ k), Ring.intCast_neg i⟩

theorem neg_zsmul (i : Int) (a : BracketConstructiveReal α) : (-i : Int) • a = -(i • a) := by
  show ((-i : Int) : BracketConstructiveReal α) * a = -((i : BracketConstructiveReal α) * a)
  rw [intCast_neg]
  induction a using ind
  bracket_constructive_real_ring

/-- **Constructive reals are a commutative ring** in core Lean's sense, so every generic ring structure
    (and `grind`'s ring reasoning) applies to them. -/
instance : Lean.Grind.CommRing (BracketConstructiveReal α) where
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

/-- A fraction's power, glued: ofQ (aⁿ) = (ofQ a)ⁿ. -/
theorem ofQ_pow (a : α) (n : Nat) : ofQ (a ^ n) = ofQ a ^ n := Moves.map_pow ofQ rfl ofQ_mul a n

end BracketConstructiveReal

/-! ## Complex numbers whose parts are numbers -/

open CircleOp (ComplexNumber)

variable (α) in
/-- **Complex numbers over constructive reals**: the shared complex record, parts constructive reals. -/
abbrev BracketConstructiveComplex : Type := ComplexNumber (BracketConstructiveReal α)

end Generic

open CircleOp (ComplexNumber) in
/-- Usage: i² = −1 for complex numbers whose parts are numbers on our own fractions (page 9.2.5.7), as a setting of
    page 7.2.2's `ComplexNumber.mul_imaginaryUnit_imaginaryUnit_eq_wall`; page 9.2.5.4.54 builds on this. -/
example : ComplexNumber.mul (ComplexNumber.imaginaryUnit : BracketConstructiveComplex Fraction) ComplexNumber.imaginaryUnit = ComplexNumber.wall := ComplexNumber.mul_imaginaryUnit_imaginaryUnit_eq_wall

end Moves.Limits.BracketConstructiveReals
