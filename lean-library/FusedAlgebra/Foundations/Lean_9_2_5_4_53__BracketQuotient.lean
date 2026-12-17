/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketQuotient: equal brackets glued into one number (tree 9.2.5.4.53)

  Brennan, Dec 17, 2026, picking how numbers should carry complex numbers: glue equal brackets first,
  "the one that's better later".

  **The picture.** Two brackets that share a point at every step are two descriptions of one number
  (page 9.2.5.4.3). Here they are glued: a glued number is the whole class of brackets equal to one
  bracket. Sums, negatives and products of brackets respect equality, so they pass to the classes,
  and every identity of fractions that holds bracket by bracket becomes a plain equation `=` between
  glued numbers. With the ring laws in hand, glued numbers are a commutative ring in core Lean's own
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

namespace Moves.Limits.BracketQuotient

open Moves.Limits Moves.Limits.Bracket

/-- Equality of brackets as a setoid. Not an instance, so `≈` on brackets keeps its meaning. -/
def bracketSetoid : Setoid Bracket where
  r := fun x y => x ≈ y
  iseqv := ⟨equal_refl, equal_symm, equal_trans⟩

/-- **A glued number**: the class of all brackets equal to one bracket (the quotient of brackets
    by equality). -/
def GluedNumber : Type := Quotient bracketSetoid

namespace GluedNumber

/-- The glued number of a bracket. -/
def mk (x : Bracket) : GluedNumber := Quotient.mk bracketSetoid x

/-- Equal brackets give the same glued number. -/
theorem sound {x y : Bracket} (h : x ≈ y) : mk x = mk y := Quotient.sound h

/-- Brackets with the same glued number are equal. -/
theorem exact {x y : Bracket} (h : mk x = mk y) : x ≈ y := Quotient.exact h

/-- The same glued number exactly when the brackets are equal. -/
theorem mk_eq_mk_iff (x y : Bracket) : mk x = mk y ↔ x ≈ y := ⟨exact, sound⟩

/-- Every glued number comes from a bracket. -/
theorem ind {P : GluedNumber → Prop} (h : ∀ x, P (mk x)) (a : GluedNumber) : P a := Quotient.ind h a

/-- A fraction as a glued number. -/
def ofQ (q : Rat) : GluedNumber := mk (ofRat q)

/-- A bracket read as the number it describes, so `(x : GluedNumber)` is `mk x`: older pages state their
    identities of brackets as plain equations this way. -/
instance : Coe Bracket GluedNumber := ⟨mk⟩

instance : Add GluedNumber :=
  ⟨Quotient.lift₂ (fun x y => mk (add x y)) fun _ _ _ _ hx hy => sound (add_congr hx hy)⟩
instance : Neg GluedNumber :=
  ⟨Quotient.lift (fun x => mk (neg x)) fun _ _ hx => sound (neg_congr hx)⟩
instance : Mul GluedNumber :=
  ⟨Quotient.lift₂ (fun x y => mk (mul x y)) fun _ _ _ _ hx hy => sound (mul_congr hx hy)⟩
instance : Sub GluedNumber := ⟨fun a b => a + -b⟩
instance : NatCast GluedNumber := ⟨fun n => ofQ n⟩
instance : IntCast GluedNumber := ⟨fun i => ofQ i⟩
instance (n : Nat) : OfNat GluedNumber n := ⟨ofQ n⟩

/-- Whole powers by repeated products. -/
def pow (a : GluedNumber) : Nat → GluedNumber
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow GluedNumber Nat GluedNumber := ⟨pow⟩
instance : SMul Nat GluedNumber := ⟨fun n a => (n : GluedNumber) * a⟩
instance : SMul Int GluedNumber := ⟨fun i a => (i : GluedNumber) * a⟩

theorem mk_add (x y : Bracket) : mk x + mk y = mk (add x y) := rfl
theorem mk_neg (x : Bracket) : -mk x = mk (neg x) := rfl
theorem mk_mul (x y : Bracket) : mk x * mk y = mk (mul x y) := rfl
theorem mk_sub (x y : Bracket) : mk x - mk y = mk (sub x y) := rfl

/-- Glue both sides of an identity of brackets: reduce a glued-number equation to `≈` of brackets. -/
macro "glued_ring" : tactic => `(tactic| (apply sound; bracket_ring))

/-! ## The ring laws, each the bracket law of page 9.2.5.4.3 glued -/

theorem add_zero (a : GluedNumber) : a + 0 = a := by
  induction a using ind
  exact sound (Bracket.add_zero _)
theorem add_comm (a b : GluedNumber) : a + b = b + a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.add_comm _ _)
theorem add_assoc (a b c : GluedNumber) : a + b + c = a + (b + c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.add_assoc _ _ _)
theorem mul_assoc (a b c : GluedNumber) : a * b * c = a * (b * c) := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_assoc _ _ _)
theorem mul_one (a : GluedNumber) : a * 1 = a := by
  induction a using ind
  exact sound (Bracket.mul_one _)
theorem mul_comm (a b : GluedNumber) : a * b = b * a := by
  induction a using ind; induction b using ind
  exact sound (Bracket.mul_comm _ _)
theorem left_distrib (a b c : GluedNumber) : a * (b + c) = a * b + a * c := by
  induction a using ind; induction b using ind; induction c using ind
  exact sound (Bracket.mul_add _ _ _)
theorem zero_mul (a : GluedNumber) : 0 * a = 0 := by
  induction a using ind
  glued_ring
theorem neg_add_cancel (a : GluedNumber) : -a + a = 0 := by
  induction a using ind
  glued_ring

theorem ofNat_succ (n : Nat) : (OfNat.ofNat (n + 1) : GluedNumber) = OfNat.ofNat n + 1 := by
  show mk (ofRat ((n + 1 : Nat) : Rat)) = mk (add (ofRat (n : Rat)) (ofRat 1))
  apply sound; apply equal_of_points; intro k
  exact ⟨((n + 1 : Nat) : Rat), (n : Rat) + 1, ofRat_holds _ k, add_holds (ofRat_holds _ k) (ofRat_holds 1 k),
    by push_cast; rfl⟩

theorem intCast_neg (i : Int) : ((-i : Int) : GluedNumber) = -((i : Int) : GluedNumber) := by
  show mk (ofRat ((-i : Int) : Rat)) = mk (neg (ofRat (i : Rat)))
  apply sound; apply equal_of_points; intro k
  exact ⟨((-i : Int) : Rat), -(i : Rat), ofRat_holds _ k, neg_holds (ofRat_holds _ k), by push_cast; rfl⟩

theorem neg_zsmul (i : Int) (a : GluedNumber) : (-i : Int) • a = -(i • a) := by
  show ((-i : Int) : GluedNumber) * a = -((i : GluedNumber) * a)
  rw [intCast_neg]
  induction a using ind
  glued_ring

/-- **Glued numbers are a commutative ring** in core Lean's sense, so every generic ring structure
    (and `grind`'s ring reasoning) applies to them. -/
instance : Lean.Grind.CommRing GluedNumber where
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

end GluedNumber

/-! ## Complex numbers whose parts are numbers -/

open ComplexAnalysis

/-- **Complex numbers over glued numbers**: the shared complex record, parts glued numbers. -/
abbrev ComplexNumber : Type := Cx GluedNumber

/-- Usage: i² = −1 for complex numbers whose parts are numbers, as a setting of page 7.2.2's `I_mul_I`. -/
example : Cx.mul (Cx.I : ComplexNumber) Cx.I = Cx.wall := I_mul_I

end Moves.Limits.BracketQuotient
