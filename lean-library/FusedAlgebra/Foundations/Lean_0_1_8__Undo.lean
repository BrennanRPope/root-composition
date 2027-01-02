/-
  FusedAlgebra.Foundations.Lean_0_1_8__Undo: the undo of the operation, carried as a field (tree 0.1.8)
  =====================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/0__trunk/0_1_8__undo/README.md.

  Why undo comes first (Dec 18, 2026): composing is deterministic, but taking a composed value apart seemed to need a
  choice among several ways to do it. Undo is built first for that reason.

  Picture: the element a on dial k is the line y = (1 + k·a)·x + a (page 0.7). Its undo is the same line mirrored
  across the diagonal y = x, the inverse function, and composing the two gives y = x, the element 0. A flat line
  (slope 1 + k·a = 0, the wall) has no mirror image that is a function, so the wall has no undo.

  The undo is a field that an element carries, not a new operation (the fields rule of Dec 13, 2026: before adding
  a move, check whether it could be a field). `InvertibleOnDial k a` is a with its undo attached as data, the way
  Mathlib's `Invertible` carries ⅟a and a graphics engine stores a transform together with its inverse. Because the
  undo is data, nothing has to be found or chosen: removing a known part is one composition.

  Since Jan 2, 2027 it is the setting, for numbers on dial k, of one undo for any operation with a start, `InvertibleUnder` in the base
  file (section 0b), which works from both sides and keeps order. Matrices, layer aggregates, straight maps and whole chains are others.

  1. **Removing a known part is deterministic, on every dial and every number system.** The undo is unique
     (`InvertibleOnDial.eq_inverse_of_comp_eq_zero`); composing with it cancels (`InvertibleOnDial.cancel_right`);
     the difference a ⊖ₖ b := a ∘ₖ (undo of b) gives a back (`comp_differenceOnDial`) and is the only value that
     does (`eq_differenceOnDial_of_comp_eq`). Undos compose (`InvertibleOnDial.comp`), and undoing the undo gives the
     element back (`InvertibleOnDial.symm`).
  2. **Where the undo exists.** On any ring it exists exactly when the slope 1 + k·a has a reciprocal: from the
     reciprocal c the undo is −a·c (`InvertibleOnDial.ofSlopeInverse`), with no division by k, and back again the
     slopes multiply to 1 (`slope_mul_slope_inverse`). At the wall there is none (`not_invertibleOnDial_at_wall`).
     Where every nonzero number has a reciprocal (fractions), every value off the wall has one, −a/(1 + k·a)
     (`InvertibleOnDial.ofSlopeNeZero`, `inverse_ofSlopeNeZero_eq_div`), and the difference is
     (a − b)/(1 + k·b) (`differenceOnDial_ofSlopeNeZero_eq_div`): the dial-1 circle inverse and circle subtraction of
     page 0.1 are its k = 1 case (`circInv_eq_inverse_on_dial_one`, `msub_eq_difference_on_dial_one`).
  3. **Whole numbers.** Only 0 has an undo (`eq_zero_of_invertibleOnDial_nat`), yet removing a known part stays
     deterministic: x ∘ₖ b = a has a whole-number answer exactly when b ≤ a and 1 + k·b divides a − b
     (`exists_comp_eq_iff_nat`), the answer is unique (`comp_right_cancel_nat`), and it is the same closed form
     (a − b)/(1 + k·b) (`eq_div_of_comp_eq_nat`). No fractions needed.

  Splitting a value into parts when no part is known is a different question, answered on page 7.4.5: on whole
  numbers the split into unsplittable parts is unique on dials 0, 1 and 2 and not from 3 up
  (`WholeNumberDial.every_irreducible_is_prime_on_dial_iff_le_two`); over fractions every value off the wall splits
  once for each choice of one part x, as x ∘ₖ (a ⊖ₖ x) (items 1 and 2). The page reads both.

  Moves used: `Moves.shrink_undo` (the undo's slope is the reciprocal; at the wall the slope is 0, so no reciprocal),
  the operation's own rules (grouping, either order, zero).
  Field: `InvertibleUnder.inverse`, read on a dial.

  Known mathematics throughout: the quasi-inverse of ring theory (Perlis 1942, Jacobson 1945; Mathlib
  `IsQuasiregular`), the inverse of an invertible affine map, relativistic velocity subtraction (dial −1/c²), the
  real interest rate (dial 1). New here is only the packaging: one undo for every dial and every number system,
  carried as a field, with the whole-number difference in the same closed form.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace CircleOp

open Lean.Grind

/-! ## 1. The undo as a field, on any commutative semiring -/

section Semiring
variable {R : Type} [CommSemiring R]

/-- **An element that can be undone on dial k, carried with its undo.**
    Plain words: a value together with the one value that cancels it: compose the two and you are back at 0, as if
    nothing happened. Its line, mirrored across y = x, is the undo's line.
    Formal: a ∘ₖ a⁻ = 0, with a⁻ (the field `inverse`) given as data, so nothing is chosen or searched for; the same
    shape as Mathlib's `Invertible a` (which carries ⅟a for multiplication), here for the operation on dial k. It is `InvertibleUnder` with
    the operation ∘ₖ and its identity 0. Order doesn't matter on a dial, so to build one the equation a ∘ₖ b = 0 is enough
    (`InvertibleUnder.ofUndoesBehind`).
    Standard terms: inverse in a group (algebra); quasi-inverse, quasi-regular element (ring theory, Perlis and
    Jacobson; Mathlib `IsQuasiregular`); inverse of an affine map (geometry); a transform stored with its inverse
    (graphics); a reversible step with its undo recorded (computer science); the opposite boost (physics, dial −1/c²);
    the deflator (finance, dial 1). -/
abbrev InvertibleOnDial (k a : R) := InvertibleUnder (circK k) 0 a

namespace InvertibleOnDial

variable {k a b c : R}

/-- Composing a with its undo gives 0. -/
theorem comp_inverse (h : InvertibleOnDial k a) : circK k a h.inverse = 0 := InvertibleUnder.comp_inverse h

/-- The undo cancels from either side: a⁻ ∘ₖ a = 0 (either order). -/
theorem inverse_comp (h : InvertibleOnDial k a) : circK k h.inverse a = 0 := InvertibleUnder.inverse_comp h

/-- **The undo is unique**: anything that cancels a is its undo. -/
theorem eq_inverse_of_comp_eq_zero (h : InvertibleOnDial k a) (hb : circK k a b = 0) : b = h.inverse :=
  h.eq_inverse_of_comp_right hb

/-- **Cancelling a part that carries its undo**: a ∘ₖ c = b ∘ₖ c gives a = b. -/
theorem cancel_right (hc : InvertibleOnDial k c) (h : circK k a c = circK k b c) : a = b := InvertibleUnder.cancel_right hc h

/-- **Undoing the undo gives the element back**: the undo carries a as its own undo. -/
def symm (h : InvertibleOnDial k a) : InvertibleOnDial k h.inverse := InvertibleUnder.symm h

/-- 0 is its own undo. -/
def zero (k : R) : InvertibleOnDial k (0 : R) := .ofUndoesBehind 0 (circK_zero k 0)

/-- **Undos compose**: the undo of a ∘ₖ b is a⁻ ∘ₖ b⁻. The undo of any composition runs backwards, b⁻ and then a⁻
    (`InvertibleUnder.comp`); on a dial the two orders are the same number. -/
def comp (ha : InvertibleOnDial k a) (hb : InvertibleOnDial k b) : InvertibleOnDial k (circK k a b) :=
  .ofUndoesBehind (circK k ha.inverse hb.inverse) (by rw [circK_comm k ha.inverse]; exact (InvertibleUnder.comp ha hb).comp_inverse)

/-- **The undo's slope is the reciprocal slope**: (1 + k·a)(1 + k·a⁻) = 1 (the move shrink, read on the field). -/
theorem slope_mul_slope_inverse (h : InvertibleOnDial k a) : (1 + k * a) * (1 + k * h.inverse) = 1 := by
  exact Moves.shrink_undo h.comp_inverse

end InvertibleOnDial

/-- **The difference on dial k**: a ⊖ₖ b := a ∘ₖ b⁻, removing the known part b from a.
    Plain words: what is left of a once the part b is taken out; put b back in and you have a again.
    Formal: composition with the carried undo of b. Settings: k = 0 is a − b; k = 1 on fractions is (a − b)/(1 + b);
    k = −1/c² on speeds is relativistic velocity subtraction.
    Standard terms: difference, right division (group theory); real rate from a nominal rate (finance, the Fisher
    equation); relative velocity (physics); relative transform A·B⁻¹ (graphics). -/
def differenceOnDial (k a : R) (hb : InvertibleOnDial k b) : R := circK k a hb.inverse

/-- **Putting the removed part back gives the whole**: (a ⊖ₖ b) ∘ₖ b = a. -/
theorem comp_differenceOnDial {k b : R} (a : R) (hb : InvertibleOnDial k b) :
    circK k (differenceOnDial k a hb) b = a :=
  hb.inverse_comp_cancel_right a

/-- **The difference is the only answer**: if x ∘ₖ b = a then x = a ⊖ₖ b. Removing a known part is deterministic. -/
theorem eq_differenceOnDial_of_comp_eq {k a b x : R} (hb : InvertibleOnDial k b) (hx : circK k x b = a) :
    x = differenceOnDial k a hb :=
  hb.cancel_right (by rw [hx, comp_differenceOnDial])

/-- **The wall has no undo**: if the slope 1 + k·a is 0, composing a with anything gives a, never 0 (unless 0 = 1). -/
theorem not_invertibleOnDial_at_wall {k a : R} (hw : 1 + k * a = 0) (h01 : (0 : R) ≠ 1)
    (h : InvertibleOnDial k a) : False := by
  have one := h.slope_mul_slope_inverse
  rw [hw, Semiring.zero_mul] at one
  exact h01 one

/-! ### Whole numbers: only 0 has an undo, but removing a known part stays deterministic -/

/-- On whole numbers only 0 has an undo (on every dial): a ∘ₖ b = 0 forces a = 0. -/
theorem eq_zero_of_invertibleOnDial_nat {k a : Nat} (h : InvertibleOnDial k a) : a = 0 := by
  have e := h.comp_inverse
  unfold circK at e
  exact (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp e).1).1

/-- The composite, read with b fixed: x ∘ₖ b = x·(1 + k·b) + b. -/
private theorem comp_eq_mul_slope_add (k x b : Nat) : circK k x b = x * (1 + k * b) + b := by
  unfold circK; constructive_ring

private theorem slope_pos_nat (k b : Nat) : 0 < 1 + k * b :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)

/-- **Removing a known part on whole numbers**: x ∘ₖ b = a has a whole-number answer exactly when b ≤ a and the slope
    1 + k·b divides a − b. -/
theorem exists_comp_eq_iff_nat (k b a : Nat) : (∃ x, circK k x b = a) ↔ b ≤ a ∧ (1 + k * b) ∣ (a - b) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [comp_eq_mul_slope_add] at hx
    refine ⟨hx ▸ Nat.le_add_left b _, x, ?_⟩
    rw [← hx, Nat.add_sub_cancel, Nat.mul_comm]
  · rintro ⟨hle, c, hc⟩
    refine ⟨c, ?_⟩
    rw [comp_eq_mul_slope_add, Nat.mul_comm, ← hc, Nat.sub_add_cancel hle]

/-- **The whole-number answer is unique**: x ∘ₖ b = y ∘ₖ b gives x = y, on every dial, with no undo needed. -/
theorem comp_right_cancel_nat {k b x y : Nat} (h : circK k x b = circK k y b) : x = y := by
  rw [comp_eq_mul_slope_add, comp_eq_mul_slope_add] at h
  exact Nat.eq_of_mul_eq_mul_right (slope_pos_nat k b) (Nat.add_right_cancel h)

/-- **Same closed form on whole numbers**: if x ∘ₖ b = a then x = (a − b)/(1 + k·b), exactly. -/
theorem eq_div_of_comp_eq_nat {k b a x : Nat} (hx : circK k x b = a) : x = (a - b) / (1 + k * b) := by
  rw [comp_eq_mul_slope_add] at hx
  rw [← hx, Nat.add_sub_cancel, Nat.mul_div_cancel x (slope_pos_nat k b)]

end Semiring

/-! ## 2. Rings: the undo exists exactly when the slope has a reciprocal -/

section OrderKept
variable {R : Type} [Ring R]

/-- **From a reciprocal slope to the undo, where order may matter**: when c turns the slope 1 + k·a over from both sides, −a·c undoes a, and
    nothing is divided.
    Plain words: what is taken off makes a corner with a, and the two together have to take off as much as a put on. The reciprocal slope says
    how much to take: a times it.
    Formal: in any ring, with the dial k between the elements (any element of the ring), (1 + k·a)·c = 1 and c·(1 + k·a) = 1 give
    a ∘ₖ (−a·c) = 0 = (−a·c) ∘ₖ a.
    Settings: numbers, where one of the two equations is enough (`InvertibleOnDial.ofSlopeInverse`); matrices (page 7.1.2). -/
def InvertibleUnder.ofSlopeInverse (k a c : R) (slope_turned_over : (1 + k * a) * c = 1) (turned_over_in_front : c * (1 + k * a) = 1) :
    InvertibleUnder (circK k) 0 a where
  inverse := -(a * c)
  comp_inverse := by
    have e : circK k a (-(a * c)) = a - a * ((1 + k * a) * c) := by unfold circK; constructive_noncomm_ring
    rw [e, slope_turned_over]; constructive_noncomm_ring
  inverse_comp := by
    have e : circK k (-(a * c)) a = a - a * (c * (1 + k * a)) := by unfold circK; constructive_noncomm_ring
    rw [e, turned_over_in_front]; constructive_noncomm_ring

end OrderKept

section Ring
variable {R : Type} [CommRing R]

/-- **From a reciprocal slope to the undo**: if (1 + k·a)·c = 1 then −a·c undoes a. No division by k.
    (Back again: `InvertibleOnDial.slope_mul_slope_inverse`.) -/
def InvertibleOnDial.ofSlopeInverse (k a c : R) (hc : (1 + k * a) * c = 1) : InvertibleOnDial k a :=
  InvertibleUnder.ofSlopeInverse k a c hc ((CommSemiring.mul_comm c _).trans hc)

/-- **An undo exists exactly when the slope has a reciprocal** (Mathlib map: `wayBack_iff_isUnit`).
    Plain words: you can get back from a on dial k exactly when its line isn't squashed flat.
    Formal: (∃ b, a ∘ₖ b = 0) ↔ 1 + k·a is a unit, in any commutative ring.
    Shape: a line has a mirror image across y = x that is a line of the same ring exactly when its slope can be
    turned upside down there. -/
theorem exists_undo_iff_slope_unit (k a : R) : (∃ b, circK k a b = 0) ↔ ∃ c, (1 + k * a) * c = 1 :=
  ⟨fun ⟨b, hb⟩ => ⟨1 + k * b, InvertibleOnDial.slope_mul_slope_inverse (.ofUndoesBehind b hb)⟩,
    fun ⟨c, hc⟩ => ⟨_, (InvertibleOnDial.ofSlopeInverse k a c hc).comp_inverse⟩⟩

/-- **An element with an undo on every dial**: one that never meets a wall.
    Plain words: whichever dial you turn to, there is a way back from it.
    Formal: ∀ k, ∃ b, a ∘ₖ b = 0, that is, 1 + k·a is a unit for every k (`exists_undo_iff_slope_unit`).
    Standard terms: an element of the Jacobson radical of a commutative ring (algebra); the match with Mathlib's own
    definition is `mem_jacobson_iff_wayBack` on page 9.1.4, outside the core library. -/
def UndoableOnEveryDial (a : R) : Prop := ∀ k, ∃ b, circK k a b = 0

end Ring

/-! ## 3. Fields: every value off the wall has its undo, −a/(1 + k·a) -/

section Field
variable {K : Type} [Field K]

/-- **The undo on dial k in closed form**, −a/(1 + k·a).
    Plain words: take a off and divide by the slope.
    Formal: off the wall it is the undo that a carries (`inverse_ofSlopeNeZero_eq_div`). At the wall the formula still gives a number, 0, since
    dividing by 0 gives 0 here, but there is no undo (`not_invertibleOnDial_at_wall`); so a proof carries the undo, and this is for
    working it out.
    Settings: −a on dial 0; −a/(1 + a) on dial 1 (`circInv`, page 0.1).
    Standard terms: the circle minus of time scales; the inverse of the multiplicative formal group. -/
def inverseOnDial (k a : K) : K := -a / (1 + k * a)

/-- **The undo off the wall**: where the slope 1 + k·a is not 0, a carries the undo −a/(1 + k·a). -/
def InvertibleOnDial.ofSlopeNeZero (k a : K) (h : 1 + k * a ≠ 0) : InvertibleOnDial k a :=
  InvertibleOnDial.ofSlopeInverse k a (1 + k * a)⁻¹ (Field.mul_inv_cancel h)

/-- The undo off the wall in closed form: −a/(1 + k·a). -/
theorem inverse_ofSlopeNeZero_eq_div (k a : K) (h : 1 + k * a ≠ 0) :
    (InvertibleOnDial.ofSlopeNeZero k a h).inverse = -a / (1 + k * a) := by
  show -(a * (1 + k * a)⁻¹) = -a / (1 + k * a)
  rw [Field.div_eq_mul_inv]; constructive_ring

/-- Off the wall, composing a with −a/(1 + k·a) gives 0. -/
theorem circK_inverseOnDial (k a : K) (slope_nonzero : 1 + k * a ≠ 0) : circK k a (inverseOnDial k a) = 0 := by
  rw [inverseOnDial, ← inverse_ofSlopeNeZero_eq_div k a slope_nonzero]; exact InvertibleOnDial.comp_inverse _

/-- **The difference off the wall in closed form**: a ⊖ₖ b = (a − b)/(1 + k·b). -/
theorem differenceOnDial_ofSlopeNeZero_eq_div (k a b : K) (h : 1 + k * b ≠ 0) :
    differenceOnDial k a (InvertibleOnDial.ofSlopeNeZero k b h) = (a - b) / (1 + k * b) := by
  refine (eq_differenceOnDial_of_comp_eq _ ?_).symm
  rw [circK_comm, show circK k b ((a - b) / (1 + k * b)) = (1 + k * b) * ((a - b) / (1 + k * b)) + b from
    Moves.compose_apply k b _, OrderedFieldFacts.mul_comm, OrderedFieldFacts.div_mul_cancel h]
  constructive_ring

/-- **Every nonzero number of a field meets a wall**: on the dial −1/a its line is flat and there is no way back. -/
theorem no_undo_on_own_wall {a : K} (ha : a ≠ 0) : ¬ ∃ b, circK (-a⁻¹) a b = 0 := fun ⟨b, hb⟩ =>
  not_invertibleOnDial_at_wall (by
    calc 1 + -a⁻¹ * a = 1 - a * a⁻¹ := by constructive_ring
      _ = 0 := by rw [Field.mul_inv_cancel ha]; constructive_ring) Field.zero_ne_one (.ofUndoesBehind b hb)

/-- **In a field only 0 has an undo on every dial** (Mathlib map: `wayBack_every_dial_field`).
    Plain words: every other number has one dial it can't come back from.
    Formal: the Jacobson radical of a field is zero. To stay constructive it asks that a number that can't be nonzero is
    0 (`stable`), which holds wherever equality can be decided, the fractions included.
    Shape: turn the dial from line to line; the line of a ≠ 0 lies flat at k = −1/a, the line of 0 is y = x on every dial. -/
theorem undoableOnEveryDial_iff_eq_zero (stable : ∀ a : K, ¬ a ≠ 0 → a = 0) (a : K) :
    UndoableOnEveryDial a ↔ a = 0 :=
  ⟨fun h => stable a fun ha => no_undo_on_own_wall ha (h _), fun h k => ⟨0, by rw [h, circK_zero]⟩⟩

/-- On the fractions, with nothing left to assume. -/
example (a : Moves.Fraction) : UndoableOnEveryDial a ↔ a = 0 :=
  undoableOnEveryDial_iff_eq_zero (fun _ => Decidable.of_not_not) a

/-- The dial-1 circle inverse of page 0.1 is the undo on dial 1. -/
theorem circInv_eq_inverse_on_dial_one (u : K) (h : 1 + 1 * u ≠ 0) :
    circInv u = (InvertibleOnDial.ofSlopeNeZero 1 u h).inverse := by
  rw [inverse_ofSlopeNeZero_eq_div]; unfold circInv
  rw [show (1 : K) * u = u from Semiring.one_mul u]

/-- The dial-1 circle subtraction of page 0.1 (the Fisher equation) is the difference on dial 1. -/
theorem msub_eq_difference_on_dial_one (a b : K) (h : 1 + 1 * b ≠ 0) :
    msub a b = differenceOnDial 1 a (InvertibleOnDial.ofSlopeNeZero 1 b h) := by
  rw [differenceOnDial_ofSlopeNeZero_eq_div]; unfold msub
  rw [show (1 : K) * b = b from Semiring.one_mul b]

end Field

end CircleOp
