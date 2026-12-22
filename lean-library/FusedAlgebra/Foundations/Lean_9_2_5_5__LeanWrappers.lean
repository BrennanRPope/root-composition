/-
  FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers: Lean's most-called facts, in Root Composition Language's
  words (tree 9.2.5.5)
  ===========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_5__lean-wrappers/README.md. Core Lean 4 only (no mathlib,
  no `sorry`).

  Brennan, Dec 13, 2026, 12:17 AM CT: "we got rid of a lot of the functions that were thin veneers, but I think we
  should consider wrapping some of the lean functions so our language is consistent". The names were chosen by use:
  a count of the Lean names that Root Composition Language's files call (Dec 13, 2026), then reviewed one at a time with
  him, 12:21 to 12:29 AM CT. The six moves here cover the most-called Lean facts that a mathematician also names:

    yield product keeps sign above zero        Rat.mul_nonneg, Rat.mul_pos, Rat.pow_nonneg, Rat.pow_pos
    yield product monotone in one input        Rat.mul_le_mul_of_nonneg_left/right, Rat.mul_lt_mul_of_pos_left/right
    yield weak bound from strict bound         Rat.le_of_lt, Int.le_of_lt
    view as power with one factor split off    Rat.pow_succ, Nat.pow_succ, Lean.Grind.Semiring.pow_succ
    yield equal one from product with inverse  Rat.mul_inv_cancel, Rat.inv_mul_cancel, Lean.Grind.Field's two
    yield inverse keeps sign above zero        Rat.inv_pos (one way), Lean.Grind.Field.IsOrdered.inv_nonneg_iff

  His words on the merges: the two sign facts "seem like a very similar job", "Maybe one function for both?" So each
  move is one function with its settings as parameters, the same action on different objects (Dec 11: "if it's the
  same action just with a different object, that's okay. That's actually probably preferred"). A power is a
  repeated product, so it is the product move's second form; a sum keeps its sign too, but adding is a different
  action, so it is not here. Names only Lean uses (list and pair bookkeeping, proof by contradiction, the tactics)
  stay Lean's.

  Each move is a thin veneer, and says so: its doc comment names the Lean lemmas it covers, with the setting for
  each, and the Mathlib name. Known math throughout; nothing here is new.

  Dec 18, 2026: the moves that were stated for core fractions now hold in any ordered field given by core Lean's
  classes, proved without choice through `OrderedFieldFacts` (page 9.2.5), so the same move works on core `Rat` and
  on the choice-free fractions of page 9.2.5.7 (the same action on a different object).
-/

import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts

namespace Moves

/-! ## The settings -/

/-- **Strictness**, a setting: `weak` reads "at least" (≤, and 0 ≤ x for "above zero"), `strict` reads "more than"
    (<, and 0 < x). -/
inductive Strictness
  | weak
  | strict
  deriving DecidableEq, Repr

/-- x is above zero in the sense s: 0 ≤ x when weak, 0 < x when strict. -/
@[reducible] def Strictness.aboveZero {α : Type _} [LE α] [LT α] [OfNat α 0] : Strictness → α → Prop
  | .weak, x => 0 ≤ x
  | .strict, x => 0 < x

/-- x is below y in the sense s: x ≤ y when weak, x < y when strict. -/
@[reducible] def Strictness.bound {α : Type _} [LE α] [LT α] : Strictness → α → α → Prop
  | .weak, x, y => x ≤ y
  | .strict, x, y => x < y

/-- **LineSide**, a setting: which side of a line a height sits on: `above` means the line is at or under the height,
    `below` at or over it. Shared by yield weighted average on same side of line (9.2.5.1) and yield bound of limit by
    every bracket end (9.2.5.4); moved here from 9.2.5.1 on Dec 14, 2026 so both can read it. -/
inductive LineSide | above | below
  deriving DecidableEq, Repr

/-- `side.holds line y`: the height y is on that side of the line's height `line`. -/
@[reducible] def LineSide.holds {α : Type _} [LE α] : LineSide → α → α → Prop
  | .above, line, y => line ≤ y
  | .below, line, y => y ≤ line

/-- **ProductInput**, a setting: which input of a product, `first` (the left factor) or `second` (the right one). -/
inductive ProductInput
  | first
  | second
  deriving DecidableEq, Repr

/-- The product with x in input i and the factor c in the other: x · c when i is first, c · x when i is second. -/
@[reducible] def ProductInput.withFactor {α : Type _} [Mul α] : ProductInput → α → α → α
  | .first, c, x => x * c
  | .second, c, x => c * x

/-- The product of a and its inverse, with the inverse in input i, is 1: a⁻¹ · a = 1 when i is first, a · a⁻¹ = 1
    when i is second. -/
@[reducible] def ProductInput.inverseProductIsOne {α : Type _} [Lean.Grind.Field α] : ProductInput → α → Prop
  | .first, a => a⁻¹ * a = 1
  | .second, a => a * a⁻¹ = 1

/-! ## The moves -/

/-- **yield product keeps sign above zero**.

    In plain words: two numbers that aren't negative multiply to one that isn't negative, and two positive numbers
    multiply to a positive one.

    Formally: in any ordered field (core fractions, or the choice-free fractions of 9.2.5.7), for a strictness s
    and elements a, b with s.aboveZero a and s.aboveZero b, returns s.aboveZero (a · b).

    Covers: `Rat.mul_nonneg` (s = weak) and `Rat.mul_pos` (s = strict); Mathlib's `mul_nonneg` and `mul_pos`. Its
    power form is `yield_product_keeps_sign_above_zero_power`. -/
theorem yield_product_keeps_sign_above_zero {α : Type _} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] :
    ∀ (s : Strictness) {a b : α}, s.aboveZero a → s.aboveZero b → s.aboveZero (a * b)
  | .weak, _, _, ha, hb => OrderedFieldFacts.mul_nonneg ha hb
  | .strict, _, _, ha, hb => OrderedFieldFacts.mul_pos ha hb

/-- **yield product keeps sign above zero**, power form: a power is a repeated product, so it keeps the sign too.

    In plain words: a number that isn't negative, raised to any whole power, isn't negative; a positive number raised
    to any whole power is positive.

    Formally: in any ordered field, for a strictness s, an element a with s.aboveZero a and a count n, returns s.aboveZero (a ^ n).

    Covers: `Rat.pow_nonneg` (s = weak) and `Rat.pow_pos` (s = strict); Mathlib's `pow_nonneg` and `pow_pos`. -/
theorem yield_product_keeps_sign_above_zero_power {α : Type _} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] :
    ∀ (s : Strictness) {a : α} {n : Nat}, s.aboveZero a → s.aboveZero (a ^ n)
  | .weak, _, _, ha => OrderedFieldFacts.pow_nonneg ha
  | .strict, _, _, ha => OrderedFieldFacts.pow_pos ha

/-- **yield product monotone in one input**.

    In plain words: if a is at most b, multiplying both by the same number that isn't negative keeps a at most b;
    if a is less than b and the number is positive, a stays less than b. Either input of the product may be the one
    that moves.

    Formally: in any ordered field, for a strictness s, an input i and elements a, b, c with s.bound a b and s.aboveZero c, returns
    s.bound (i.withFactor c a) (i.withFactor c b): a · c, b · c when i is first, c · a, c · b when i is second.

    Covers: `Rat.mul_le_mul_of_nonneg_left` (weak, second), `Rat.mul_le_mul_of_nonneg_right` (weak, first),
    `Rat.mul_lt_mul_of_pos_left` (strict, second), `Rat.mul_lt_mul_of_pos_right` (strict, first). Lean's "left"
    names the factor that stays fixed; this move names the input that moves. Mathlib: `mul_le_mul_of_nonneg_left`,
    `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, and the `gcongr` tactic. Its
    two-input sibling for the operation is yield composition monotone in both inputs. -/
theorem yield_product_monotone_in_one_input {α : Type _} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] :
    ∀ (s : Strictness) (i : ProductInput) {a b c : α},
      s.bound a b → s.aboveZero c → s.bound (i.withFactor c a) (i.withFactor c b)
  | .weak, .first, _, _, _, h, hc => OrderedFieldFacts.mul_le_mul_of_nonneg_right h hc
  | .weak, .second, _, _, _, h, hc => OrderedFieldFacts.mul_le_mul_of_nonneg_left h hc
  | .strict, .first, _, _, _, h, hc => OrderedFieldFacts.mul_lt_mul_of_pos_right h hc
  | .strict, .second, _, _, _, h, hc => OrderedFieldFacts.mul_lt_mul_of_pos_left h hc

/-- **yield weak bound from strict bound**.

    In plain words: if a is less than b, then a is also at most b.

    Formally: for a type with an order whose < is "≤ and not ≥" (fractions, integers, whole numbers), a < b returns
    a ≤ b.

    Covers: `Rat.le_of_lt` and `Int.le_of_lt` (one function for every such number kind, through
    `Lean.Grind.Preorder.le_of_lt`); Mathlib's `le_of_lt` and `LT.lt.le`. -/
theorem yield_weak_bound_from_strict_bound {α : Type _} [LE α] [LT α] [Std.LawfulOrderLT α] {a b : α} :
    a < b → a ≤ b :=
  Lean.Grind.Preorder.le_of_lt

/-- **view as power with one factor split off**. It changes only how the power is written, so it rewrites either
    way.

    In plain words: a to the power n + 1 is a to the power n, times one more a.

    Formally: in any semiring (fractions, integers, whole numbers), a ^ (n + 1) = a ^ n · a.

    Covers: `Rat.pow_succ`, `Nat.pow_succ`, `Lean.Grind.Semiring.pow_succ` (one function for every number kind);
    Mathlib's `pow_succ`. The empty power, a ^ 0 = 1, is a different fact and keeps Lean's name (`Rat.pow_zero`). -/
theorem view_as_power_with_one_factor_split_off {α : Type _} [Lean.Grind.Semiring α] (a : α) (n : Nat) :
    a ^ (n + 1) = a ^ n * a :=
  Lean.Grind.Semiring.pow_succ a n

/-- **yield equal one from product with inverse**.

    In plain words: a number that isn't zero, times one over itself, gives 1, whichever side the inverse is on.

    Formally: in any field (fractions included), for an input i, an element a and a ≠ 0, returns
    i.inverseProductIsOne a: a⁻¹ · a = 1 when the inverse is the first input, a · a⁻¹ = 1 when it is the second.

    Covers: `Rat.inv_mul_cancel` and `Lean.Grind.Field.inv_mul_cancel` (first), `Rat.mul_inv_cancel` and
    `Lean.Grind.Field.mul_inv_cancel` (second), one function for every field; Mathlib's `inv_mul_cancel₀` and
    `mul_inv_cancel₀`. -/
theorem yield_equal_one_from_product_with_inverse {α : Type _} [Lean.Grind.Field α] :
    ∀ (i : ProductInput) (a : α), a ≠ 0 → i.inverseProductIsOne a
  | .first, _, h => Lean.Grind.Field.inv_mul_cancel h
  | .second, _, h => Lean.Grind.Field.mul_inv_cancel h

/-- **yield inverse keeps sign above zero**.

    In plain words: one over a positive number is positive, and one over a number that isn't negative isn't
    negative (one over 0 is 0 here, as in Lean).

    Formally: in any ordered field, for a strictness s and an element a with s.aboveZero a, returns s.aboveZero a⁻¹.

    Covers: `Rat.inv_pos` read from right to left (s = strict) and `Lean.Grind.Field.IsOrdered.inv_nonneg_iff`
    read from right to left (s = weak); Mathlib's `inv_pos_of_pos` and `inv_nonneg_of_nonneg`. -/
theorem yield_inverse_keeps_sign_above_zero {α : Type _} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] :
    ∀ (s : Strictness) {a : α}, s.aboveZero a → s.aboveZero a⁻¹
  | .weak, _, h => OrderedFieldFacts.inv_nonneg_of_nonneg h
  | .strict, _, h => OrderedFieldFacts.inv_pos.2 h

end Moves
