/-
  FusedAlgebra.Lean_0_1__Base: the shared lemmas of Fused Hyperoperation Algebra
  ====================================================================

  Every topic module imports this file, so each law is proved once.
  Core Lean 4 only (no mathlib, no `sorry`). Written for Lean 4.37.

  The operation, with its cross term left open:       a + b + (a crossed with b)
  The circle operation (called mult-add before 1.0):  a ◯ b = a + b + a·b = (1 + a)(1 + b) − 1
  Weighted family:     a ◯[k] b = a + b + a·k·b (k·a·b for numbers),  1 + k(a ◯[k] b) = (1 + ka)(1 + kb)
  Circle power:        a^(◯n) = (1 + a)^n − 1
  Way back (inverse):  a ◯ (−a/(1 + a)) = 0, everywhere but the wall a = −1

  Names (v0.6.0): read as a line y = m·x + b, the element a has slope
  m = 1 + k·a (`slope_of_circK_equal_product_of_slopes` below) and intercept b = a. The
  operation keeps its names, `circ` and `circK`; the map view, with fields `m`
  and `b`, is in Foundations/Lean_0_7__SlopeIntercept.lean.

  The laws are stated once for any semiring, order kept (so they hold on Nat, Int and Rat, and on
  matrices and quaternions, at the same time). Only what swaps two elements asks for a commutative one; the ones that
  need minus are stated for commutative rings, and the inverse for fields. `constructive_ring` (page 9.2.5) does the ring arithmetic without choice, and the field steps are written out from the inverse's own law.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CircleOp

open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 0. The operation, with its cross term left open

Everything the library composes has one shape: keep the first thing, keep the second, and add what the two make together.
That shape is defined here once, and only the last part, the cross term, is left open. Numbers on a dial, matrices,
quaternions, layer aggregates and the rest are settings of it. Nothing has to be true of the cross term to compose with it;
each fact below asks for the one property it needs, and for those elements alone where it can. -/

section AnyCrossTerm
variable {A : Type}

/-- **The operation with any cross term**: a + b + cross a b.
    Plain words: put two things side by side, and add the corner that they make together.
    Formal: for a set with an addition and any map `cross` of two inputs, a, b ↦ a + b + cross a b. Nothing is asked of `cross`.
    Picture: a square of side 1 whose sides grow by a and by b gains two strips, a and b, and the corner where they meet.
    The cross term is that corner; what kind of corner it is, is the whole difference between one number system and another.
    Settings: a·k·b on dial k (`circK`); a·b on dial 1 (`circ`); 0 on dial 0, plain adding; k times the cut sum for layer
    aggregates (`Moves.Layers.LayerAggregates.compose`, page 9.2.5.9.1); any multiplication table (page 0.4.4.3).
    Standard terms: the circle operation of ring theory, for a product that need not have a 1 or group (algebra); a sum with an
    interaction term (statistics); `UNION ALL` of two tables and their join (SQL). -/
def composeWithCrossTerm [Add A] (cross : A → A → A) (a b : A) : A := a + b + cross a b

/-- **The cross term distributes over addition**, on each side.
    Plain words: cross a sum with something and you get the sum of the crosses, so a corner can be cut into strips.
    Formal: cross (a + b) c = cross a c + cross b c and cross a (b + c) = cross a b + cross a c.
    Standard terms: a biadditive map; the distributive laws (algebra). -/
structure DistributesOverAddition [Add A] (cross : A → A → A) : Prop where
  add_left : ∀ a b c, cross (a + b) c = cross a c + cross b c
  add_right : ∀ a b c, cross a (b + c) = cross a b + cross a c

section Facts
variable [AddCommMonoid A] {cross : A → A → A}

/-- **Three things group as soon as their cross terms do**, when the cross term distributes over addition.
    Plain words: with three things there are three strips, three corners and one innermost block. Everything but the block comes out the
    same either way, so brackets matter only if they matter to the block.
    Only the three elements at hand are asked about, so it also serves a product that groups for some triples and not for others. -/
theorem composeWithCrossTerm_assoc (distributes : DistributesOverAddition cross) {a b c : A}
    (cross_groups : cross (cross a b) c = cross a (cross b c)) :
    composeWithCrossTerm cross (composeWithCrossTerm cross a b) c = composeWithCrossTerm cross a (composeWithCrossTerm cross b c) := by
  unfold composeWithCrossTerm
  rw [distributes.add_left, distributes.add_left, distributes.add_right, distributes.add_right, cross_groups]; constructive_ac

/-- Two things can trade places as soon as their cross term lets them. -/
theorem composeWithCrossTerm_comm {a b : A} (cross_commutes : cross a b = cross b a) :
    composeWithCrossTerm cross a b = composeWithCrossTerm cross b a := by
  unfold composeWithCrossTerm; rw [cross_commutes, AddCommMonoid.add_comm a b]

/-- Composing with 0 on the right changes nothing, where crossing with 0 gives 0. -/
theorem composeWithCrossTerm_zero {a : A} (cross_zero : cross a 0 = 0) : composeWithCrossTerm cross a 0 = a := by
  unfold composeWithCrossTerm; rw [cross_zero, AddCommMonoid.add_zero, AddCommMonoid.add_zero]

/-- Composing with 0 on the left changes nothing, where crossing with 0 gives 0. -/
theorem zero_composeWithCrossTerm {a : A} (zero_cross : cross 0 a = 0) : composeWithCrossTerm cross 0 a = a := by
  unfold composeWithCrossTerm; rw [zero_cross, AddCommMonoid.add_zero, AddCommMonoid.add_comm, AddCommMonoid.add_zero]

end Facts
end AnyCrossTerm

/-! ## 0b. The undo, with the operation left open

To undo a thing is to compose it with something that brings back the start, the value that changes nothing. Nothing else about the
operation matters to the idea, so it is defined here for any operation with a start. Numbers on a dial, matrices, layer aggregates,
straight maps and whole chains are settings of it.

An undo works from both sides. Where order matters that is asked for and not free: on a list, "drop the first entry" is undone from one side by
"put a 3 in front" and just as well by "put a 7 in front", and neither works from the other side. An undo from both sides is the only one. -/

section AnyOperation
variable {A : Type} {op : A → A → A} {e : A}

/-- **A thing that can be undone, carried with its undo.**
    Plain words: a thing together with the one that cancels it. Compose the two, in either order, and you are back at the start, as if
    nothing had happened.
    Formal: for an operation `op` and its identity e, an element a with an element a⁻ and the two equations op a a⁻ = e and op a⁻ a = e. The undo is
    data, so nothing is chosen or searched for.
    Picture: a step, and the same step walked back.
    Settings: numbers on dial k (`InvertibleOnDial`, page 0.1.8); matrices off the wall (`TwoByTwoMatrix.invertibleOffWall`, page 7.1.2);
    layer aggregates, which always have one (`Moves.Layers.LayerAggregates.invertible`, page 9.2.5.9.1.1); a chain whose links have one
    (`InvertibleUnder.ofLinks`).
    Standard terms: an invertible element with its two-sided inverse (algebra; Mathlib's `Invertible`, for any operation); a transform stored
    with its inverse (graphics); a reversible step with its undo recorded (computer science). -/
structure InvertibleUnder (op : A → A → A) (e a : A) where
  /-- **inverse**: the undo of a.
      Plain words: the thing that cancels a, from either side.
      Formal: the element a⁻ with op a a⁻ = e and op a⁻ a = e; for an operation that groups it is unique
      (`InvertibleUnder.eq_inverse_of_comp_right`, `InvertibleUnder.eq_inverse_of_comp_left`).
      Standard terms: inverse element (group theory); quasi-inverse (ring theory); inverse transform (graphics). -/
  inverse : A
  /-- The undo behind a brings back the start. -/
  comp_inverse : op a inverse = e
  /-- The undo in front of a brings back the start. -/
  inverse_comp : op inverse a = e

/-- **An undo in front and an undo behind are the same**, when the three things group and the start changes neither.
    Plain words: b cancels a from the front and c cancels it from the back. Put all three in a row, b a c: bracket the first two and c is left,
    bracket the last two and b is left.
    Only the three elements at hand are asked about, so it also serves an operation that groups for some and not for others. The pages that
    say an undo is the only one cite this. Mathlib has the same fact for multiplication, as `left_inv_eq_right_inv`. -/
theorem inverse_in_front_equal_inverse_behind {a b c : A} (start_keeps_behind : op b e = b) (start_keeps_in_front : op e c = c)
    (groups : op (op b a) c = op b (op a c)) (undoes_in_front : op b a = e) (undoes_behind : op a c = e) : b = c := by
  rw [← start_keeps_behind, ← undoes_behind, ← groups, undoes_in_front, start_keeps_in_front]

namespace InvertibleUnder
variable [Std.Associative op] [Std.LawfulIdentity op e] {a b c : A}

/-- **The undo is the only one**: whatever cancels a from behind is its undo. -/
theorem eq_inverse_of_comp_right (h : InvertibleUnder op e a) (undoes_behind : op a b = e) : b = h.inverse :=
  (inverse_in_front_equal_inverse_behind (Std.LawfulRightIdentity.right_id _) (Std.LawfulLeftIdentity.left_id _)
    (Std.Associative.assoc _ _ _) h.inverse_comp undoes_behind).symm

/-- Whatever cancels a from the front is its undo. -/
theorem eq_inverse_of_comp_left (h : InvertibleUnder op e a) (undoes_in_front : op b a = e) : b = h.inverse :=
  inverse_in_front_equal_inverse_behind (Std.LawfulRightIdentity.right_id _) (Std.LawfulLeftIdentity.left_id _)
    (Std.Associative.assoc _ _ _) undoes_in_front h.comp_inverse

/-- **Taking a off again**: compose b with a and then with a's undo, and b is left. -/
theorem comp_inverse_cancel_right (h : InvertibleUnder op e a) (b : A) : op (op b a) h.inverse = b := by
  rw [Std.Associative.assoc (op := op), h.comp_inverse]; exact Std.LawfulRightIdentity.right_id b

/-- **Putting a back**: compose b with a's undo and then with a, and b is left. -/
theorem inverse_comp_cancel_right (h : InvertibleUnder op e a) (b : A) : op (op b h.inverse) a = b := by
  rw [Std.Associative.assoc (op := op), h.inverse_comp]; exact Std.LawfulRightIdentity.right_id b

/-- **Cancelling something that can be undone**: op a c = op b c gives a = b. -/
theorem cancel_right (h : InvertibleUnder op e c) (same : op a c = op b c) : a = b := by
  rw [← h.comp_inverse_cancel_right a, same, h.comp_inverse_cancel_right]

/-- **The tail of a chain is replaced by one more link behind it**, where order is kept.
    Plain words: to change something in the middle of a log, walk back past it, and then walk on again the way it should have gone. Both go
    into one new entry at the end of the log; no entry is erased. What came before plays no part.
    Formal: when `tail` has an undo, (before ∘ tail) ∘ (tail⁻ ∘ other) = before ∘ other.
    Picture: a path walked back to a fork and then along the other branch.
    Recipes, for an event in the middle with `later` behind it: take the event out with tail = event ∘ later and other = later; put another
    event in its place with other = another ∘ later; put a late one in with tail = later and other = event ∘ later. The tail's undo
    comes from its links' (`InvertibleUnder.comp`, `InvertibleUnder.ofLinks`). Where order doesn't matter, what came later drops out, and the
    event's own undo takes it out (`CircleOp.aggregate_rest_eq_differenceOnDial`, page 0.1.9).
    Standard terms: for taking an event out, the added link y⁻¹a⁻¹y is a conjugate of the event's inverse (group theory); a compensating entry
    (databases, accounting); a revert carried past later changes (version control). -/
theorem tail_replaced_by_one_link_behind {tail : A} (undone : InvertibleUnder op e tail) (before other : A) :
    op (op before tail) (op undone.inverse other) = op before other := by
  rw [← Std.Associative.assoc (op := op), undone.comp_inverse_cancel_right]

omit [Std.Associative op] [Std.LawfulIdentity op e] in
/-- **Undoing the undo gives the thing back.** -/
def symm (h : InvertibleUnder op e a) : InvertibleUnder op e h.inverse := ⟨a, h.inverse_comp, h.comp_inverse⟩

/-- **The undo of a composition runs backwards**: first undo b, then a.
    Plain words: socks go on before shoes, so shoes come off before socks. Where order doesn't matter it may be read either way.
    Formal: the undo of op a b is op b⁻ a⁻. -/
def comp (first : InvertibleUnder op e a) (second : InvertibleUnder op e b) : InvertibleUnder op e (op a b) where
  inverse := op second.inverse first.inverse
  comp_inverse := by rw [← Std.Associative.assoc (op := op), second.comp_inverse_cancel_right, first.comp_inverse]
  inverse_comp := by rw [← Std.Associative.assoc (op := op), first.inverse_comp_cancel_right, second.inverse_comp]

omit [Std.Associative op] [Std.LawfulIdentity op e] in
/-- Where order doesn't matter, one side is enough. -/
def ofUndoesBehind [Std.Commutative op] (b : A) (undoes_behind : op a b = e) : InvertibleUnder op e a :=
  ⟨b, undoes_behind, (Std.Commutative.comm b a).trans undoes_behind⟩

/-- **When everything can be undone from behind, one side is enough**, also where order matters.
    Plain words: the undo has an undo of its own, and that one can only be the thing itself.
    Standard terms: a monoid with right inverses is a group (algebra). -/
def ofUndoForAll (undo : A → A) (undoes_behind : ∀ a, op a (undo a) = e) (a : A) : InvertibleUnder op e a where
  inverse := undo a
  comp_inverse := undoes_behind a
  inverse_comp := by
    have own : a = undo (undo a) :=
      inverse_in_front_equal_inverse_behind (Std.LawfulRightIdentity.right_id _) (Std.LawfulLeftIdentity.left_id _)
        (Std.Associative.assoc _ _ _) (undoes_behind a) (undoes_behind (undo a))
    have h := undoes_behind (undo a)
    rwa [← own] at h

end InvertibleUnder
end AnyOperation

/-! ## 1. The circle operation on any semiring, order kept

Nothing in this section swaps two factors, so it holds for matrices, turns and quaternions as it does for numbers. The dial
stands between the two elements, a + b + a·k·b: the corner where side a meets side b. For numbers that is k·a·b
(`circK_eq_add_add_mul`, section 2). -/

section Semiring
variable {R : Type} [Semiring R]

/-- The circle operation: a ◯ b = a + b + a·b (ring theory's circle operation, plus convention; called mult-add before 1.0). -/
def circ (a b : R) : R := a + b + a * b

@[inherit_doc] scoped infixl:65 " ◯ " => circ

/-- What the operation is: a and b composed is a + b + a·b. -/
theorem circ_def (a b : R) : circ a b = a + b + a * b := rfl

/-- The circle operation is the operation whose cross term is the product: the same definition, by unfolding. -/
theorem circ_eq_composeWithCrossTerm : (circ : R → R → R) = composeWithCrossTerm fun a b => a * b := rfl

/-- The lift: the circle operation is multiplication seen through x ↦ 1 + x. -/
theorem slope_of_circ_equal_product_of_slopes (a b : R) : 1 + circ a b = (1 + a) * (1 + b) := by
  unfold circ; rw [Semiring.right_distrib, Semiring.one_mul, Semiring.left_distrib, Semiring.mul_one]; constructive_ac

/-- The lift with the 1 on the right (handy on Nat, where we add 1 to both sides). -/
theorem circ_add_one (a b : R) : circ a b + 1 = (a + 1) * (b + 1) := by
  rw [Semiring.add_comm, slope_of_circ_equal_product_of_slopes, Semiring.add_comm 1 a, Semiring.add_comm 1 b]

/-- **Grouping doesn't matter**: composing a with b and then c is composing a with the composition of b and c. The slopes 1 + a multiply, and products can be grouped either way. -/
theorem circ_assoc (a b c : R) :
    circ (circ a b) c = circ a (circ b c) :=
  composeWithCrossTerm_assoc ⟨Semiring.right_distrib, Semiring.left_distrib⟩ (Semiring.mul_assoc a b c)

/-- 0 is the identity of the circle operation (because 1 is the identity of ×). -/
theorem circ_zero (a : R) : circ a 0 = a := composeWithCrossTerm_zero (Semiring.mul_zero a)

theorem zero_circ (a : R) : circ 0 a = a := zero_composeWithCrossTerm (Semiring.zero_mul a)

-- `circ_excess` (The circle operation is never less than its two pieces added): same statement as `CircleOp.circ_def`, kept there (one proof per fact, Dec 17, 2026).

/-! ### The weighted family a ◯[k] b = a + b + a·k·b -/

/-- The circle operation with dial k: a ◯[k] b = a + b + a·k·b, which for numbers is a + b + k·a·b.
    Plain words: add the two, and add the corner between them, weighted by the dial that sits where they meet.
    Where order matters the dial's place counts. Between the two elements, every fact of this section holds for every
    dial. In front of them, grouping needs the dial to slide past the elements (page 9.2.5.9.2). -/
def circK (k a b : R) : R := a + b + a * k * b

@[inherit_doc] scoped notation:65 a:65 " ◯[" k "] " b:66 => circK k a b

theorem circK_def (k a b : R) : circK k a b = a + b + a * k * b := rfl

/-- The operation on dial k is the operation with cross term a·k·b: the same definition, by unfolding. It is also written out above,
    as the circle operation is, because proofs all over the library open either one in a single step. -/
theorem circK_eq_composeWithCrossTerm (k : R) : circK k = composeWithCrossTerm fun a b => a * k * b := rfl

/-- The cross term of dial k distributes over addition, on any semiring. -/
theorem distributesOverAddition_mul_mul (k : R) : DistributesOverAddition fun a b : R => a * k * b where
  add_left a b c := by rw [Semiring.right_distrib, Semiring.right_distrib]
  add_right a b c := Semiring.left_distrib (a * k) b c

/-- The weighted lift: 1 + k·(a ◯[k] b) = (1 + k·a)(1 + k·b). -/
theorem slope_of_circK_equal_product_of_slopes (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by
  unfold circK; simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one, Semiring.mul_assoc]
  constructive_ac

/-- The same with the dial on the other side: (1 + a·k)(1 + b·k) = 1 + (a ◯[k] b)·k. For numbers the two slopes are one. -/
theorem right_slope_of_circK_equal_product_of_right_slopes (k a b : R) : 1 + circK k a b * k = (1 + a * k) * (1 + b * k) := by
  unfold circK; simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one, Semiring.mul_assoc]
  constructive_ac

/-- The circle operation with dial k is the plain circle operation seen through x ↦ k·x. -/
theorem circK_scale (k a b : R) : k * circK k a b = circ (k * a) (k * b) := by
  unfold circK circ; simp only [Semiring.left_distrib, Semiring.mul_assoc]

/-- A change of units moves the dial: scaling both elements by s, with the dial k moved to k' where k'·s = k, scales
    the composition by s. (On every direction at once this is the move view as scaled, page 9.2.5.1.) -/
theorem circK_rescale (k k' s a b : R) (h : k' * s = k) : s * circK k a b = circK k' (s * a) (s * b) := by
  unfold circK; rw [← h]; simp only [Semiring.left_distrib, Semiring.mul_assoc]

/-- **Grouping doesn't matter** on any dial k: (a ◯[k] b) ◯[k] c = a ◯[k] (b ◯[k] c). -/
theorem circK_assoc (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) :=
  composeWithCrossTerm_assoc (distributesOverAddition_mul_mul k) (by simp only [Semiring.mul_assoc])

/-- Composing with 0 on the right changes nothing, on any dial k: a ◯[k] 0 = a. -/
theorem circK_zero (k a : R) : circK k a 0 = a :=
  composeWithCrossTerm_zero (cross := fun a b => a * k * b) (Semiring.mul_zero (a * k))

/-- Composing with 0 on the left changes nothing, on any dial k: 0 ◯[k] a = a. -/
theorem zero_circK (k a : R) : circK k 0 a = a :=
  zero_composeWithCrossTerm (cross := fun a b => a * k * b) (by rw [Semiring.zero_mul, Semiring.zero_mul])

/-- Every dial groups, in the form that core Lean's tactics and the moves for any operation ask for. -/
instance (k : R) : Std.Associative (circK k) := ⟨circK_assoc k⟩

/-- 0 is the unit of every dial, in the same form; so `constructive_ac` drops it. -/
instance (k : R) : Std.LawfulIdentity (circK k) 0 where
  left_id := zero_circK k
  right_id := circK_zero k

/-- k = 0: no corner, plain addition. -/
theorem circK_weight_zero (a b : R) : circK 0 a b = a + b := by
  unfold circK; rw [Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]

/-- k = 1: the plain circle operation. -/
theorem circK_one (a b : R) : circK 1 a b = circ a b := by
  unfold circK circ; rw [Semiring.mul_one]

/-! ### Plain powers by repeated multiplication

  `pw x n` is x·x·…·x, built step by step so every power law a topic uses is
  proved here (it equals the built-in `x ^ n`, see `pw_eq_pow`). -/

def pw (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pw x n * x

theorem pw_eq_pow (x : R) (n : Nat) : pw x n = x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ n ih => rw [Semiring.pow_succ, pw, ih]

theorem pw_add (x : R) (m n : Nat) : pw x (m + n) = pw x m * pw x n := by
  induction n with
  | zero => simp only [Nat.add_zero, pw]; rw [Semiring.mul_one]
  | succ n ih => rw [Nat.add_succ, pw, pw, ih, Semiring.mul_assoc]

theorem pw_mul (x : R) (m n : Nat) : pw x (m * n) = pw (pw x m) n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pw]
  | succ n ih => rw [Nat.mul_succ, pw_add, ih, pw]

theorem pw_one (n : Nat) : pw (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih, Semiring.mul_one]

/-! ### Two power laws core Lean does not state for every number type (the third, `pow_add`, is shared) -/

-- `pow_add'` (a^(m+n) = a^m·a^n): the shared `OrderedFieldFacts.pow_add`, one proof per fact.

-- `mul_pow'` ((a·b)ⁿ = aⁿ·bⁿ): the shared `OrderedFieldFacts.mul_pow`, one proof per fact (Dec 19, 2026).

-- `one_pow'` (1ⁿ = 1): the shared `OrderedFieldFacts.one_pow`, one proof per fact (Dec 19, 2026).

/-! ### Powers: a ◯ a ◯ … ◯ a climbs the cube -/

/-- The circle power a^(◯n): n copies of a, combined by the circle operation. -/
def mpow (a : R) : Nat → R
  | 0 => 0
  | n + 1 => circ (mpow a n) a

/-- 1 + a^(◯n) = (1 + a)^n. -/
theorem slope_of_circ_power_equal_power_of_slope (a : R) (n : Nat) : 1 + mpow a n = (1 + a) ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Semiring.add_zero 1
  | succ n ih => rw [Semiring.pow_succ, ← ih, mpow, slope_of_circ_equal_product_of_slopes]

/-- Powers add: a^(◯(m+n)) = a^(◯m) ◯ a^(◯n). -/
theorem mpow_add (a : R) (m n : Nat) : mpow a (m + n) = circ (mpow a m) (mpow a n) := by
  induction n with
  | zero => simp only [Nat.add_zero, mpow]; rw [circ_zero]
  | succ n ih => rw [← Nat.add_assoc, mpow, mpow, ih, circ_assoc]

/-- The weighted power: n copies of a under ◯[k]. -/
def wpow (k a : R) : Nat → R
  | 0 => 0
  | n + 1 => circK k (wpow k a n) a

/-- 1 + k·a^(◯[k]n) = (1 + k·a)^n. -/
theorem slope_of_circK_power_equal_power_of_slope (k a : R) (n : Nat) : 1 + k * wpow k a n = (1 + k * a) ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; simp only [wpow]; rw [Semiring.mul_zero, Semiring.add_zero]
  | succ n ih => rw [Semiring.pow_succ, ← ih, wpow, slope_of_circK_equal_product_of_slopes]

/-- One more copy in front or at the back: the same, since every copy is the same. -/
theorem circK_wpow_eq_wpow_circK (k a : R) (n : Nat) : circK k a (wpow k a n) = circK k (wpow k a n) a := by
  induction n with
  | zero => simp only [wpow]; rw [circK_zero, zero_circK]
  | succ n ih => rw [wpow, ← circK_assoc, ih]

theorem wpow_one (a : R) (n : Nat) : wpow 1 a n = mpow a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wpow, mpow, ih, circK_one]

/-! ### Folds: the two facts every aggregate reads

  A fold runs an operation along a list. For any operation that groups, a fold can be cut anywhere; when the operation
  also ignores order, the fold ignores the order of the list. Both are proved once here, for any operation, and read
  by the aggregate of a chain on every dial (page 9.2.5.9), by `foldCirc` below and by the two-dial state (page 0.1.9). -/

section Folds
variable {R : Type} (op : R → R → R) (e : R)

/-- Folding two lists run together, for an operation that groups and has e as its identity on the left. -/
theorem foldr_append_of_assoc (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a) :
    ∀ l l' : List R, (l ++ l').foldr op e = op (l.foldr op e) (l'.foldr op e)
  | [], l' => by simp only [List.nil_append, List.foldr_nil]; rw [hleft]
  | a :: l, l' => by
    simp only [List.cons_append, List.foldr_cons]; rw [foldr_append_of_assoc hassoc hleft l l', hassoc]

/-- **Reordering asks only the links to commute**: for an operation that groups, two lists with the same links have the
    same fold as soon as the links of the list commute with each other. The operation itself may see order.
    Plain words: you may shuffle the things that don't mind, even in a world where order matters. Settings: powers of one
    matrix, turns about one axis. Mathlib: `List.Perm.prod_eq'`. -/
theorem fold_unchanged_by_reordering_links_that_commute (groups : ∀ a b c, op (op a b) c = op a (op b c)) {l l' : List R} (same_links : l.Perm l')
    (links_commute : ∀ a ∈ l, ∀ b ∈ l, op a b = op b a) : l.foldr op e = l'.foldr op e := by
  induction same_links with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun a ha b hb => links_commute a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
  | swap x y l =>
    simp only [List.foldr_cons]
    rw [← groups, ← groups, links_commute y (List.mem_cons_self ..) x (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
  | trans first _ ih₁ ih₂ =>
    exact (ih₁ links_commute).trans (ih₂ fun a ha b hb => links_commute a (first.mem_iff.mpr ha) b (first.mem_iff.mpr hb))

/-- Folding an operation that groups and ignores order gives the same value for any reordering of the list. -/
theorem foldr_eq_of_perm (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    {l l' : List R} (h : l.Perm l') : l.foldr op e = l'.foldr op e :=
  fold_unchanged_by_reordering_links_that_commute op e hassoc h fun a _ b _ => hcomm a b

end Folds

/-! ### Undoing a whole chain

  Walk the chain back: the last link is undone first. One definition serves every kind of link, and one fact says that what it folds to
  undoes what the chain folds to. -/

section UndoneChains
variable {L M : Type}

/-- **Every link undone, last first.**
    Plain words: to walk back, take the last step back first, then the one before it, down to the first.
    Formal: map each link to its undo, and reverse the list. Nothing is composed yet, and nothing is asked of `undo`.
    Settings: a loop walked backwards (`CircleOp.reverseWord`, page 0.1.9); a log of steps with every mark turned
    (`Moves.Layers.undoneChain`, page 9.2.5.9.1.6).
    Standard terms: the inverse of a word in a free group (algebra); unwinding an undo stack (computer science); a path run backwards (geometry). -/
def undoEveryLink (undo : L → M) (links : List L) : List M := (links.map undo).reverse

/-- The first link is undone last. -/
theorem undoEveryLink_cons (undo : L → M) (link : L) (links : List L) :
    undoEveryLink undo (link :: links) = undoEveryLink undo links ++ [undo link] := by
  unfold undoEveryLink; rw [List.map_cons, List.reverse_cons]

/-- Walked back twice, the chain is itself again, when undoing a link twice gives the link. -/
theorem undoEveryLink_undoEveryLink {undo : L → L} (undo_undo : ∀ link, undo (undo link) = link) (links : List L) :
    undoEveryLink undo (undoEveryLink undo links) = links := by
  unfold undoEveryLink
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun link _ => undo_undo link).trans (List.map_id' links)

/-- **A chain can be undone when its links can**: undo every link, last first. Order is kept throughout, so it serves matrices and turns as
    it does numbers.
    Plain words: if every step can be taken back, so can the walk.
    Formal: when `value link` and `undone link` cancel from both sides, the fold of the links' values has as its undo the fold of
    `undoEveryLink undone links`.
    Standard terms: (x₁ x₂ … xₙ)⁻¹ = xₙ⁻¹ … x₂⁻¹ x₁⁻¹ (group theory; Mathlib `List.prod_inv_reverse`). -/
def InvertibleUnder.ofLinks {A : Type} {op : A → A → A} {e : A} [Std.Associative op] [Std.LawfulIdentity op e] (value undone : L → A) :
    ∀ links : List L, (∀ link ∈ links, op (value link) (undone link) = e ∧ op (undone link) (value link) = e) →
      InvertibleUnder op e ((links.map value).foldr op e)
  | links, cancel => {
      inverse := (undoEveryLink undone links).foldr op e
      comp_inverse := (both links cancel).1
      inverse_comp := (both links cancel).2 }
where
  both : ∀ links : List L, (∀ link ∈ links, op (value link) (undone link) = e ∧ op (undone link) (value link) = e) →
      op ((links.map value).foldr op e) ((undoEveryLink undone links).foldr op e) = e ∧
      op ((undoEveryLink undone links).foldr op e) ((links.map value).foldr op e) = e
    | [], _ => ⟨Std.LawfulLeftIdentity.left_id e, Std.LawfulLeftIdentity.left_id e⟩
    | link :: links, cancel => by
      have here := cancel link List.mem_cons_self
      have rest := both links fun other among => cancel other (List.mem_cons_of_mem _ among)
      let walk := (InvertibleUnder.mk (e := e) (undone link) here.1 here.2).comp (InvertibleUnder.mk (e := e) _ rest.1 rest.2)
      have last_first : (undoEveryLink undone (link :: links)).foldr op e = op ((undoEveryLink undone links).foldr op e) (undone link) := by
        rw [undoEveryLink_cons, foldr_append_of_assoc op e Std.Associative.assoc Std.LawfulLeftIdentity.left_id]
        exact congrArg (op _) (Std.LawfulRightIdentity.right_id (undone link))
      rw [last_first]; exact ⟨walk.comp_inverse, walk.inverse_comp⟩

end UndoneChains

/-! ### A chain and its aggregate

  Two things, kept apart. A **chain** is the links in order, each one still there. Its **aggregate** is the one number
  you get by composing them all. A **sum** is the aggregate on dial 0. Different chains can share an aggregate (on dial
  4, both 2, 12 and 5, 5 come to 110), so the number alone doesn't say which chain it came from. -/

/-- **Chain**: links in order, with the operation that composes them, each link still there.
    Plain words: a row of things to compose, first to last, and how to compose them. Nothing has been worked out yet, so
    nothing is lost: you can read any link, cut the row, or add to it.
    Formal: an operation on A, the value its empty chain gives, and a list of links in A. On dial k the operation is ∘ₖ and
    the empty chain gives 0, written `chain k l`.
    Settings: numbers on dial k (`chain`); affine maps under composition (`Moves.Borrowed.foldLines`); pairs on two dials
    (`CircleOp.aggregateState`, page 0.1.9); layer aggregates (`Moves.Layers.layerAggregatesOfSteps`, page 9.2.5.9.1).
    Standard terms: a word in the free monoid, with the map that multiplies it out (algebra); a list with its reducer and
    initial value (computer science); the rows of a group, before `SUM` (SQL); a transform stack (graphics); stages in
    series (engineering). Not the order theorist's chain (a totally ordered subset) and not the topologist's (a formal
    sum of cells). -/
structure Chain (A : Type) where
  /-- **operation**: how two neighbours compose; on dial k, a ∘ₖ b = a + b + k·a·b. -/
  operation : A → A → A
  /-- **identity**: what a chain with no links gives; on every dial, 0. -/
  identity : A
  /-- **links**: what is to be composed, first to last. -/
  links : List A

/-- **aggregate**: the one value you get by composing all the links.
    Plain words: compose everything in the chain, one after another, and keep the result.
    Formal: for links x₁, …, xₙ it is x₁ ∘ (x₂ ∘ (… (xₙ ∘ identity))), Lean's own `List.foldr`; on dial k,
    x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ, and 0 for no links.
    It is the one word for composing a whole list. The older names are settings of it, each with a one-line bridge: a sum
    is the aggregate on dial 0 (`aggregate_zero_eq_sumL`; over 0, …, m − 1, `CircleOp.E.aggregate_zero_range_eq_rsum`), the plain
    circle fold is dial 1 (`aggregate_one_eq_foldCirc`), a power is n copies of one link (`aggregate_replicate_eq_wpow`), and
    the slope of an aggregate is the product of the slopes (`slope_of_circK_aggregate_equal_product_of_slopes`).
    Standard terms: fold, reduce (computer science); an aggregate such as `SUM` over a column (SQL); a finite product in a
    monoid (algebra; Mathlib `List.prod`); the composite of a transform stack (graphics). -/
def Chain.aggregate {A : Type} (c : Chain A) : A := c.links.foldr c.operation c.identity

/-- **chain k l**: the chain on dial k with links l, x₁ ◯[k] x₂ ◯[k] … ◯[k] xₙ before it is worked out.
    Plain words: the list l, to be composed on dial k.
    Formal: operation ∘ₖ, identity 0, links l. Its one number is `(chain k l).aggregate`. -/
abbrev chain (k : R) (l : List R) : Chain R := ⟨circK k, 0, l⟩

theorem aggregate_nil (k : R) : (chain k []).aggregate = 0 := rfl

/-- One more link at the front is one more composition. -/
theorem aggregate_cons (k a : R) (l : List R) : (chain k (a :: l)).aggregate = circK k a (chain k l).aggregate := rfl

-- Two chains, one aggregate: on dial 4, 2 ∘ 12 = 5 ∘ 5 = 110, and the links still tell them apart.
example : (chain (4 : Nat) [2, 12]).aggregate = (chain 4 [5, 5]).aggregate
    ∧ (chain (4 : Nat) [2, 12]).links ≠ (chain 4 [5, 5]).links := by decide

/-- The circle operation of a list. -/
def foldCirc : List R → R
  | [] => 0
  | a :: l => circ a (foldCirc l)

/-- Product of a list. -/
def prodL : List R → R
  | [] => 1
  | a :: l => a * prodL l

/-- Sum of a list. -/
def sumL : List R → R
  | [] => 0
  | a :: l => a + sumL l

/-! One word for every aggregate: each older name is the aggregate of a chain with a setting. -/

/-- A sum is the aggregate on dial 0. -/
theorem aggregate_zero_eq_sumL : ∀ l : List R, (chain 0 l).aggregate = sumL l
  | [] => rfl
  | a :: l => by rw [aggregate_cons, circK_weight_zero, aggregate_zero_eq_sumL l]; rfl

/-- The circle operation of a list is the aggregate on dial 1. -/
theorem aggregate_one_eq_foldCirc : ∀ l : List R, (chain 1 l).aggregate = foldCirc l
  | [] => rfl
  | a :: l => by rw [aggregate_cons, circK_one, aggregate_one_eq_foldCirc l]; rfl

/-- A product is the aggregate under plain multiplying, with identity 1. -/
theorem aggregate_mul_eq_prodL : ∀ l : List R, (Chain.mk (· * ·) 1 l).aggregate = prodL l
  | [] => rfl
  | a :: l => congrArg (a * ·) (aggregate_mul_eq_prodL l)

/-- A power is the aggregate of n copies. -/
theorem aggregate_replicate_eq_wpow (k a : R) : ∀ n : Nat, (chain k (List.replicate n a)).aggregate = wpow k a n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, aggregate_cons, aggregate_replicate_eq_wpow k a n, circK_wpow_eq_wpow_circK]; rfl

/-- **The slope of an aggregate is the product of the slopes**: 1 + k·(x₁ ∘ₖ … ∘ₖ xₙ) = (1 + k·x₁)⋯(1 + k·xₙ). -/
theorem slope_of_circK_aggregate_equal_product_of_slopes (k : R) : ∀ l : List R, 1 + k * (chain k l).aggregate = prodL (l.map fun x => 1 + k * x)
  | [] => by rw [aggregate_nil, Semiring.mul_zero, Semiring.add_zero]; rfl
  | a :: l => by rw [aggregate_cons, slope_of_circK_equal_product_of_slopes, slope_of_circK_aggregate_equal_product_of_slopes k l]; rfl

/-- The whole is the first part ◯ the second part. -/
theorem foldCirc_append (S T : List R) :
    foldCirc (S ++ T) = circ (foldCirc S) (foldCirc T) := by
  simp only [← aggregate_one_eq_foldCirc, ← circK_one]
  exact foldr_append_of_assoc (circK 1) 0 (circK_assoc 1) (zero_circK 1) S T

/-- The slope of an aggregate on dial 1 is the product of the slopes: 1 + (x₁ ◯ … ◯ xₙ) = (1 + x₁)⋯(1 + xₙ). -/
theorem slope_of_circ_aggregate_equal_product_of_slopes (l : List R) : 1 + foldCirc l = prodL (l.map (fun x => 1 + x)) := by
  have s := slope_of_circK_aggregate_equal_product_of_slopes 1 l
  simp only [Semiring.one_mul, aggregate_one_eq_foldCirc] at s; exact s

/-- All sub-lists: the corners of the cube. -/
def groups {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => groups l ++ (groups l).map (fun g => a :: g)

/-- Renaming the axes renames the corners: the sub-lists of a mapped list are the mapped sub-lists. -/
theorem groups_map {α β : Type} (f : α → β) (l : List α) :
    groups (l.map f) = (groups l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map, groups, ih, List.map_append, List.map_map]; rfl

theorem sumL_append (l m : List R) : sumL (l ++ m) = sumL l + sumL m := by
  simp only [← aggregate_zero_eq_sumL, ← circK_weight_zero]
  exact foldr_append_of_assoc (circK 0) 0 (circK_assoc 0) (zero_circK 0) l m

theorem sumL_map_cons (a : R) (gs : List (List R)) :
    sumL ((gs.map (fun g => a :: g)).map prodL) = a * sumL (gs.map prodL) := by
  induction gs with
  | nil => simp only [List.map, sumL]; rw [Semiring.mul_zero]
  | cons g gs ih => simp only [List.map, sumL, prodL] at ih ⊢; rw [ih, Semiring.left_distrib]

/-- The corner expansion: 1 + (x₁ ◯ … ◯ xₙ) is the sum over every corner of
    the cube (every sub-list) of the product of its entries. -/
theorem one_add_foldCirc_eq_corners (l : List R) :
    1 + foldCirc l = sumL ((groups l).map prodL) := by
  induction l with
  | nil => simp only [foldCirc, groups, List.map, prodL, sumL]
  | cons a l ih =>
    simp only [foldCirc, groups, List.map_append]
    rw [sumL_append, sumL_map_cons, ← ih, slope_of_circ_equal_product_of_slopes, Semiring.right_distrib, Semiring.one_mul]

end Semiring

/-! ## 2. Where order doesn't matter: numbers that commute -/

section CommSemiring
variable {R : Type} [CommSemiring R]

theorem circ_comm (a b : R) : circ a b = circ b a := composeWithCrossTerm_comm (CommSemiring.mul_comm a b)

/-- For numbers that commute the dial can stand in front: a ◯[k] b = a + b + k·a·b. -/
theorem circK_eq_add_add_mul (k a b : R) : circK k a b = a + b + k * a * b := by
  unfold circK; constructive_ring

/-- **Order doesn't matter** on any dial k: a composed with b is b composed with a. -/
theorem circK_comm (k a b : R) : circK k a b = circK k b a :=
  composeWithCrossTerm_comm (cross := fun a b => a * k * b) (by constructive_ring)

/-- Every dial ignores order, in the form that core Lean's tactics and the moves for any operation ask for. -/
instance (k : R) : Std.Commutative (circK k) := ⟨circK_comm k⟩

/-- **Two compositions composed pair up either way**: (a ◯ b) ◯ (c ◯ d) = (a ◯ c) ◯ (b ◯ d) on dial k.
    Standard terms: interchange (algebra); Mathlib `mul_mul_mul_comm`. -/
theorem circK_circK_circK_comm (k a b c d : R) :
    circK k (circK k a b) (circK k c d) = circK k (circK k a c) (circK k b d) := by
  rw [circK_assoc, ← circK_assoc k b, circK_comm k b c, circK_assoc k c, ← circK_assoc]

theorem pw_mul_base (x y : R) (n : Nat) : pw (x * y) n = pw x n * pw y n := by
  induction n with
  | zero => simp only [pw]; constructive_ring
  | succ n ih => rw [pw, pw, pw, ih]; constructive_ring

/-- Order never matters: any reshuffle gives the same aggregate. -/
theorem foldCirc_perm {l l' : List R} (h : List.Perm l l') : foldCirc l = foldCirc l' := by
  rw [← aggregate_one_eq_foldCirc, ← aggregate_one_eq_foldCirc]
  exact foldr_eq_of_perm (circK 1) 0 (circK_assoc 1) (circK_comm 1) h

end CommSemiring

/-! ## 3. Laws that need minus (commutative rings) -/

section Ring
variable {R : Type} [CommRing R]

/-- The wall: −1 absorbs everything combined with it by the circle operation. -/
theorem neg_one_absorbs (b : R) : circ (-1) b = -1 := by
  unfold circ; constructive_ring

/-- The power in closed form: a^(◯n) = (1 + a)^n − 1. -/
theorem mpow_eq (a : R) (n : Nat) : mpow a n = (1 + a) ^ n - 1 := by
  rw [← slope_of_circ_power_equal_power_of_slope a n]; constructive_ring

/-- k = −1 is "at least one of two independent events". -/
theorem circK_either (a b : R) : circK (-1) a b = 1 - (1 - a) * (1 - b) := by
  unfold circK; constructive_ring

/-- k = −1 is circle-operation mirrored: a ◯[−1] b = −((−a) ◯ (−b)). -/
theorem circK_neg_one_mirror (a b : R) : circK (-1) a b = -(circ (-a) (-b)) := by
  unfold circK circ; constructive_ring

/-- Flipping both signs flips the weight. -/
theorem circK_flip (k a b : R) : circK k (-a) (-b) = -(circK (-k) a b) := by
  unfold circK; constructive_ring

/-- Composing two excesses: x − 1 and y − 1 compose to x·y − 1. The lift read from the slopes: x and y are the slopes,
    x − 1 and y − 1 the elements that carry them (K − 1 for a binding constant, Z − 1 for a partition function). -/
theorem circ_sub_one (x y : R) : circ (x - 1) (y - 1) = x * y - 1 := by
  have e (z : R) : 1 + (z - 1) = z := by constructive_ring
  calc circ (x - 1) (y - 1) = 1 + circ (x - 1) (y - 1) - 1 := by constructive_ring
    _ = x * y - 1 := by rw [slope_of_circ_equal_product_of_slopes, e, e]

/-- **Two elements with the same slope are the same**, on any dial k that can be divided by (j is its reciprocal).
    Plain words: on such a dial a number can be read back off its steepness.
    Formal: j·k = 1 and 1 + k·a = 1 + k·b give a = b. Settings: dial 1 (j = 1), dial −1 (j = −1), any k ≠ 0 in a field
    (j = k⁻¹). On dial 0 every slope is 1, so it fails there. -/
theorem eq_of_slope_eq {k j a b : R} (hj : j * k = 1) (h : 1 + k * a = 1 + k * b) : a = b := by
  have e := (AddCommGroup.add_right_inj 1 (k * a) (k * b)).mp h
  rw [← Semiring.one_mul a, ← Semiring.one_mul b, ← hj, Semiring.mul_assoc, Semiring.mul_assoc, e]

/-- **Reading a composition off its slope**: if 1 + k·z = (1 + k·a)(1 + k·b) then z = a ◯[k] b, on any dial that can be
    divided by. The lift read backwards. -/
theorem eq_circK_of_slope_eq_mul {k j a b z : R} (hj : j * k = 1) (h : 1 + k * z = (1 + k * a) * (1 + k * b)) :
    z = circK k a b := eq_of_slope_eq hj (h.trans (slope_of_circK_equal_product_of_slopes k a b).symm)

/-- Reading an element off its slope: if 1 + z = (1 + a)(1 + b) then z = a ◯ b. -/
theorem eq_circ_of_one_add_eq_mul {a b z : R} (h : 1 + z = (1 + a) * (1 + b)) : z = circ a b := by
  rw [← slope_of_circ_equal_product_of_slopes] at h; exact (AddCommGroup.add_right_inj 1 z (circ a b)).mp h

/-- The lift on dial −d, written with minus signs: 1 − d·(a ◯[−d] b) = (1 − d·a)(1 − d·b). -/
theorem one_sub_mul_circK_neg (d a b : R) : 1 - d * circK (-d) a b = (1 - d * a) * (1 - d * b) := by
  have e (z : R) : 1 - d * z = 1 + -d * z := by constructive_ring
  rw [e, e, e, slope_of_circK_equal_product_of_slopes]

/-- On dial −1 the complements multiply: 1 − (a ◯[−1] b) = (1 − a)(1 − b), the chance that neither event happens. -/
theorem one_sub_circK_neg_one (a b : R) : 1 - circK (-1) a b = (1 - a) * (1 - b) := by
  rw [circK_either]; constructive_ring

/-- On dial −1 two complements compose to the complement of the product: (1 − x) ◯[−1] (1 − y) = 1 − x·y. -/
theorem circK_neg_one_one_sub (x y : R) : circK (-1) (1 - x) (1 - y) = 1 - x * y := by
  have e (z : R) : 1 - (1 - z) = z := by constructive_ring
  rw [circK_either, e, e]

/-- −2 undoes itself: its slope is −1, and (−1)(−1) = 1. -/
theorem neg_two_circ_neg_two : circ (-2 : R) (-2) = 0 := by
  have e : (-2 : R) = -1 - 1 := by constructive_ring
  rw [e, circ_sub_one]; constructive_ring

/-- The weighted power at k = −1: n independent chances, 1 − (1 − a)^n. -/
theorem wpow_neg_one (a : R) (n : Nat) : wpow (-1) a n = 1 - (1 - a) ^ n := by
  have e : (1 - a) = 1 + -1 * a := by constructive_ring
  rw [e, ← slope_of_circK_power_equal_power_of_slope (-1) a n]; constructive_ring

end Ring

/-! ## 4. The way back needs division (fields) -/

section Field
variable {K : Type} [Field K]

/-- The circle inverse: −u/(1 + u). -/
def circInv (u : K) : K := -u / (1 + u)

/-- Everywhere but the wall there is an exact way back. -/
theorem circ_circInv (u : K) (h : 1 + u ≠ 0) : circ u (circInv u) = 0 := by
  unfold circ circInv; simp only [Field.div_eq_mul_inv]
  have e : u + -u * (1 + u)⁻¹ + u * (-u * (1 + u)⁻¹) = u - u * ((1 + u) * (1 + u)⁻¹) := by constructive_ring
  rw [e, Field.mul_inv_cancel h]; constructive_ring

theorem circInv_circ (u : K) (h : 1 + u ≠ 0) : circ (circInv u) u = 0 := by
  rw [circ_comm]; exact circ_circInv u h

/-- **The way back is the only one**: off the wall, a ◯ b = 0 exactly when b is the way back of a. -/
theorem circ_eq_zero_iff_eq_circInv {a b : K} (h : 1 + a ≠ 0) : circ a b = 0 ↔ b = circInv a :=
  ⟨fun undoes => (inverse_in_front_equal_inverse_behind (circ_zero _) (zero_circ b) (circ_assoc _ a b) (circInv_circ a h) undoes).symm,
    fun same => same ▸ circ_circInv a h⟩

/-- Under the lift the inverse is the ordinary reciprocal. -/
theorem inv_one_add (u : K) (h : 1 + u ≠ 0) : (1 + u)⁻¹ = 1 + circInv u := by
  unfold circInv; simp only [Field.div_eq_mul_inv]
  have e : 1 + -u * (1 + u)⁻¹ = 1 + (1 + u)⁻¹ - (1 + u) * (1 + u)⁻¹ := by constructive_ring
  rw [e, Field.mul_inv_cancel h]; constructive_ring

/-- At the wall there is none: nothing combines by the circle operation with −1 to give 0. -/
theorem no_circInv_at_wall (v : K) : circ (-1) v ≠ 0 := by
  unfold circ; intro h
  have h' : (-1 : K) = 0 := by rw [← h]; constructive_ring
  exact Field.zero_ne_one (by rw [show (1 : K) = -(-1) by constructive_ring, h']; constructive_ring)

/-- Circle-operation subtraction: a ⊟ b = (a − b)/(1 + b). -/
def msub (a b : K) : K := (a - b) / (1 + b)

/-- Subtraction undoes the circle operation (Fisher's rule for real rates). -/
theorem msub_circ (a b : K) (h : 1 + b ≠ 0) : circ (msub a b) b = a := by
  unfold circ msub; simp only [Field.div_eq_mul_inv]
  have e : (a - b) * (1 + b)⁻¹ + b + (a - b) * (1 + b)⁻¹ * b = (a - b) * ((1 + b) * (1 + b)⁻¹) + b := by
    constructive_ring
  rw [e, Field.mul_inv_cancel h]; constructive_ring

/-- **Dividing by the slope moves a composition to the opposite dial**: with x′ = x/(1 + k·x),
    (x ◯[k] y)′ = x′ ◯[−k] y′. The way back is the same formula on dial −k.
    Settings: k = −1 turns chances into odds (`circK_neg_one_div_one_sub`); k = 1 turns odds into chances. -/
theorem circK_div_slope (k x y : K) (hx : 1 + k * x ≠ 0) (hy : 1 + k * y ≠ 0) :
    circK k x y / (1 + k * circK k x y) = circK (-k) (x / (1 + k * x)) (y / (1 + k * y)) := by
  rw [slope_of_circK_equal_product_of_slopes]; unfold circK; constructive_field

/-- Odds of an "or" of independent events: with odds p/(1 − p), the odds of p ◯[−1] q are the odds of p ◯ the odds of q. -/
theorem circK_neg_one_div_one_sub (p q : K) (hp : 1 - p ≠ 0) (hq : 1 - q ≠ 0) :
    circK (-1) p q / (1 - circK (-1) p q) = circ (p / (1 - p)) (q / (1 - q)) := by
  have e (z : K) : 1 - z = 1 + -1 * z := by constructive_ring
  rw [e] at hp hq
  rw [e, e p, e q, circK_div_slope _ _ _ hp hq, ← circK_one]; congr 1; constructive_ring

/-- The weighted wall: −1/k absorbs everything under ◯[k]. -/
theorem circK_wall (k a : K) (hk : k ≠ 0) : circK k a (-1 / k) = -1 / k := by
  unfold circK; simp only [Field.div_eq_mul_inv]
  have e : a + -1 * k⁻¹ + a * k * (-1 * k⁻¹) = a - a * (k * k⁻¹) + -1 * k⁻¹ := by constructive_ring
  rw [e, Field.mul_inv_cancel hk]; constructive_ring

end Field

end CircleOp
