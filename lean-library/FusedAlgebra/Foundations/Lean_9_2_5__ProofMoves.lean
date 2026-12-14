/-
  FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves: a proof language made of the theory's own moves (tree 9.2.5)
  ===========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib, no `sorry`).

  Brennan, Dec 9, 2026: "Every function we do, I'd like to be if possible, I'd like it to be a step that is kind of
  part of the theory." This file is that vocabulary. A proof written in it is a chain of moves, and every move is
  one of the operation's own steps, read on the line y = m·x + b of page 0.7:

    view as line  an element a becomes the line y = (1 + k·a)·x + a      `view_as_line` (was lift)
    compose   composing elements is composing their lines                 `view_as_line_compose`
    intercept a line's intercept gives the element back (no longer a move)  `view_as_line_intercept`, `yield_equal_numbers_by_equal_lines`
    stretch   a line's slope; slopes multiply                             `yield_stretch_of_composition_equal_product_of_stretches`
    regroup   brackets don't matter (lines compose as maps)               `regroup`
    swap      order doesn't matter on one dial                            `swap`, `swap_middle`
    collapse  0 is the line y = x, which does nothing                     `view_as_line_zero`, `collapse_left`
    squash    a' undoes a when their lines compose to y = x               `circK_eq_zero_iff_view_as_line_comp_eq_id` (was `undoes_iff`)
    turn      compose with one fixed value (axiom 6's turn)               `turn`, `view_as_line_turn`, `turn_turn`
    climb     n copies of a is the line of a applied n times              `yield_line_of_composition_power_equal_iterated_line`
    flatten   climbs add: heights on the helix add                        `flatten`
    carry     push the lift through a whole chain at once                 `carry` (tactic)
    apply     a ∘ b is a's line evaluated at b                            `compose_intercept`, `compose_apply`
    absorb    a flat line (slope 0) swallows whatever comes in            `yield_composition_with_absorbing_element_equal_absorbing_element`
    solve     a tilted line (slope ≠ 0) reaches every value               `solve`
    shrink    the undoing line has the reciprocal slope; no twist          `shrink_undo`, `no_twist`

  The names follow the proof gallery's moves (9.2.2) where it had one: lift, regroup, swap, collapse, squash,
  flatten. Turn is axiom 6's word; climb is the gallery's "extrude" for powers, renamed for the helix picture.

  The one place arithmetic is done is the line itself (section 1, on page 0.7's `Aff`): composing two lines is a
  ring computation, done once. Every proof above it is a chain of moves, with no `unfold circK; grind`.

  Why the line, and not the slope alone. The slope 1 + k·a is the classic lift, but at k = 0 every slope is 1 and
  the element is lost. The line keeps a as its intercept on every dial, so reading the intercept works on dial 0 too, and one
  proof covers the whole range of k with no case split (Brennan, Dec 9: "an elegant solution would just be one
  proof for the whole range"). Known math: the ax + b group, and the circle operation as multiplication in the
  unitization (Jacobson); see the page's Known vs new.

  What is not here: the helix lift as a logarithm and counting by the argument principle need real or complex
  logs, which core Lean doesn't have; the discrete half (climbs add) is `flatten`. See the page's "Moves that
  don't fit yet".
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_0_4_3__RungOneSemiring
import FusedAlgebra.Foundations.Lean_9_2_5__MovesNorm
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves

open CircleOp SlopeIntercept Lean.Grind

set_option linter.unusedSectionVars false

section Semiring
variable {R : Type} [CommSemiring R]

/-! ## 1. The line: the one place arithmetic is done -/

/-- Lines compose by `∘`: do `g` first, then `f`. -/
scoped infixr:90 " ⊚ " => Aff.comp

/-- **view as line** (was lift; renamed Dec 13, 2026, Brennan: "Use view as line").
    Plain words: look at a number as a straight line instead, the line that composing with that number draws. Nothing is
    lost, because the line still holds the number as its intercept, so composing numbers becomes composing lines.
    Formal: on dial k, a ↦ the affine map y = (1 + k·a)·x + a; slope 1 + k·a, intercept a. It is injective on every dial,
    dial 0 included, and turns the composition into composition of maps (`view_as_line_compose`).
    Example: on dial 1, the number 2 is the line y = 3x + 2. -/
def view_as_line (k a : R) : Aff R := lawMap k a

/-! ## 2. The moves -/

/-- A line viewed from a number keeps the number as its intercept, on every dial, dial 0 included. A plain lemma, not a
    move: read was dropped as a move on Dec 13, 2026 (Brennan: "This one seems the same as a simple evaluate"; "Drop
    read"); the intercept is the line evaluated at 0. -/
theorem view_as_line_intercept (k a : R) : (view_as_line k a).b = a := rfl

/-- The stretch (the `Aff.stretch` field, a line's slope) of a number viewed as a line is the classic lift 1 + k·a.
    A plain lemma about the field, not a move: stretch became a field on Dec 14, 2026 (Brennan: "Make it a field"). -/
theorem stretch_view_as_line (k a : R) : (view_as_line k a).stretch = 1 + k * a := rfl

/-- **compose**: composing elements is composing their lines.
Mathlib: `AffineMap`; composition is the `Monoid` on `P →ᵃ[k] P`. -/
theorem view_as_line_compose (k a b : R) : view_as_line k (circK k a b) = view_as_line k a ⊚ view_as_line k b :=
  (lawMap_comp_circK k a b).symm

/-- **yield stretch of composition equal product of stretches** (merges stretch_comp and stretch_compose, Brennan's
    move review, Dec 14, 2026: "Merge them").
    Plain words: Compose two lines and the steepness of the result is the product of their steepnesses.
    Formal: (f ⊚ g).stretch = f.stretch · g.stretch, for lines f, g (it reads the `Aff.stretch` field).
    Settings: lines (this form, was `stretch_comp`); numbers, 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b)
    (`yield_stretch_of_composition_equal_product_of_stretches_of_numbers`, was `stretch_compose`). Familiar names:
    the slope is multiplicative; the weighted lift x ↦ 1 + k·x is a monoid map.
    Mathlib: `AffineMap.linear_comp` (ours: `AffineMap.linear` is the slope), `map_mul`. -/
theorem yield_stretch_of_composition_equal_product_of_stretches (f g : Aff R) :
    (f ⊚ g).stretch = f.stretch * g.stretch := rfl

/-- **collapse**: the element 0 is the line y = x. -/
theorem view_as_line_zero (k : R) : view_as_line k 0 = Aff.id := lawMap_zero k

/-- Not an RCL move: the move collapse was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_one`, `one_mul`; `AffineMap.id_comp`. -/
theorem collapse_left (f : Aff R) : Aff.id ⊚ f = f := Aff.id_comp f
theorem collapse_right (f : Aff R) : f ⊚ Aff.id = f := Aff.comp_id f

/-- **regroup**: lines compose as maps, so brackets don't matter.
    Not an RCL move: the move regroup was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`; `AffineMap.comp_assoc`. -/
theorem regroup (f g h : Aff R) : (f ⊚ g) ⊚ h = f ⊚ (g ⊚ h) := Aff.comp_assoc f g h

/-- Same-dial setting of *yield composition equal reversed composition shifted by cross product* (was **swap**): on
    one dial the cross product is 0, so the shift is nothing and order doesn't matter.
    Plain words: On one dial, composing two numbers gives the same answer in either order.
    Formal: view_as_line k a ⊚ view_as_line k b = view_as_line k b ⊚ view_as_line k a (the merged move with shift 0;
    familiar name: commutativity on one dial). Proved here first, on the dial; the general move is on page 9.2.5.1.
    Mathlib: `mul_comm` on `Weighted k` (affine maps in general don't commute).
    Was: swap. -/
theorem yield_composition_equal_reversed_composition_shifted_by_cross_product_same_dial (k a b : R) : view_as_line k a ⊚ view_as_line k b = view_as_line k b ⊚ view_as_line k a := lawMap_comm k a b

/-- **swap** in the middle of four (regroup, swap, regroup).
    Not an RCL move: the move swap_middle was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_mul_mul_comm`. -/
theorem swap_middle (k a b c d : R) :
    (view_as_line k a ⊚ view_as_line k b) ⊚ (view_as_line k c ⊚ view_as_line k d) = (view_as_line k a ⊚ view_as_line k c) ⊚ (view_as_line k b ⊚ view_as_line k d) := by
  rw [regroup, ← regroup (view_as_line k b), yield_composition_equal_reversed_composition_shifted_by_cross_product_same_dial k b c, regroup, ← regroup]

/-- The method, **by lift**: two elements are equal when their lines are. No cancellation and no case on k.
    Plain words: Two numbers are equal when their lines are equal, so you can prove equality with lines instead.
    Formal: view_as_line k a = view_as_line k b → a = b, on every dial (k = 0 included).
Mathlib: `Function.Injective.eq_iff` (ours: the lift is injective on every dial).
    Was: by_lift (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_numbers_by_equal_lines {k a b : R} (h : view_as_line k a = view_as_line k b) : a = b := by
  rw [← view_as_line_intercept k a, h, view_as_line_intercept]

/-- The intercept of a composite line is the first line evaluated at the second's intercept (a plain lemma). -/
theorem compose_intercept (f g : Aff R) : (f ⊚ g).b = f.apply g.b := rfl

/-- **apply**: a ∘ b is a's line evaluated at b (the ruled picture of page 0.2.3), as lift, compose, read.
    Not an RCL move: the move apply was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: function application; `AffineMap` coercion. -/
theorem compose_apply (k a b : R) : circK k a b = (view_as_line k a).apply b := by
  rw [← view_as_line_intercept k (circK k a b), view_as_line_compose, compose_intercept, view_as_line_intercept]

/-- **yield composition with absorbing element equal absorbing element** (merges absorb and yield wall fixed,
    Brennan's move review, Dec 14, 2026: "Merge them").
    Plain words: The wall element, the one whose line is flat, swallows anything it is composed with, from either side.
    Formal: if (view_as_line k w).stretch = 0, i.e. 1 + k·w = 0, then circK k w b = w and circK k b w = w for every b.
    Settings: absorb is the first part (the wall on the left: a flat line sends everything to its intercept);
    wall fixed is the second part on a field, where w = −1/k and it reads (view_as_line k a).apply (−1/k) = −1/k
    (`yield_composition_with_absorbing_element_equal_absorbing_element_at_wall`, page 9.2.5.1). Familiar names: an
    absorbing element (a zero of a semigroup); the fixed point of a line.
    Mathlib: `Function.const_comp`, `Function.IsFixedPt`, `IsLeftZero`/`zero_mul` style (generic; ours: the wall −1/k).
    Was: absorb and yield wall fixed. -/
theorem yield_composition_with_absorbing_element_equal_absorbing_element {k w : R}
    (h : (view_as_line k w).stretch = 0) (b : R) : circK k w b = w ∧ circK k b w = w := by
  have left : circK k w b = w := by
    rw [compose_apply, Aff.apply, show (view_as_line k w).stretch = 0 from h, Semiring.zero_mul,
      AddCommMonoid.zero_add]; rfl
  refine ⟨left, ?_⟩
  rw [show circK k b w = circK k w b from by unfold circK; grind]; exact left

/-- Numbers setting of *yield stretch of composition equal product of stretches*: the classic weighted lift, as
    three moves (lift, compose, the lines setting).
    Plain words: The steepness of a composite of two numbers is the product of their two steepnesses.
    Formal: 1 + k·(a ∘ₖ b) = (1 + k·a)·(1 + k·b).
    Was: stretch_compose. -/
theorem yield_stretch_of_composition_equal_product_of_stretches_of_numbers (k a b : R) :
    1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by
  rw [← stretch_view_as_line, view_as_line_compose, yield_stretch_of_composition_equal_product_of_stretches,
    stretch_view_as_line, stretch_view_as_line]

/-! ### The operation's own rules (grouping, either order, zero), as chains of moves -/

/-- Grouping: lift, compose, regroup, compose back, read.
    Not an RCL move: the move compose rules was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`, `mul_comm`, `mul_one` on `Weighted k`. -/
theorem compose_assoc (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by
  apply yield_equal_numbers_by_equal_lines
  rw [view_as_line_compose, view_as_line_compose, regroup, view_as_line_compose, view_as_line_compose]

/-- Either order: lift, compose, swap, compose back, read. -/
theorem compose_comm (k a b : R) : circK k a b = circK k b a := by
  apply yield_equal_numbers_by_equal_lines
  rw [view_as_line_compose, yield_composition_equal_reversed_composition_shifted_by_cross_product_same_dial, view_as_line_compose]

/-- Zero does nothing: lift, compose, collapse, read. -/
theorem compose_zero (k a : R) : circK k a 0 = a := by
  apply yield_equal_numbers_by_equal_lines
  rw [view_as_line_compose, view_as_line_zero, collapse_right]

/-! ### squash: undoing -/

/-- **squash**: a' undoes a exactly when their lines compose to y = x.
    Not an RCL move: the move is undo was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_eq_one_iff`. -/
theorem circK_eq_zero_iff_view_as_line_comp_eq_id (k a a' : R) : circK k a a' = 0 ↔ view_as_line k a ⊚ view_as_line k a' = Aff.id := by
  constructor
  · intro h; rw [← view_as_line_compose, h, view_as_line_zero]
  · intro h; apply yield_equal_numbers_by_equal_lines; rw [view_as_line_compose, h, view_as_line_zero]

/-- Old name of `circK_eq_zero_iff_view_as_line_comp_eq_id`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem undoes_iff (k a a' : R) : circK k a a' = 0 ↔ view_as_line k a ⊚ view_as_line k a' = Aff.id := by
  intros; apply circK_eq_zero_iff_view_as_line_comp_eq_id <;> assumption

/-! ### turn: axiom 6's turn is composing with one fixed value -/

/-- **turn** v by the fixed value c (axiom 6: turns at a cell are multiplications by its values).
    Plain words: Move a value by composing it with a fixed value c, as turning by c.
    Formal: turn k c v = circK k v c (right composition by c on dial k).
Mathlib: right multiplication `(· * c)` on `Weighted k`. -/
def turn (k c v : R) : R := circK k v c

/-- A turn's line is the value's line followed by the fixed line. -/
theorem view_as_line_turn (k c v : R) : view_as_line k (turn k c v) = view_as_line k v ⊚ view_as_line k c := view_as_line_compose k v c

/-- Two turns in a row are one turn, by the composite value. -/
theorem turn_turn (k c d v : R) : turn k d (turn k c v) = turn k (circK k c d) v := by
  apply yield_equal_numbers_by_equal_lines
  rw [view_as_line_turn, view_as_line_turn, view_as_line_turn, view_as_line_compose, regroup]

/-- A turn stretches every slope by the same factor, its value's slope. -/
theorem stretch_turn (k c v : R) : (view_as_line k (turn k c v)).stretch = (1 + k * v) * (1 + k * c) := by
  rw [view_as_line_turn, yield_stretch_of_composition_equal_product_of_stretches, stretch_view_as_line, stretch_view_as_line]

/-! ### climb and flatten: the discrete helix -/

/-- A line applied n times. -/
def Aff.iter (f : Aff R) : Nat → Aff R
  | 0 => Aff.id
  | n + 1 => Aff.iter f n ⊚ f

/-- **climb**: n copies of a, composed, is the line of a applied n times.
    Plain words: Composing a number with itself n times is the same as applying its line n times.
    Formal: view_as_line k (wpow k a n) = Aff.iter (view_as_line k a) n.
Mathlib: `Monoid.npow` on `Weighted k`; `Function.iterate`.
    Was: climb (view_as_line_climb) (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_line_of_composition_power_equal_iterated_line (k a : R) (n : Nat) : view_as_line k (wpow k a n) = Aff.iter (view_as_line k a) n := by
  induction n with
  | zero => exact view_as_line_zero k
  | succ n ih => rw [wpow, view_as_line_compose, ih, Aff.iter]

/-- Applying a line m + n times is m times and then n times. -/
theorem iter_add (f : Aff R) (m n : Nat) : Aff.iter f (m + n) = Aff.iter f m ⊚ Aff.iter f n := by
  induction n with
  | zero => rw [Nat.add_zero, Aff.iter, collapse_right]
  | succ n ih => rw [← Nat.add_assoc, Aff.iter, Aff.iter, ih, regroup]

/-- **flatten**: climbs add. Climbing m steps and then n steps is climbing m + n: heights on the helix add.
    Not an RCL move: the move flatten was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `pow_add`; `Function.iterate_add`. -/
theorem flatten (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by
  apply yield_equal_numbers_by_equal_lines
  rw [yield_line_of_composition_power_equal_iterated_line, iter_add, view_as_line_compose, yield_line_of_composition_power_equal_iterated_line, yield_line_of_composition_power_equal_iterated_line]

/-- A climb's slope is the slope to the n-th power (the classic `wpow_lift`, as climb then stretch).
    Not an RCL move: the move stretch_climb was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_pow`. -/
theorem stretch_climb (k a : R) (n : Nat) : (Aff.iter (view_as_line k a) n).stretch = (1 + k * a) ^ n := by
  induction n with
  | zero => exact (Semiring.pow_zero _).symm
  | succ n ih => rw [Aff.iter, yield_stretch_of_composition_equal_product_of_stretches, ih, stretch_view_as_line, view_as_power_with_one_factor_split_off]

/-! ### shrink: how composition subtracts, and why the twist is gone

  Brennan, Dec 9, 2026, on the twist of page 0.2.3: "But what about composing with a negative k"; "Shrinkage is
  what we were referring to before". Composition never subtracts two lines, but it undoes: the line that undoes a
  has slope 1/(1 + k·a), a shrink when 1 + k·a > 1 (and on a negative dial every slope 1 − k·a is a shrink). So the
  operation's own difference is composing with a shrink. Measured that way, steps compose, and the twist
  t·h·k of 0.2.3 (measured with plus and minus) is gone: the mixed difference is the identity. The twist measures
  how far composing is from adding, which is k itself, not a missing move. -/

/-- **shrink**: the line that undoes a has the reciprocal slope: (1 + k·a)(1 + k·a') = 1.
    Not an RCL move: the move shrink was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_inv`, `Units.mul_inv`. -/
theorem shrink_undo {k a a' : R} (h : circK k a a' = 0) : (view_as_line k a).stretch * (view_as_line k a').stretch = 1 := by
  rw [stretch_view_as_line, stretch_view_as_line, ← yield_stretch_of_composition_equal_product_of_stretches_of_numbers, h, Semiring.mul_zero, Semiring.add_zero]

instance (k : R) : Std.Associative (circK k) := ⟨compose_assoc k⟩
instance (k : R) : Std.Commutative (circK k) := ⟨compose_comm k⟩

/-- **no twist** in the operation's own steps: stepping x by h and y by k, the mixed difference taken by
    composing (shrinking to undo, here written without undoing as F(x∘h, y∘k) ∘ F(x, y) = F(x∘h, y) ∘ F(x, y∘k))
    is the identity. Only grouping and either order: regroup and swap.
    Plain words: Stepping two inputs and comparing the two orders of stepping leaves no twist: the result is the same.
    Formal: for the operation on dial t, F(x∘h, y∘k) ∘ F(x, y) = F(x∘h, y) ∘ F(x, y∘k), proved by regrouping and swapping only.
  -/
theorem no_twist (t x y h k : R) :
    circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
      = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := by
  ac_rfl

end Semiring

/-! ## 3. Reading a dial: the one-line facts about a particular k -/

section Ring
variable {R : Type} [CommRing R]

/-- On dial −1 a slope reads 1 − a: the chance that an event doesn't happen. -/
theorem stretch_view_as_line_neg_one (a : R) : (view_as_line (-1) a).stretch = 1 - a := by
  rw [stretch_view_as_line]; grind

/-- …and reading the chance back: 1 minus the slope gives the element. -/
theorem unstretch_neg_one (a : R) : 1 - (view_as_line (-1) a).stretch = a := by
  rw [stretch_view_as_line_neg_one]; grind

/-- On dial −d a slope reads 1 − d·a: the squeeze factor of a lens of power a over a gap d (page 0.4.2). -/
theorem stretch_view_as_line_neg (d a : R) : (view_as_line (-d) a).stretch = 1 - d * a := by
  rw [stretch_view_as_line]; grind

end Ring

section Field
variable {K : Type} [Field K]

/-- **solve**: a tilted line (slope ≠ 0) reaches every value c, at x = (c − intercept)/slope. The line's one
    piece of field arithmetic, done once.
    Not an RCL move: the move solve was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `eq_div_iff`; `AffineEquiv`. -/
theorem solve (f : Aff K) (c : K) (h : f.stretch ≠ 0) : f.apply ((c - f.b) / f.stretch) = c := by
  simp only [Aff.apply] at *; grind

end Field

/-! ## 4. carry: the lift goes through a whole chain at once

  Added for Brennan's rule (Dec 9, 2026): "An[y] time the proof is longer, I think we might need to determine if
  we are missing something [in] our theory". The first version of inclusion–exclusion in moves was four lines
  against the original one-line `unfold circK; grind`, because it pushed the lift through one composition at a
  time and read each letter's slope by hand. What was missing is that the lift respects a whole chain at
  once: lift every element, compose every line, multiply every slope, in one move. `carry` is that move. It may
  take extra rules, such as a dial's reading of a slope. -/

/-- **view as composed lines** (tactic; was carry).
    Plain words: Push "view as line" through a whole chain at once: every number becomes its line, every composition becomes composing lines, every slope multiplies.
    Formal: a tactic: `simp only [view_as_line_compose, yield_stretch_of_composition_equal_product_of_stretches]`, with optional extra rewrite rules `view_as_composed_lines [r₁, …]`.
    Example: `view_as_composed_lines` closes `view_as_line k (circK k a b) = view_as_line k a ⊚ view_as_line k b`.
    Settings: plain (this form); slopes, `view_as_composed_lines slopes` (merged from by_slopes, Brennan's move
    review, Dec 14, 2026), which first reads each 1 + k·a as the slope `(view_as_line k a).stretch`, so a statement
    about slopes becomes one about products of slopes: `view_as_composed_lines slopes` closes
    1 + k·(a ∘ₖ b) = (1 + k·a)·(1 + k·b). Familiar name: the weighted lift as a monoid map, pushed through a chain.
    Was: carry (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it),
    and by_slopes for the slopes setting.
  -/
syntax "view_as_composed_lines" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| view_as_composed_lines) => `(tactic| simp only [Moves.view_as_line_compose, Moves.yield_stretch_of_composition_equal_product_of_stretches])
  | `(tactic| view_as_composed_lines [$ls,*]) => `(tactic| simp only [Moves.view_as_line_compose, Moves.yield_stretch_of_composition_equal_product_of_stretches, $ls,*])

/-- Slopes setting of **view as composed lines** (was by_slopes): read each 1 + k·a as a line's slope, then push the
    lift through. -/
syntax "view_as_composed_lines" &"slopes" : tactic
macro_rules
  | `(tactic| view_as_composed_lines slopes) => `(tactic| simp only [← Moves.stretch_view_as_line,
      Moves.view_as_line_compose, Moves.view_as_line_turn, Moves.yield_stretch_of_composition_equal_product_of_stretches])

/-! ## 5. One written form

  Brennan, Dec 9, 2026 (call): "Yes, 100%. I would love to have it have that worked out as part of our
  offering or product". The moves state their results in one form: an element is the operator `circK k a b`,
  a slope is `1 + k * a`. The lemmas below carry the `moves_norm` mark (declared in
  `Lean_9_2_5__MovesNorm`), and `view_as_canonical_composition_form` rewrites a goal into that form. Files that keep a local copy
  of the operation add their own `moves_norm` bridge, so every copy lands on the same definition. -/

section NormalForm
variable {R : Type} [CommSemiring R]

/-- Rung one is dial 1: the old `circ` is written as `circK 1`. -/
@[moves_norm] theorem norm_circ (a b : R) : circ a b = circK 1 a b := (circK_one a b).symm

/-- The rung-one standalone copy (page 0.4.3) is the core `circ`, and so `circK 1`. -/
@[moves_norm] theorem norm_rungOne_circ (a b : R) : RungOne.circ a b = circK 1 a b :=
  (circK_one a b).symm

/-- A turn is the operator with the fixed value second. -/
@[moves_norm] theorem norm_turn (k c v : R) : turn k c v = circK k v c := rfl

attribute [moves_norm] stretch_view_as_line view_as_line_intercept

end NormalForm

section NormalFormField
variable {K : Type} [Field K]

/-- The dial copy in the standalone rung-one file is the core operator. -/
@[moves_norm] theorem norm_rungOne_circK (k a b : K) : RungOne.circK k a b = circK k a b := rfl

end NormalFormField

/-- **view_as_canonical_composition_form**: rewrite a goal into the one written form (the `moves_norm` set), and nothing else.
    Plain words: Rewrite a goal into the one standard written form, and do nothing else.
    Formal: a tactic: `simp only [moves_norm]`, the simp set of the one written form.
    Was: moves_normalize (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
macro "view_as_canonical_composition_form" : tactic => `(tactic| simp only [moves_norm])

end Moves
