/-
  FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves: a proof language made of the theory's own moves (tree 9.2.5)
  ===========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib, no `sorry`).

  Brennan, Dec 9, 2026: "Every function we do, I'd like to be if possible, I'd like it to be a step that is kind of
  part of the theory." This file is that vocabulary. A proof written in it is a chain of moves, and every move is
  one of the operation's own steps, read on the line y = m·x + b of page 0.7:

    view as affine map  an element a becomes the line y = (1 + k·a)·x + a      `view_as_affine_map` (was lift)
    compose   composing elements is composing their lines                 `view_as_affine_map_compose`
    intercept a line's intercept gives the element back (no longer a move)  `view_as_affine_map_intercept`, `yield_equal_numbers_by_equal_affine_maps`
    slope     a line's slope; slopes multiply (was stretch)            `yield_slope_of_composition_equal_product_of_slopes`
    regroup   brackets don't matter (lines compose as maps)               `regroup`
    swap      order doesn't matter on one dial                            `swap`, `swap_middle`
    collapse  0 is the line y = x, which does nothing                     `view_as_affine_map_zero`, `collapse_left`
    squash    a' undoes a when their lines compose to y = x               `circK_eq_zero_iff_view_as_affine_map_comp_eq_id` (was `undoes_iff`)
    climb     n copies of a is the line of a applied n times              `yield_affine_map_of_composition_power_equal_iterated_affine_map`
    flatten   climbs add: heights on the helix add                        `flatten`
    carry     push the lift through a whole chain at once                 `carry` (tactic)
    apply     a ∘ b is a's line evaluated at b                            `compose_intercept`, `compose_apply`
    absorb    a flat line (slope 0) swallows whatever comes in            `yield_composition_with_absorbing_element_equal_absorbing_element`
    solve     a tilted line (slope ≠ 0) reaches every value               `solve`
    shrink    the undoing line has the reciprocal slope                    `shrink_undo`

  The names follow the proof gallery's moves (9.2.2) where it had one: lift, regroup, swap, collapse, squash,
  flatten. Axiom 6's turn (composing with one fixed value) is composition on the right, a right translation; the
  move turn was dropped (Brennan's move review, Dec 14, 2026: "Drop turn"). Climb is the gallery's "extrude" for powers, renamed for the helix picture.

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

/-- **view as affine map** (was lift; renamed Dec 13, 2026, Brennan: "Use view as affine map").
    Plain words: look at a number as a straight line instead, the line that composing with that number draws. Nothing is
    lost, because the line still holds the number as its intercept, so composing numbers becomes composing lines.
    Formal: on dial k, a ↦ the affine map y = (1 + k·a)·x + a; slope 1 + k·a, intercept a. It is injective on every dial,
    dial 0 included, and turns the composition into composition of maps (`view_as_affine_map_compose`).
    Example: on dial 1, the number 2 is the line y = 3x + 2.
    Standard terms: affine map (mathematics; Mathlib `AffineMap`); affine transform (graphics, CSS `matrix`, Three.js `Matrix3`); gain and offset, y = mx + b (engineering calibration).
    Was: view as line (naming pass, Dec 14, 2026: "All of them"). -/
def view_as_affine_map (k a : R) : Aff R := lawMap k a

/-! ## 2. The moves -/

/-- A line viewed from a number keeps the number as its intercept, on every dial, dial 0 included. A plain lemma, not a
    move: read was dropped as a move on Dec 13, 2026 (Brennan: "This one seems the same as a simple evaluate"; "Drop
    read"); the intercept is the line evaluated at 0. -/
theorem view_as_affine_map_intercept (k a : R) : (view_as_affine_map k a).b = a := rfl

/-- The slope (the `Aff.slope` field, was stretch) of a number viewed as an affine map is the classic lift 1 + k·a.
    A plain lemma about the field, not a move: it became a field on Dec 14, 2026 (Brennan: "Make it a field") and was
    renamed slope in the naming pass the same day ("All of them"). -/
theorem slope_view_as_affine_map (k a : R) : (view_as_affine_map k a).slope = 1 + k * a := rfl

/-- **compose**: composing elements is composing their lines.
    Composing every value with one fixed value c on the right, v ↦ v ∘ₖ c, is a right translation: axiom 6's turn
    at a cell (was the move turn, with `view_as_affine_map_turn` this fact and `turn_turn` the regroup, dropped in Brennan's
    move review, Dec 14, 2026: "Drop turn").
Mathlib: `AffineMap`; composition is the `Monoid` on `P →ᵃ[k] P`; right translation is `(· * c)` on `Weighted k`. -/
theorem view_as_affine_map_compose (k a b : R) : view_as_affine_map k (circK k a b) = view_as_affine_map k a ⊚ view_as_affine_map k b :=
  (lawMap_comp_circK k a b).symm

/-- **yield slope of composition equal product of slopes** (merges stretch_comp and stretch_compose, Brennan's
    move review, Dec 14, 2026: "Merge them").
    Plain words: Compose two lines and the steepness of the result is the product of their steepnesses.
    Formal: (f ⊚ g).slope = f.slope · g.slope, for lines f, g (it reads the `Aff.slope` field).
    Settings: lines (this form, was `stretch_comp`); numbers, 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b)
    (`yield_slope_of_composition_equal_product_of_slopes_of_numbers`, was `stretch_compose`). Familiar names:
    the slope is multiplicative; the weighted lift x ↦ 1 + k·x is a monoid map.
    Mathlib: `AffineMap.linear_comp` (ours: `AffineMap.linear` is the slope), `map_mul`.
    Standard terms: slopes multiply under composition, the chain rule for lines (mathematics; Mathlib `AffineMap.linear`); scales multiply (graphics); gains multiply in series (engineering); magnifications multiply (optics).
    Was: yield stretch of composition equal product of stretches (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_slope_of_composition_equal_product_of_slopes (f g : Aff R) :
    (f ⊚ g).slope = f.slope * g.slope := rfl

/-- **collapse**: the element 0 is the line y = x. -/
theorem view_as_affine_map_zero (k : R) : view_as_affine_map k 0 = Aff.id := lawMap_zero k

/-- Not an RCL move: the move collapse was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_one`, `one_mul`; `AffineMap.id_comp`. -/
theorem collapse_left (f : Aff R) : Aff.id ⊚ f = f := Aff.id_comp f
theorem collapse_right (f : Aff R) : f ⊚ Aff.id = f := Aff.comp_id f

/-- **regroup**: lines compose as maps, so brackets don't matter.
    Not an RCL move: the move regroup was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`; `AffineMap.comp_assoc`. -/
theorem regroup (f g h : Aff R) : (f ⊚ g) ⊚ h = f ⊚ (g ⊚ h) := Aff.comp_assoc f g h

/-- Same-dial setting of *yield commutator equal translation by cross product* (was **swap**): on
    one dial the cross product is 0, so the shift is nothing and order doesn't matter.
    Plain words: On one dial, composing two numbers gives the same answer in either order.
    Formal: view_as_affine_map k a ⊚ view_as_affine_map k b = view_as_affine_map k b ⊚ view_as_affine_map k a (the merged move with shift 0;
    familiar name: commutativity on one dial). Proved here first, on the dial; the general move is on page 9.2.5.1.
    Mathlib: `mul_comm` on `Weighted k` (affine maps in general don't commute).
    Was: swap. -/
theorem yield_commutator_equal_translation_by_cross_product_same_dial (k a b : R) : view_as_affine_map k a ⊚ view_as_affine_map k b = view_as_affine_map k b ⊚ view_as_affine_map k a := lawMap_comm k a b

/-- **swap** in the middle of four (regroup, swap, regroup).
    Not an RCL move: the move swap_middle was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_mul_mul_comm`. -/
theorem swap_middle (k a b c d : R) :
    (view_as_affine_map k a ⊚ view_as_affine_map k b) ⊚ (view_as_affine_map k c ⊚ view_as_affine_map k d) = (view_as_affine_map k a ⊚ view_as_affine_map k c) ⊚ (view_as_affine_map k b ⊚ view_as_affine_map k d) := by
  rw [regroup, ← regroup (view_as_affine_map k b), yield_commutator_equal_translation_by_cross_product_same_dial k b c, regroup, ← regroup]

/-- The method, **by lift**: two elements are equal when their lines are. No cancellation and no case on k.
    Plain words: Two numbers are equal when their lines are equal, so you can prove equality with lines instead.
    Formal: view_as_affine_map k a = view_as_affine_map k b → a = b, on every dial (k = 0 included).
Mathlib: `Function.Injective.eq_iff` (ours: the lift is injective on every dial).
    Was: by_lift (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: faithful representation (algebra; Mathlib `AffineMap.ext` for the maps themselves); comparing by canonical form (computer science).
    Was: yield equal numbers by equal lines (naming pass, Dec 14, 2026: "All of them").
-/
theorem yield_equal_numbers_by_equal_affine_maps {k a b : R} (h : view_as_affine_map k a = view_as_affine_map k b) : a = b := by
  rw [← view_as_affine_map_intercept k a, h, view_as_affine_map_intercept]

/-- The intercept of a composite line is the first line evaluated at the second's intercept (a plain lemma). -/
theorem compose_intercept (f g : Aff R) : (f ⊚ g).b = f.apply g.b := rfl

/-- **apply**: a ∘ b is a's line evaluated at b (the ruled picture of page 0.2.3), as lift, compose, read.
    Not an RCL move: the move apply was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: function application; `AffineMap` coercion. -/
theorem compose_apply (k a b : R) : circK k a b = (view_as_affine_map k a).apply b := by
  rw [← view_as_affine_map_intercept k (circK k a b), view_as_affine_map_compose, compose_intercept, view_as_affine_map_intercept]

/-- **yield composition with absorbing element equal absorbing element** (merges absorb and yield wall fixed,
    Brennan's move review, Dec 14, 2026: "Merge them").
    Plain words: The wall element, the one whose line is flat, swallows anything it is composed with, from either side.
    Formal: if (view_as_affine_map k w).slope = 0, i.e. 1 + k·w = 0, then circK k w b = w and circK k b w = w for every b.
    Settings: absorb is the first part (the wall on the left: a flat line sends everything to its intercept);
    wall fixed is the second part on a field, where w = −1/k and it reads (view_as_affine_map k a).apply (−1/k) = −1/k
    (`yield_composition_with_absorbing_element_equal_absorbing_element_at_wall`, page 9.2.5.1). Familiar names: an
    absorbing element (a zero of a semigroup); the fixed point of a line.
    Mathlib: `Function.const_comp`, `Function.IsFixedPt`, `IsLeftZero`/`zero_mul` style (generic; ours: the wall −1/k).
    Was: absorb and yield wall fixed. -/
theorem yield_composition_with_absorbing_element_equal_absorbing_element {k w : R}
    (h : (view_as_affine_map k w).slope = 0) (b : R) : circK k w b = w ∧ circK k b w = w := by
  have left : circK k w b = w := by
    rw [compose_apply, Aff.apply, show (view_as_affine_map k w).slope = 0 from h, Semiring.zero_mul,
      AddCommMonoid.zero_add]; rfl
  refine ⟨left, ?_⟩
  rw [show circK k b w = circK k w b from by unfold circK; grind]; exact left

/-- Numbers setting of *yield slope of composition equal product of slopes*: the classic weighted lift, as
    three moves (lift, compose, the lines setting).
    Plain words: The steepness of a composite of two numbers is the product of their two steepnesses.
    Formal: 1 + k·(a ∘ₖ b) = (1 + k·a)·(1 + k·b).
    Was: stretch_compose. -/
theorem yield_slope_of_composition_equal_product_of_slopes_of_numbers (k a b : R) :
    1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by
  rw [← slope_view_as_affine_map, view_as_affine_map_compose, yield_slope_of_composition_equal_product_of_slopes,
    slope_view_as_affine_map, slope_view_as_affine_map]

/-! ### The operation's own rules (grouping, either order, zero), as chains of moves -/

/-- Grouping: lift, compose, regroup, compose back, read.
    Not an RCL move: the move compose rules was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`, `mul_comm`, `mul_one` on `Weighted k`. -/
theorem compose_assoc (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by
  apply yield_equal_numbers_by_equal_affine_maps
  rw [view_as_affine_map_compose, view_as_affine_map_compose, regroup, view_as_affine_map_compose, view_as_affine_map_compose]

/-- Either order: lift, compose, swap, compose back, read.     Example (was the move no_twist, kept here as an example of regroup and swap, Brennan's move review, Dec 14, 2026:
    "Drop it"): stepping x by h and y by k, F(x∘h, y∘k) ∘ F(x, y) = F(x∘h, y) ∘ F(x, y∘k) on one dial, by regrouping
    and swapping only (`ac_rfl`, with the `Std.Associative` and `Std.Commutative` instances below).
  -/
theorem compose_comm (k a b : R) : circK k a b = circK k b a := by
  apply yield_equal_numbers_by_equal_affine_maps
  rw [view_as_affine_map_compose, yield_commutator_equal_translation_by_cross_product_same_dial, view_as_affine_map_compose]

/-- Zero does nothing: lift, compose, collapse, read. -/
theorem compose_zero (k a : R) : circK k a 0 = a := by
  apply yield_equal_numbers_by_equal_affine_maps
  rw [view_as_affine_map_compose, view_as_affine_map_zero, collapse_right]

/-! ### squash: undoing -/

/-- **squash**: a' undoes a exactly when their lines compose to y = x.
    Not an RCL move: the move is undo was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_eq_one_iff`. -/
theorem circK_eq_zero_iff_view_as_affine_map_comp_eq_id (k a a' : R) : circK k a a' = 0 ↔ view_as_affine_map k a ⊚ view_as_affine_map k a' = Aff.id := by
  constructor
  · intro h; rw [← view_as_affine_map_compose, h, view_as_affine_map_zero]
  · intro h; apply yield_equal_numbers_by_equal_affine_maps; rw [view_as_affine_map_compose, h, view_as_affine_map_zero]

/-- Old name of `circK_eq_zero_iff_view_as_affine_map_comp_eq_id`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem undoes_iff (k a a' : R) : circK k a a' = 0 ↔ view_as_affine_map k a ⊚ view_as_affine_map k a' = Aff.id := by
  intros; apply circK_eq_zero_iff_view_as_affine_map_comp_eq_id <;> assumption

/-! ### climb and flatten: the discrete helix -/

/-- A line applied n times. -/
def Aff.iter (f : Aff R) : Nat → Aff R
  | 0 => Aff.id
  | n + 1 => Aff.iter f n ⊚ f

/-- **climb**: n copies of a, composed, is the line of a applied n times.
    Plain words: Composing a number with itself n times is the same as applying its line n times.
    Formal: view_as_affine_map k (wpow k a n) = Aff.iter (view_as_affine_map k a) n.
Mathlib: `Monoid.npow` on `Weighted k`; `Function.iterate`.
    Was: climb (view_as_affine_map_climb) (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: iterate of a map (mathematics; Mathlib `Nat.iterate`, `f^[n]`, monoid `pow`); repeated application, a fold (computer science); repeated transform (graphics); linear recurrence, compound growth (engineering, finance).
    Was: yield line of composition power equal iterated line (naming pass, Dec 14, 2026: "All of them").
-/
theorem yield_affine_map_of_composition_power_equal_iterated_affine_map (k a : R) (n : Nat) : view_as_affine_map k (wpow k a n) = Aff.iter (view_as_affine_map k a) n := by
  induction n with
  | zero => exact view_as_affine_map_zero k
  | succ n ih => rw [wpow, view_as_affine_map_compose, ih, Aff.iter]

/-- Applying a line m + n times is m times and then n times. -/
theorem iter_add (f : Aff R) (m n : Nat) : Aff.iter f (m + n) = Aff.iter f m ⊚ Aff.iter f n := by
  induction n with
  | zero => rw [Nat.add_zero, Aff.iter, collapse_right]
  | succ n ih => rw [← Nat.add_assoc, Aff.iter, Aff.iter, ih, regroup]

/-- **flatten**: climbs add. Climbing m steps and then n steps is climbing m + n: heights on the helix add.
    Not an RCL move: the move flatten was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `pow_add`; `Function.iterate_add`. -/
theorem flatten (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by
  apply yield_equal_numbers_by_equal_affine_maps
  rw [yield_affine_map_of_composition_power_equal_iterated_affine_map, iter_add, view_as_affine_map_compose, yield_affine_map_of_composition_power_equal_iterated_affine_map, yield_affine_map_of_composition_power_equal_iterated_affine_map]

/-- A climb's slope is the slope to the n-th power (the classic `wpow_lift`, as climb then stretch).
    Not an RCL move: the move stretch_climb was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_pow`. -/
theorem stretch_climb (k a : R) (n : Nat) : (Aff.iter (view_as_affine_map k a) n).slope = (1 + k * a) ^ n := by
  induction n with
  | zero => exact (Semiring.pow_zero _).symm
  | succ n ih => rw [Aff.iter, yield_slope_of_composition_equal_product_of_slopes, ih, slope_view_as_affine_map, view_as_power_with_one_factor_split_off]

/-! ### shrink: how composition subtracts, and why the twist is gone

  Brennan, Dec 9, 2026, on the twist of page 0.2.3: "But what about composing with a negative k"; "Shrinkage is
  what we were referring to before". Composition never subtracts two lines, but it undoes: the line that undoes a
  has slope 1/(1 + k·a), a shrink when 1 + k·a > 1 (and on a negative dial every slope 1 − k·a is a shrink). So the
  operation's own difference is composing with a shrink. Measured that way, steps compose, and the twist
  t·h·k of 0.2.3 (measured with plus and minus) is gone: the mixed difference is the identity. The twist measures
  how far composing is from adding, which is k itself, not a missing move. -/

/-- **shrink**: the line that undoes a has the reciprocal slope: (1 + k·a)(1 + k·a') = 1.
    Not an RCL move: the move shrink was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_inv`, `Units.mul_inv`. -/
theorem shrink_undo {k a a' : R} (h : circK k a a' = 0) : (view_as_affine_map k a).slope * (view_as_affine_map k a').slope = 1 := by
  rw [slope_view_as_affine_map, slope_view_as_affine_map, ← yield_slope_of_composition_equal_product_of_slopes_of_numbers, h, Semiring.mul_zero, Semiring.add_zero]

instance (k : R) : Std.Associative (circK k) := ⟨compose_assoc k⟩
instance (k : R) : Std.Commutative (circK k) := ⟨compose_comm k⟩

end Semiring

/-! ## 3. Reading a dial: the one-line facts about a particular k -/

section Ring
variable {R : Type} [CommRing R]

/-- On dial −1 a slope reads 1 − a: the chance that an event doesn't happen. -/
theorem slope_view_as_affine_map_neg_one (a : R) : (view_as_affine_map (-1) a).slope = 1 - a := by
  rw [slope_view_as_affine_map]; grind

/-- …and reading the chance back: 1 minus the slope gives the element. -/
theorem unstretch_neg_one (a : R) : 1 - (view_as_affine_map (-1) a).slope = a := by
  rw [slope_view_as_affine_map_neg_one]; grind

/-- On dial −d a slope reads 1 − d·a: the squeeze factor of a lens of power a over a gap d (page 0.4.2). -/
theorem slope_view_as_affine_map_neg (d a : R) : (view_as_affine_map (-d) a).slope = 1 - d * a := by
  rw [slope_view_as_affine_map]; grind

end Ring

section Field
variable {K : Type} [Field K]

/-- **solve**: a tilted line (slope ≠ 0) reaches every value c, at x = (c − intercept)/slope. The line's one
    piece of field arithmetic, done once.
    Not an RCL move: the move solve was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `eq_div_iff`; `AffineEquiv`. -/
theorem solve (f : Aff K) (c : K) (h : f.slope ≠ 0) : f.apply ((c - f.b) / f.slope) = c := by
  simp only [Aff.apply] at *; grind

end Field

/-! ## 4. carry: the lift goes through a whole chain at once

  Added for Brennan's rule (Dec 9, 2026): "An[y] time the proof is longer, I think we might need to determine if
  we are missing something [in] our theory". The first version of inclusion–exclusion in moves was four lines
  against the original one-line `unfold circK; grind`, because it pushed the lift through one composition at a
  time and read each letter's slope by hand. What was missing is that the lift respects a whole chain at
  once: lift every element, compose every line, multiply every slope, in one move. `carry` is that move. It may
  take extra rules, such as a dial's reading of a slope. -/

/-- **view as composed affine maps** (tactic; was carry).
    Plain words: Push "view as affine map" through a whole chain at once: every number becomes its line, every composition becomes composing lines, every slope multiplies.
    Formal: a tactic: `simp only [view_as_affine_map_compose, yield_slope_of_composition_equal_product_of_slopes]`, with optional extra rewrite rules `view_as_composed_affine_maps [r₁, …]`.
    Example: `view_as_composed_affine_maps` closes `view_as_affine_map k (circK k a b) = view_as_affine_map k a ⊚ view_as_affine_map k b`.
    Settings: plain (this form); slopes, `view_as_composed_affine_maps slopes` (merged from by_slopes, Brennan's move
    review, Dec 14, 2026), which first reads each 1 + k·a as the slope `(view_as_affine_map k a).slope`, so a statement
    about slopes becomes one about products of slopes: `view_as_composed_affine_maps slopes` closes
    1 + k·(a ∘ₖ b) = (1 + k·a)·(1 + k·b). Familiar name: the weighted lift as a monoid map, pushed through a chain.
    Was: carry (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it),
    and by_slopes for the slopes setting.
    Standard terms: composition of affine maps (mathematics; Mathlib `AffineMap.comp`); transform composition, matrix multiply (graphics, Three.js `Matrix4.multiply`); function composition (computer science).
    Was: view as composed lines (naming pass, Dec 14, 2026: "All of them").
-/
syntax "view_as_composed_affine_maps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| view_as_composed_affine_maps) => `(tactic| simp only [Moves.view_as_affine_map_compose, Moves.yield_slope_of_composition_equal_product_of_slopes])
  | `(tactic| view_as_composed_affine_maps [$ls,*]) => `(tactic| simp only [Moves.view_as_affine_map_compose, Moves.yield_slope_of_composition_equal_product_of_slopes, $ls,*])

/-- Slopes setting of **view as composed affine maps** (was by_slopes): read each 1 + k·a as a line's slope, then push the
    lift through. -/
syntax "view_as_composed_affine_maps" &"slopes" : tactic
macro_rules
  | `(tactic| view_as_composed_affine_maps slopes) => `(tactic| simp only [← Moves.slope_view_as_affine_map,
      Moves.view_as_affine_map_compose, Moves.yield_slope_of_composition_equal_product_of_slopes])

/-! ## 5. One written form

  Brennan, Dec 9, 2026 (call): "Yes, 100%. I would love to have it have that worked out as part of our
  offering or product". The moves state their results in one form: an element is the operator `circK k a b`,
  a slope is `1 + k * a`. The lemmas below carry the `moves_norm` mark (declared in
  `Lean_9_2_5__MovesNorm`), and `view_as_composition_normal_form` rewrites a goal into that form. Files that keep a local copy
  of the operation add their own `moves_norm` bridge, so every copy lands on the same definition. -/

section NormalForm
variable {R : Type} [CommSemiring R]

/-- Rung one is dial 1: the old `circ` is written as `circK 1`. -/
@[moves_norm] theorem norm_circ (a b : R) : circ a b = circK 1 a b := (circK_one a b).symm

/-- The rung-one standalone copy (page 0.4.3) is the core `circ`, and so `circK 1`. -/
@[moves_norm] theorem norm_rungOne_circ (a b : R) : RungOne.circ a b = circK 1 a b :=
  (circK_one a b).symm

attribute [moves_norm] slope_view_as_affine_map view_as_affine_map_intercept

end NormalForm

section NormalFormField
variable {K : Type} [Field K]

/-- The dial copy in the standalone rung-one file is the core operator. -/
@[moves_norm] theorem norm_rungOne_circK (k a b : K) : RungOne.circK k a b = circK k a b := rfl

end NormalFormField

/-- **view_as_composition_normal_form**: rewrite a goal into the one written form (the `moves_norm` set), and nothing else.
    Plain words: Rewrite a goal into the one standard written form, and do nothing else.
    Formal: a tactic: `simp only [moves_norm]`, the simp set of the one written form.
    Was: moves_normalize (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: normal form, canonical form (term rewriting, computer science; Mathlib tactics `ring_nf`, `abel`).
    Was: view as canonical composition form (naming pass, Dec 14, 2026: "All of them").
-/
macro "view_as_composition_normal_form" : tactic => `(tactic| simp only [moves_norm])

end Moves
