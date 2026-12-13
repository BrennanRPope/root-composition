/-
  FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves: a proof language made of the theory's own moves (tree 9.2.5)
  ===========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md. Core Lean 4 only (no mathlib, no `sorry`).

  Brennan, Dec 9, 2026: "Every function we do, I'd like to be if possible, I'd like it to be a step that is kind of
  part of the theory." This file is that vocabulary. A proof written in it is a chain of moves, and every move is
  one of the operation's own steps, read on the line y = m·x + b of page 0.7:

    lift      an element a becomes the line y = (1 + k·a)·x + a          `lift`
    compose   composing elements is composing their lines                 `lift_compose`
    read      a line's intercept gives the element back                   `read_lift`, `by_lift`
    stretch   a line's slope; slopes multiply                             `stretch_compose`
    regroup   brackets don't matter (lines compose as maps)               `regroup`
    swap      order doesn't matter on one dial                            `swap`, `swap_middle`
    collapse  0 is the line y = x, which does nothing                     `lift_zero`, `collapse_left`
    squash    a' undoes a when their lines compose to y = x               `circK_eq_zero_iff_lift_comp_eq_id` (was `undoes_iff`)
    turn      compose with one fixed value (axiom 6's turn)               `turn`, `lift_turn`, `turn_turn`
    climb     n copies of a is the line of a applied n times              `lift_climb`
    flatten   climbs add: heights on the helix add                        `flatten`
    carry     push the lift through a whole chain at once                 `carry` (tactic)
    apply     a ∘ b is a's line evaluated at b                            `read_comp`, `compose_apply`
    absorb    a flat line (slope 0) swallows whatever comes in            `absorb`
    solve     a tilted line (slope ≠ 0) reaches every value               `solve`
    shrink    the undoing line has the reciprocal slope; no twist          `shrink_undo`, `no_twist`

  The names follow the proof gallery's moves (9.2.2) where it had one: lift, regroup, swap, collapse, squash,
  flatten. Turn is axiom 6's word; climb is the gallery's "extrude" for powers, renamed for the helix picture.

  The one place arithmetic is done is the line itself (section 1, on page 0.7's `Aff`): composing two lines is a
  ring computation, done once. Every proof above it is a chain of moves, with no `unfold circK; grind`.

  Why the line, and not the slope alone. The slope 1 + k·a is the classic lift, but at k = 0 every slope is 1 and
  the element is lost. The line keeps a as its intercept on every dial, so `read` works on dial 0 too, and one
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

/-- **lift**: the element a on dial k is the line y = (1 + k·a)·x + a. -/
def lift (k a : R) : Aff R := lawMap k a

/-- **read**: a line's intercept.
Mathlib: none of its own; an affine map read at 0 (field access). -/
def read (f : Aff R) : R := f.b

/-- **stretch**: a line's slope.
Mathlib: `AffineMap.linear` (the slope). -/
def stretch (f : Aff R) : R := f.m

/-! ## 2. The moves -/

/-- **read** undoes **lift**, on every dial, dial 0 included. -/
theorem read_lift (k a : R) : read (lift k a) = a := rfl

/-- **stretch** of a lifted element is the classic lift 1 + k·a. -/
theorem stretch_lift (k a : R) : stretch (lift k a) = 1 + k * a := rfl

/-- **compose**: composing elements is composing their lines.
Mathlib: `AffineMap`; composition is the `Monoid` on `P →ᵃ[k] P`. -/
theorem lift_compose (k a b : R) : lift k (circK k a b) = lift k a ⊚ lift k b :=
  (lawMap_comp_circK k a b).symm

/-- **stretch** multiplies: the slope of a composite line is the product of the slopes. -/
theorem stretch_comp (f g : Aff R) : stretch (f ⊚ g) = stretch f * stretch g := rfl

/-- **collapse**: the element 0 is the line y = x. -/
theorem lift_zero (k : R) : lift k 0 = Aff.id := lawMap_zero k

/-- Not an RCL move: the move collapse was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_one`, `one_mul`; `AffineMap.id_comp`. -/
theorem collapse_left (f : Aff R) : Aff.id ⊚ f = f := Aff.id_comp f
theorem collapse_right (f : Aff R) : f ⊚ Aff.id = f := Aff.comp_id f

/-- **regroup**: lines compose as maps, so brackets don't matter.
    Not an RCL move: the move regroup was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`; `AffineMap.comp_assoc`. -/
theorem regroup (f g h : Aff R) : (f ⊚ g) ⊚ h = f ⊚ (g ⊚ h) := Aff.comp_assoc f g h

/-- **swap**: on one dial, order doesn't matter.
Mathlib: `mul_comm` on `Weighted k` (affine maps in general don't commute). -/
theorem swap (k a b : R) : lift k a ⊚ lift k b = lift k b ⊚ lift k a := lawMap_comm k a b

/-- **swap** in the middle of four (regroup, swap, regroup).
    Not an RCL move: the move swap_middle was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_mul_mul_comm`. -/
theorem swap_middle (k a b c d : R) :
    (lift k a ⊚ lift k b) ⊚ (lift k c ⊚ lift k d) = (lift k a ⊚ lift k c) ⊚ (lift k b ⊚ lift k d) := by
  rw [regroup, ← regroup (lift k b), swap k b c, regroup, ← regroup]

/-- The method, **by lift**: two elements are equal when their lines are. No cancellation and no case on k.
Mathlib: `Function.Injective.eq_iff` (ours: the lift is injective on every dial). -/
theorem by_lift {k a b : R} (h : lift k a = lift k b) : a = b := by
  rw [← read_lift k a, h, read_lift]

/-- **apply**: the intercept of a composite line is the first line evaluated at the second's intercept. -/
theorem read_comp (f g : Aff R) : read (f ⊚ g) = f.apply (read g) := rfl

/-- **apply**: a ∘ b is a's line evaluated at b (the ruled picture of page 0.2.3), as lift, compose, read.
    Not an RCL move: the move apply was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: function application; `AffineMap` coercion. -/
theorem compose_apply (k a b : R) : circK k a b = (lift k a).apply b := by
  rw [← read_lift k (circK k a b), lift_compose, read_comp, read_lift]

/-- **absorb**: a flat line (slope 0, the wall) sends everything to its intercept, so composing after it
    changes nothing: apply, then the slope is 0.
Mathlib: `Function.const_comp` (ours: the wall −1/k). -/
theorem absorb {k a : R} (h : stretch (lift k a) = 0) (b : R) : circK k a b = a := by
  rw [compose_apply, Aff.apply, show (lift k a).m = 0 from h, Semiring.zero_mul, AddCommMonoid.zero_add]; rfl

/-- **stretch** of a composite of elements: the classic weighted lift, as three moves (lift, compose, stretch).
Mathlib: `map_mul`, once the slope is a monoid hom. -/
theorem stretch_compose (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by
  rw [← stretch_lift, lift_compose, stretch_comp, stretch_lift, stretch_lift]

/-! ### The operation's own rules (grouping, either order, zero), as chains of moves -/

/-- Grouping: lift, compose, regroup, compose back, read.
    Not an RCL move: the move compose rules was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_assoc`, `mul_comm`, `mul_one` on `Weighted k`. -/
theorem compose_assoc (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by
  apply by_lift
  rw [lift_compose, lift_compose, regroup, lift_compose, lift_compose]

/-- Either order: lift, compose, swap, compose back, read. -/
theorem compose_comm (k a b : R) : circK k a b = circK k b a := by
  apply by_lift
  rw [lift_compose, swap, lift_compose]

/-- Zero does nothing: lift, compose, collapse, read. -/
theorem compose_zero (k a : R) : circK k a 0 = a := by
  apply by_lift
  rw [lift_compose, lift_zero, collapse_right]

/-! ### squash: undoing -/

/-- **squash**: a' undoes a exactly when their lines compose to y = x.
    Not an RCL move: the move is undo was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `mul_eq_one_iff`. -/
theorem circK_eq_zero_iff_lift_comp_eq_id (k a a' : R) : circK k a a' = 0 ↔ lift k a ⊚ lift k a' = Aff.id := by
  constructor
  · intro h; rw [← lift_compose, h, lift_zero]
  · intro h; apply by_lift; rw [lift_compose, h, lift_zero]

/-- Old name of `circK_eq_zero_iff_lift_comp_eq_id`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem undoes_iff (k a a' : R) : circK k a a' = 0 ↔ lift k a ⊚ lift k a' = Aff.id := by
  intros; apply circK_eq_zero_iff_lift_comp_eq_id <;> assumption

/-! ### turn: axiom 6's turn is composing with one fixed value -/

/-- **turn** v by the fixed value c (axiom 6: turns at a cell are multiplications by its values).
Mathlib: right multiplication `(· * c)` on `Weighted k`. -/
def turn (k c v : R) : R := circK k v c

/-- A turn's line is the value's line followed by the fixed line. -/
theorem lift_turn (k c v : R) : lift k (turn k c v) = lift k v ⊚ lift k c := lift_compose k v c

/-- Two turns in a row are one turn, by the composite value. -/
theorem turn_turn (k c d v : R) : turn k d (turn k c v) = turn k (circK k c d) v := by
  apply by_lift
  rw [lift_turn, lift_turn, lift_turn, lift_compose, regroup]

/-- A turn stretches every slope by the same factor, its value's slope. -/
theorem stretch_turn (k c v : R) : stretch (lift k (turn k c v)) = (1 + k * v) * (1 + k * c) := by
  rw [lift_turn, stretch_comp, stretch_lift, stretch_lift]

/-! ### climb and flatten: the discrete helix -/

/-- A line applied n times. -/
def Aff.iter (f : Aff R) : Nat → Aff R
  | 0 => Aff.id
  | n + 1 => Aff.iter f n ⊚ f

/-- **climb**: n copies of a, composed, is the line of a applied n times.
Mathlib: `Monoid.npow` on `Weighted k`; `Function.iterate`. -/
theorem lift_climb (k a : R) (n : Nat) : lift k (wpow k a n) = Aff.iter (lift k a) n := by
  induction n with
  | zero => exact lift_zero k
  | succ n ih => rw [wpow, lift_compose, ih, Aff.iter]

/-- Applying a line m + n times is m times and then n times. -/
theorem iter_add (f : Aff R) (m n : Nat) : Aff.iter f (m + n) = Aff.iter f m ⊚ Aff.iter f n := by
  induction n with
  | zero => rw [Nat.add_zero, Aff.iter, collapse_right]
  | succ n ih => rw [← Nat.add_assoc, Aff.iter, Aff.iter, ih, regroup]

/-- **flatten**: climbs add. Climbing m steps and then n steps is climbing m + n: heights on the helix add.
    Not an RCL move: the move flatten was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `pow_add`; `Function.iterate_add`. -/
theorem flatten (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by
  apply by_lift
  rw [lift_climb, iter_add, lift_compose, lift_climb, lift_climb]

/-- A climb's slope is the slope to the n-th power (the classic `wpow_lift`, as climb then stretch).
    Not an RCL move: the move stretch_climb was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_pow`. -/
theorem stretch_climb (k a : R) (n : Nat) : stretch (Aff.iter (lift k a) n) = (1 + k * a) ^ n := by
  induction n with
  | zero => exact (Semiring.pow_zero _).symm
  | succ n ih => rw [Aff.iter, stretch_comp, ih, stretch_lift, view_as_power_with_one_factor_split_off]

/-! ### shrink: how composition subtracts, and why the twist is gone

  Brennan, Dec 9, 2026, on the twist of page 0.2.3: "But what about composing with a negative k"; "Shrinkage is
  what we were referring to before". Composition never subtracts two lines, but it undoes: the line that undoes a
  has slope 1/(1 + k·a), a shrink when 1 + k·a > 1 (and on a negative dial every slope 1 − k·a is a shrink). So the
  operation's own difference is composing with a shrink. Measured that way, steps compose, and the twist
  t·h·k of 0.2.3 (measured with plus and minus) is gone: the mixed difference is the identity. The twist measures
  how far composing is from adding, which is k itself, not a missing move. -/

/-- **shrink**: the line that undoes a has the reciprocal slope: (1 + k·a)(1 + k·a') = 1.
    Not an RCL move: the move shrink was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `map_inv`, `Units.mul_inv`. -/
theorem shrink_undo {k a a' : R} (h : circK k a a' = 0) : stretch (lift k a) * stretch (lift k a') = 1 := by
  rw [stretch_lift, stretch_lift, ← stretch_compose, h, Semiring.mul_zero, Semiring.add_zero]

instance (k : R) : Std.Associative (circK k) := ⟨compose_assoc k⟩
instance (k : R) : Std.Commutative (circK k) := ⟨compose_comm k⟩

/-- **no twist** in the operation's own steps: stepping x by h and y by k, the mixed difference taken by
    composing (shrinking to undo, here written without undoing as F(x∘h, y∘k) ∘ F(x, y) = F(x∘h, y) ∘ F(x, y∘k))
    is the identity. Only grouping and either order: regroup and swap. -/
theorem no_twist (t x y h k : R) :
    circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
      = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := by
  ac_rfl

end Semiring

/-! ## 3. Reading a dial: the one-line facts about a particular k -/

section Ring
variable {R : Type} [CommRing R]

/-- On dial −1 a slope reads 1 − a: the chance that an event doesn't happen. -/
theorem stretch_lift_neg_one (a : R) : stretch (lift (-1) a) = 1 - a := by
  rw [stretch_lift]; grind

/-- …and reading the chance back: 1 minus the slope gives the element. -/
theorem unstretch_neg_one (a : R) : 1 - stretch (lift (-1) a) = a := by
  rw [stretch_lift_neg_one]; grind

/-- On dial −d a slope reads 1 − d·a: the squeeze factor of a lens of power a over a gap d (page 0.4.2). -/
theorem stretch_lift_neg (d a : R) : stretch (lift (-d) a) = 1 - d * a := by
  rw [stretch_lift]; grind

end Ring

section Field
variable {K : Type} [Field K]

/-- **solve**: a tilted line (slope ≠ 0) reaches every value c, at x = (c − intercept)/slope. The line's one
    piece of field arithmetic, done once.
    Not an RCL move: the move solve was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `eq_div_iff`; `AffineEquiv`. -/
theorem solve (f : Aff K) (c : K) (h : stretch f ≠ 0) : f.apply ((c - read f) / stretch f) = c := by
  simp only [Aff.apply, stretch, read] at *; grind

end Field

/-! ## 4. carry: the lift goes through a whole chain at once

  Added for Brennan's rule (Dec 9, 2026): "An[y] time the proof is longer, I think we might need to determine if
  we are missing something [in] our theory". The first version of inclusion–exclusion in moves was four lines
  against the original one-line `unfold circK; grind`, because it pushed the lift through one composition at a
  time and read each letter's slope by hand. What was missing is that the lift respects a whole chain at
  once: lift every element, compose every line, multiply every slope, in one move. `carry` is that move. It may
  take extra rules, such as a dial's reading of a slope. -/

syntax "carry" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| carry) => `(tactic| simp only [Moves.lift_compose, Moves.stretch_comp])
  | `(tactic| carry [$ls,*]) => `(tactic| simp only [Moves.lift_compose, Moves.stretch_comp, $ls,*])

/-! ## 5. One written form

  Brennan, Dec 9, 2026 (call): "Yes, 100%. I would love to have it have that worked out as part of our
  offering or product". The moves state their results in one form: an element is the operator `circK k a b`,
  a slope is `1 + k * a`. The lemmas below carry the `moves_norm` mark (declared in
  `Lean_9_2_5__MovesNorm`), and `moves_normalize` rewrites a goal into that form. Files that keep a local copy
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

attribute [moves_norm] stretch_lift read_lift

end NormalForm

section NormalFormField
variable {K : Type} [Field K]

/-- The dial copy in the standalone rung-one file is the core operator. -/
@[moves_norm] theorem norm_rungOne_circK (k a b : K) : RungOne.circK k a b = circK k a b := rfl

end NormalFormField

/-- **moves_normalize**: rewrite a goal into the one written form (the `moves_norm` set), and nothing else. -/
macro "moves_normalize" : tactic => `(tactic| simp only [moves_norm])

end Moves
