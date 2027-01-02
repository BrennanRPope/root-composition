# Proof moves: a curated vocabulary of named Lean lemmas, starting from the operation's own steps

**Tree [9.2.5-W](../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave

> **Names:** view as affine map (was lift), turn, climb and stretch are used here as proof moves; some also mean other things in the
> repo (4.4.20's turn and climb, 6.2.9.1's stretch of an error). [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md)
> says which meaning is in play.

## What this is

**Root Composition Language (RCL)** (working name, Dec 11, 2026; it may still change): a language written inside Lean, whose steps are the operation's own moves,
so a proof reads as a chain of compositions. It has two parts, an expression language and a proof language
([the three names](#the-three-names)). The aim is a set of operations that applies to almost all proofs, at
least in a hybrid way. Names
say what a move does: `is_` for a yes-or-no test, `yield_` for a move that changes no shape and hands back a proved
fact, and a plain verb for a move that changes the shape. Each move has a level, a use count and a place on the try
list (likely moves first).

**Start with the core.** The proof language rests on the expression language: page
[9.2.5.9](9_2_5_9__core/README.md) lists the expressions you can build, and the three moves on a chain (working names
regroup, carry and collapse) that the rest of the chain facts read. A chain keeps its links; its aggregate is the one
number they compose to. The full register
[below](#every-move-its-use-count-and-an-example-generated) is sorted the same way, into the core language, recipes, named
theorems and general tools.

The [showcase (9.2.5.2)](9_2_5_2__showcase/README.md) tests the language on known proofs;
some come out shorter and some longer, and a longer one is read as a sign that a move may be missing. The moves
borrowed from programming and graphics are on [9.2.5.1](9_2_5_1__borrowed-operations/README.md). Proof golf ([9.2.5.3](9_2_5_3__proof-golf/README.md)) plays famous proofs
in as few moves as it can, drawn on the helix: infinitely many primes is 3 lines and 4 moves. Before picking a proof
to rewrite, check the [proof index](../../../docs/PROOF-INDEX.md): every known theorem the repo proves, where, whether
it is in moves yet, and which are proved twice. Status: working; the
Lean is in `lean-library/FusedAlgebra/Foundations/Lean_9_2_5*`, and the parent branch is
[9 Tools, maps, reviews](../../../INDEX.md).

## The three names

*Dec 21, 2026.* One name used to cover both what is built and what is proved. Now each has its own.

```
Lean                                          the host language
└─ Root Composition Language (RCL)            the whole
   ├─ Root Composition expression language    what you build
   └─ Root Composition proof language         what you show
```

**One rule sorts everything: what does it hand back?**

- **An object: the expression language.** The operation and its dials, undo, cutting into slices and gluing back, lines
  and other structures with their fields, a statement still to be tested, and everything built from these, such as
  constructive reals, integrals and Gamma.
- **A proved fact: the proof language.** The moves that end in a proved equation, bound or answer, the lemmas under
  them, and the tactics, whose job is to produce such facts.

| Name | Hands back | Part |
|---|---|---|
| `circK`, `view_as_affine_map` | a number, a line | expression language |
| `restrict_to_cover`, `glue_pieces` | the pieces, the whole again | expression language |
| `Aff.slope` (a field) | a number | expression language |
| `view_as_affine_map_compose`, `view_as_scaled` | a proved equation | proof language |
| `yield_bound_by_unimodal_maximum` | a proved bound | proof language |
| `try_moves` (a tactic) | a finished proof | proof language |

Lean marks the same line itself: a `def` or a structure builds, a `theorem` shows.

- **Short forms.** "RCL" and "the language" mean the whole; the two parts are always spelled out.
- **Moves can use both.** The rule sorts Lean names, not rows of the move list. *Glue pieces*, for example, has a
  function that puts the pieces back (expression language) and a theorem that nothing was lost (proof language). So the
  move set and its versions belong to the whole.
- **Not the camera and query split.** [That one](#two-kinds-of-move-camera-and-query-draft) says what a move does to the
  view. `view_as_affine_map` and `view_as_scaled` both change the view; the first hands back a line, the second a proved
  equation.
- **Why these words.** All three are standard: a *host language* is the one an embedded language lives in, an
  *expression language* is a small language for things to be evaluated (Common Expression Language), and Isabelle's Isar
  calls itself a *proof language*. "Object language" and "metalanguage" were set aside: in Lean's own usage the object
  language holds definitions and theorems alike, and the metalanguage is only the tactic code.

*Dec 9, 2026.* The work turned to a proof language, built in Lean, in which every step is, where possible, a step of
the theory itself. Proofs may come out longer, but they share one language, one set of methods and one set of
compositions, since a proof is itself a composition, or a chain of compositions.

**The result.** Every element of the operation is a line, y = (1 + k·a)·x + a, and composing elements is composing
lines. Twelve named moves on that picture are enough to prove the operation's identities as chains of its own steps,
with the ring arithmetic done once, in the line, instead of in every proof. Two library proofs that used to break the
operation open are now chains of moves, and neither is longer than before: one went from three lines to two, the
other is two steps, as before. The second got there only after a longer first try showed a move was missing
(carry, below).

Lean: [`Lean_9_2_5__ProofMoves.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__ProofMoves.lean),
core Lean only, no `sorry`, built on page [0.7](../../0__trunk/0_7__slope-intercept/README.md)'s lines.
Pictures: [`figures.py`](figures.py).

![Elements as lines: on dial 1 every line passes through the wall point; on dial 0 they are parallel](figures/pencil.png)

*Left: on dial k = 1 every element's line passes through one point, the wall (−1, −1); the composite of a and b (red)
is another line through it. A line's intercept is the element (read), its slope is the stretch. Right: on dial 0 the
point is gone and every slope is 1, but the intercepts still tell the elements apart. That is why one proof covers
every dial.*

## The moves

| Move | What it is, in pictures | Lean |
|---|---|---|
| **view as affine map** (was lift, renamed Dec 13, 2026) | the element a becomes the line y = (1 + k·a)·x + a | `view_as_affine_map` |
| **compose** | composing elements is composing their lines | `view_as_affine_map_compose` |
| **by lift** | equal lines mean equal elements; the line's intercept gives the element back (the move read was dropped Dec 13, 2026; proofs read `.b`, the line at 0) | `yield_equal_numbers_by_equal_affine_maps`, `view_as_affine_map_intercept` |
| **stretch** (a field, not a move, since Dec 14, 2026) | a line's slope, read as `f.slope`; composing lines multiplies slopes | field `Aff.slope`; lemmas `yield_slope_of_composition_equal_product_of_slopes`, `slope_view_as_affine_map`, `yield_slope_of_composition_equal_product_of_slopes_of_numbers` |
| **regroup** | brackets don't matter: lines compose as maps | `regroup` |
| **swap** | order doesn't matter, on one dial | `swap`, `swap_middle` |
| **collapse** | 0 is the line y = x, which does nothing | `view_as_affine_map_zero`, `Aff.id_comp`, `Aff.comp_id` |
| **squash** (now **is undo**) | a′ undoes a when their lines compose to y = x | `circK_eq_zero_iff_view_as_affine_map_comp_eq_id` (was `undoes_iff`, then `is_undo`; a lemma, not a move, since Dec 12, 2026) |
| ~~**turn**~~ | dropped Dec 14, 2026 (move review round 2): composing with one fixed value is composition itself (right translation); its proofs use `circK`, `regroup` and `view_as_affine_map_compose` | — |
| **climb** | n copies of a is a's line applied n times: n steps up the helix | `yield_affine_map_of_composition_power_equal_iterated_affine_map`, `slope_of_iterated_affine_map` |
| ~~**flatten**~~ | dropped Dec 25, 2026: climbs add (m steps then n steps is m + n steps) is the core's rule for adding copies ([9.2.5.9](9_2_5_9__core/README.md)) | `wpow_add_copies` |
| **carry** | the lift goes through a whole chain at once: every line composed, every slope multiplied | `carry` (tactic) |
| **apply** | a ∘ b is a's line evaluated at b: the intercept of a composite is the first line at the second's intercept | `compose_intercept`, `compose_apply` |
| **absorb** | a flat line (slope 0, at the wall) sends everything to its intercept, so composing after it changes nothing | `absorb` |
| **solve** | a tilted line (slope ≠ 0) reaches every value c, at x = (c − intercept)/slope | `solve` |
| **shrink** | the line that undoes a has the reciprocal slope 1/(1 + k·a): composing with a shrink is how the operation subtracts | `shrink_undo` |

The names follow the proof gallery's moves ([9.2.2](../9_2_2__proof-gallery/README.md)) where it had one: lift,
regroup, swap, collapse, squash. Turn is axiom 6's word. Climb is the gallery's "extrude" for powers,
renamed for the helix: on the helix a step with slope m climbs ln|m| ([4.4.20](../../4__gravity/4_4__time-study/4_4_20__grown-helix/README.md)),
so n steps climb n times that.

**How a proof reads.** To prove two composites equal: lift both, move the lines with regroup, swap and collapse
until they match, then read. To prove a fact about slopes: lift, compose, stretch. A turn is a compose with a fixed
value; a power is a climb. The operation's own rules (grouping, either order, zero) come out this way, as three-move chains (`compose_assoc`,
`compose_comm`, `compose_zero`). Climbs adding is one more short chain: write each power as a chain of equal links, and
split the chain in two:

```lean
theorem wpow_add_copies (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by
  simp only [← aggregate_replicate_eq_wpow]; rw [← List.replicate_append_replicate, Borrowed.aggregate_append]
```

## The two rewrites

![Inclusion–exclusion as a chain of moves](figures/chain.png)

**1. Inclusion–exclusion for three events** (`BooleanLattice.incl_excl3`, page [0.1.2](../../0__trunk/0_1_2__boolean-lattice/README.md)).
On dial −1 the chain p ∘ q ∘ r is the chance that at least one of three events happens.

Before, the proof broke the operation open and let Lean's arithmetic solver expand everything:

```lean
  unfold circK; grind
```

After, it is two moves: read the whole chain as a slope on dial −1, then carry the lift through it, so the slopes
multiply and each one reads as 1 − x.

```lean
  rw [← Moves.element_eq_one_sub_slope_on_dial_neg_one (circK (-1) (circK (-1) p q) r)]   -- read: the element is 1 − its slope
  carry [Moves.slope_view_as_affine_map_neg_one]                               -- carry: slopes multiply, each is 1 − x
```

The first version in moves was four lines (journey step 5); that length is what found `carry`.

Since Dec 25, 2026 both this proof and `dial_or` below cite the base facts for dial −1 instead (`circK_either` and
`one_sub_circK_neg_one`, page 0.1). The same fact stood proved on many pages, and one proof of it is enough.

**2. A turn that ignores where the zero sits multiplies the slope** (`NoSharedZero.dial_rezero_slope`, page
[4.4.29.32.1.2](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_2__no-shared-zero/README.md),
core result C119). This is axiom 6's form coming out of axiom 2's own zero.

Before, after the first step, nine arithmetic rules and the solver:

```lean
  rw [rezero_is_mult (circK k) 0 (circK_zero k) T h v]
  simp only [circK, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.add_assoc]
  grind
```

After: the map is a turn by its value at 0, and a turn's slope is the product of slopes.

```lean
  rw [rezero_is_mult (circK k) 0 (circK_zero k) T h v]                         -- compose with T 0
  exact CircleOp.slope_of_circK_equal_product_of_slopes k v (T 0)  -- stretch
```

Both theorems keep their names and statements; only the proofs changed.

## Round two: the trunk

On Dec 9, 2026 more proofs were rewritten, most central first. Six trunk proofs broke the
operation open with `unfold circK`. Three new moves (apply, absorb, solve) came out of them, and four now read as
chains of moves; two had no move and keep their originals.

| Proof (page) | Before | After, in moves | Steps |
|---|---|---|---|
| `field_lens` (0.4.2): a lens focused on the next one makes it change nothing | open the operation, a helper fact, rewrite, solver | **absorb**: the first lens's line is flat, so it swallows the second | 4 → 1 |
| `dial_or` (0.2.2): dial −1 is inclusion–exclusion for two | `unfold circK; grind` | read, carry | 2 → 2 |
| `squeeze_multiplies` (0.4.2): squeeze factors 1 − d·P multiply | `unfold circK; grind` | read as slopes on dial −d, carry | 2 → 2 |
| `sheet_dial` (0.2.3): the slice a ◯ b = c is b = (c − a)/(1 + t·a) | `unfold circK; grind` | **apply**, then **solve**: a tilted line reaches every value | 2 → 2 |
| `twist_dial` (0.2.3): the mixed second difference is t·h·k | `unfold circK; grind` | measured by composing it is zero (regroup and swap, **shrink**); original kept, since it measures with plus and minus | — |
| `dial_three` (0.2.2): three at once, expanded by layers | `unfold circK; grind` | no move; kept | — |

```lean
theorem field_lens (P1 d P2 : Int) (h : d * P1 = 1) : circK (-d) P1 P2 = P1 :=
  Moves.absorb (by rw [Moves.slope_view_as_affine_map_neg, h, Int.sub_self]) P2
```

The field lens is the wall point of the figure above, seen in optics: when d·P₁ = 1 the first lens's line is flat,
and a flat line sends every input to the same place, so whatever the second lens does is lost. The old proof found
that by expanding; the new one says it.

**The two misses.** Both compile in "moves" only by opening the line (`simp only [compose_apply, Aff.apply, lift,
lawMap]; grind`), which is the old `unfold circK` under another name, so they keep their original proofs.

- *The twist* compares the lines of different elements (a and a + h). The first reading was that a move for it
  (call it **tilt**) would need to subtract one line from another, which composition doesn't do, so the twist sat
  outside the moves. The question was then asked: what about composing with a negative k, that is, a shrink? That turned the miss
  around. Composition doesn't subtract, but it undoes, and the line that
  undoes a has slope 1/(1 + k·a), a shrink (on a negative dial every slope 1 − k·a is one); `shrink_undo` proves the
  slopes multiply to 1. So the operation's own difference is composing with a shrink, the same step as **solve**.
  Measured that way, stepping x by h and y by k, the mixed difference is the identity, one line, using
  only grouping and either order. The t·h·k appears only when the difference is taken with plus and minus. So the
  twist isn't a missing move: it measures how far composing is from adding, and that distance is k. The original
  proof stays, since its statement is about plus and minus.
- *The three-way expansion* states the answer as a polynomial in normal form. The first reading was that expanding
  is plain arithmetic. That is open, not settled: the twist looked the same way until the shrink turned it around.
  In moves the product of slopes, (1 + k·a)(1 + k·b)(1 + k·c), is two steps with carry; whether the layers of the
  cube (page 0.1.2) come out as moves too hasn't been tried.

## The journey

**1. What recurs.** The library has 5,118 theorems. Lean's arithmetic solver `grind` is called about 4,900 times
(lines that use it), and `unfold circK` or `unfold circ` appears 395 times in 85 files: those proofs break the
operation into a + b + k·ab and let the solver expand. The most cited named facts are the lifts: `slope_of_circ_equal_product_of_slopes` (74 uses), `slope_of_circK_equal_product_of_slopes` (54), then
grouping, either order and zero. So the library already leans on one move, the lift, and otherwise mostly does
arithmetic.

**2. First try: the slope as the lift. A miss.** The classic lift sends a to its slope 1 + k·a, where composing
becomes multiplying. But on dial 0 every slope is 1, so the slope forgets the element, and a proof that goes up to
slopes can't come back down without dividing by k. That would mean one proof for k ≠ 0 and another for k = 0, the
case split the project avoids (proofs are global, one argument for the whole range).

**3. The fix: the whole line.** Page 0.7 already had the answer. The element is the line y = (1 + k·a)·x + a, not
only its slope, and the line keeps a as its intercept on every dial, dial 0 included. So `read` works everywhere, and
"equal lines mean equal elements" (`yield_equal_numbers_by_equal_affine_maps`) needs no cancelling and no case on k. Composing lines is composing maps,
so grouping is free. The arithmetic is done once, in 0.7's composition of two lines, and nowhere above it.

**4. The rewrites.** Both compiled at the first try. The turn proof got shorter, three lines to two: once the map is
named a turn, its slope is one move (`stretch_turn` then; since Dec 14, 2026, when turn was dropped, the stretch-of-composition move) and the nine arithmetic rules go. Inclusion–exclusion got longer,
one line to four, pushing the lift through one composition at a time and reading each letter's slope by hand:

```lean
  rw [← Moves.slope_view_as_affine_map_neg_one p, ← Moves.slope_view_as_affine_map_neg_one q, ← Moves.slope_view_as_affine_map_neg_one r,
    ← Moves.yield_slope_of_composition_equal_product_of_slopes, ← Moves.yield_slope_of_composition_equal_product_of_slopes,     -- stretch: slopes multiply
    ← Moves.view_as_affine_map_compose, ← Moves.view_as_affine_map_compose,     -- compose: the lines are one composite line
    Moves.element_eq_one_sub_slope_on_dial_neg_one]                        -- read: 1 − slope is the element
```

**5. Longer means something is missing.** Rule (Dec 9, 2026): any time a proof comes out longer, check whether the
theory is missing something. The four lines came from two places: the lift went through
the chain one composition at a time, and each of p, q, r was read on dial −1 separately. Both are one fact said
three times: the lift respects a whole chain, not just one composition. Named as a move, **carry** (lift every
element, compose every line, multiply every slope, in one step), the proof is two steps, the same count as the
original `unfold circK; grind`. So the miss was a missing move, not a missing idea in the operation: carry is
`view_as_affine_map_compose` and `yield_slope_of_composition_equal_product_of_slopes` used as often as the chain needs.

How it was measured: steps (tactic calls) before and after. Proof-term size was tried and dropped: `grind` hides its
work in helper lemmas, so the original's term (90 nodes) looks smaller than it is, while the moves versions spell
everything out (389 nodes with four lines, 288 with carry). The turn proof's term did shrink honestly, 280 nodes to
182, since neither version leans on `grind` for the main step.

This doesn't overturn [9.2.3](../9_2_3__proof-complexity/README.md)'s dead end: proofs through the operation still
don't come out shorter in general. Here they come out no longer, once the right move is named.

## Not yet done in moves

Rule (Dec 9, 2026, after the twist turned out to need the shrink): don't be too eager to find limitations of the
moves, and do the due diligence before calling something one. So nothing here is called a limit. Each item is open until it has been tried against the theory's other tools: another dial
(negative k, k = 0), undoing (the shrink), the turn, the helix and the lines' picture. Only then, with what was tried
written down, does an item become a bound.

- **The helix as a logarithm, and counting by the argument principle.** The project's default proof model (Dec 9) is the
  helix lift: take the log, track turning and stretch, count with the argument principle. Core Lean has no real or
  complex logarithm, so only the discrete half is here: climbs add (`wpow_add_copies`) and a climb's slope is the n-th power
  (`slope_of_iterated_affine_map`). The log itself and the count would need Mathlib (`Complex.log`, winding numbers), which is open.
  Checked as a cure for the longer proof (step 5), the log is the wrong tool: Mathlib's `Real.log_mul` needs both
  factors nonzero, and on dial −1 the slope 1 − p is zero at p = 1, the wall. A log proof of inclusion–exclusion
  would need p, q, r ≠ 1, a case split where the line proof has none. Carry closed the gap without it. This was
  reasoned from Mathlib's statements, not built: a Mathlib build wasn't run here.
- **Tilt: comparing the lines of different elements** (round two). Resolved, kept for the journey: it first looked
  like a limit because composition never subtracts lines; with the shrink (undo) in place of minus the twist is zero.
- **Expanding to a normal form** (round two). Partly done. On one dial the normal form is now a program
  (`normalForm`, section "Moves as programs"): the sorted list of atoms. Writing a composite as a polynomial by
  layers is now a theorem for chains of any length (`yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials`, the GROUP BY move of
  [9.2.5.1](9_2_5_1__borrowed-operations/README.md)); a second normaliser that writes it out is still open.
- **Swap across dials.** Lines on different dials don't commute: the order gap is b₁·b₂·(k₁ − k₂) (0.7, Lean
  `order_gap_dials`). That is proved, so a proof that mixes dials can't use swap as is. Resolved, kept for the
  journey: the order gap is the cross product of the lines' arrows (m − 1, b), and the move `yield_commutator_equal_translation_by_cross_product` swaps any
  two lines at the price of a shift by it ([9.2.5.1](9_2_5_1__borrowed-operations/README.md)).
- **Reading a particular dial.** Saying that on dial −1 a slope is 1 − a is a fact about the number −1, not a move;
  it still takes one line of arithmetic (`slope_view_as_affine_map_neg_one`). With carry it rides along as an extra rule
  instead of costing a line per letter.
- **Order and counting steps.** About 1,000 lines of `omega` and the `Rat.mul_nonneg` family prove inequalities, and
  `decide` checks finite cases. None of these is a move of the operation yet; not yet tried.

## One written form

Decision (Dec 9, 2026): the moves settle on one written form, as part of what the language offers. Before this, the library wrote the same
operation several ways: the core `circK k a b`, rung one's `circ a b`, the turn `turn k c v`, and nine local copies
in files that write the operation out so they stand alone. The one form is:

- an element is the operator `circK k a b` (written a ◯[k] b), rung one included as `circK 1`;
- a slope is `1 + k * a`, and an intercept is the element itself.

`view_as_composition_normal_form` rewrites a goal into that form and does nothing else. Its rules carry the `moves_norm` mark,
declared alone in `Lean_9_2_5__MovesNorm`. ProofMoves marks `circ = circK 1`, the turn, the standalone rung-one
copies, and the slope and intercept of a lifted line. `Lean_9_2_5__MovesBridges`, and `Lean_9_2_5__PhysicsBridges` in the physics package, add one bridge for each
page's own name (FreshLook, EIPi, Tunnelling, AlgebraicJoint, ReadingsFromCore, TurnsBuilt and its clock,
NoSharedZero's two, FractionCore, GroupsLie, FractalDials, ChemRates and LeaningHelix), so those files keep their own name and still meet the rest in one form. Since Jan 2, 2027 each name stands for the
one definition on page 0.1 instead of writing the formula out again, except `ChemRates.landNum`, which is the top half of the two-dial formula and is written beside its bottom half. Their base facts cite the one proof there. Page 0.4.4's `circN` writes the
dial in front for values that need not commute, and is this operation wherever the dial slides past the first element
(`CircleOp.LawNonComm.circN_eq_circK_of_comm`), so its bridge carries that condition. On matrices, number levels and series cut
short, the operation is `CircleOp.composeWithCrossTerm` with a cross term of its own ([the core](9_2_5_9__core/README.md)).

## Moves as programs

A proof move is meant as a function, closer to a programmatic function than a mathematical one (Dec 9, 2026).
`Lean_9_2_5__Reflect` takes that literally. A chain of compositions on
one dial is written as a tree, `OpTerm`, with leaves `var i` (an atom) and `zero`, and nodes `op a b`. `denote`
says what a tree means. The moves become functions on trees, each with a proof that it keeps the meaning:

- `swapM`, swap as a program: exchange the two sides of the top composition (`swapM_sound`);
- `regroupM`, regroup as a program: (a ∘ b) ∘ c becomes a ∘ (b ∘ c) (`regroupM_sound`);
- `collapseM`, collapse as a program: drop a composition with 0 (`collapseM_sound`).

The normaliser runs all three at once. On one dial a chain remembers only which elements went in, so it is read as
a bag of atoms with the zeros dropped, and two chains are equal when their bags are. That is the tactic
`constructive_ac` (`Lean_9_2_5__ConstructiveRing`, section 5): it reads both sides of a goal into trees, lists their
leaves, and checks the two lists hold the same atoms by running the program, so the proof is an evaluation, not a
search. It works for any operation with `Std.Associative` and `Std.Commutative` instances, and drops the unit when
there is a `Std.LawfulIdentity` instance (0 on every dial, in `Lean_9_2_5__ProofMoves`). A composition on a
different dial is read as an atom. Until Dec 18, 2026 this page had its own one-dial normaliser and tactic,
`circ_ac` (leaves sorted, `normalForm`, `eq_of_normalForm_eq`); on review it merged into
`constructive_ac` with the unit as its parameter, so there is one tactic for the job and it needs no choice.

Timing (`timing/run_timing.sh`, saved in `timing/timing_output.txt`; each file is five random equations with both
sides shuffled and regrouped, whole `lean` run, about 0.4 s of it the import; rerun Dec 18, 2026 after the merge):

| elements | `unfold circK; grind` | `ac_rfl` | `constructive_ac` |
|---|---|---|---|
| 8 | 1.1 s | 0.5 s | 0.5 s |
| 10 | fails after 13 s | 0.5 s | 0.5 s |
| 12 | fails after 52 s | 0.5 s | 0.5 s |
| 80 | not tried | 1.6 s | 1.0 s |
| 160 | not tried | 5.8 s | 3.0 s |

The library's usual proof, expanding the operation and calling `grind`, multiplies everything out (a chain of n
elements has 2ⁿ terms) and stops working at ten elements. `constructive_ac` never expands, and at 160 elements it takes
half the time of Lean's own `ac_rfl`, which is the same idea built into Lean (and reaches choice). It also handles
composing with 0, which `ac_rfl` doesn't (`ac_rfl` fails on 0 ∘ a = a unless 0 is registered as an identity). At 160
elements about 0.3 s is reading the statement. The first merged version was slow on long chains (13 s at 40
elements, failing at 80) because it matched its proof against the goal in the elaborator; it now hands that check to
Lean's kernel, which is the faster checker for it. The old `circ_ac` took 8.3 s at 160 elements on the Dec 9 run.

## The moves in SQL terms

Question (Dec 10, 2026): the moves so far are translations, set-based operations, while the helix comparison
([2.2.5](../../2__shapes/2_2_5__shape-dial-survey/README.md), check B10) is a comparison between two helices. Is the
comparison more like a scalar function? The reason for an SQL reading: steps written as SQL statements can be read
by people and by machines.

**The reading.** An element is a row (m, b): its line's slope and intercept. A **translation** is a view: it maps
rows to rows, and what it keeps can be read back. A **comparison** is an aggregate: it adds up many rows into one
number and checks it with a HAVING clause. The row a query returns is the **certificate** the next move takes as
input, the way a Lean proof term is passed as an argument to the next theorem.

The SQL below is notation, not running code: `LN`, `ARG` and complex values stand for the maths, not for any one
database's functions.

```sql
-- lift: the view that turns elements into lines (a translation; read gives a back)
CREATE VIEW line AS
SELECT a, 1 + k * a AS m, a AS b
FROM element;

-- compose: two rows in, one row out (do q first, then p)
SELECT p.m * q.m AS m, p.m * q.b + p.b AS b
FROM line p, line q;

-- the helix: a view that rewrites every value as stretch and turn, losing nothing but whole turns
CREATE VIEW helix AS
SELECT t, LN(ABS(v)) AS stretch, ARG(v) AS turn
FROM curve;

-- the helix comparison: add up the turning of the ratio of the two helices along the boundary,
-- and check that the running total never reaches half a turn (then the zero counts agree)
SELECT MAX(ABS(running_turn)) AS widest_turn
FROM (SELECT SUM(turn_step) OVER (ORDER BY t) AS running_turn FROM ratio_steps)
HAVING MAX(ABS(running_turn)) < 0.5;   -- in turns; a row back is the certificate
```

The last query checks the running total, not just the final sum: Rouché's condition in 2.2.5 is that the ratio
never points along the negative real axis anywhere on the boundary, so every partial sum has to stay under half a
turn. A final sum alone could go round and come back.

| Move | SQL reading | Kind |
|---|---|---|
| view as affine map (was lift) | a view from elements to lines, (a) ↦ (1 + k·a, a) | translation |
| compose | a join of two rows into one row | translation |
| read | the column `b`; it gives the element back exactly | translation (a projection that loses nothing) |
| stretch | the column `m`; composing multiplies it, so over a chain it is a product aggregate | translation; a product aggregate over a chain |
| regroup | two queries that return the same rows: join reassociation | rewrite rule between equal queries |
| swap | join reordering, on one dial | rewrite rule between equal queries |
| collapse | joining with the identity row (1, 0) changes nothing | rewrite rule between equal queries |
| squash | a′ undoes a when their join returns the identity row | a check on one returned row |
| turn | a view with one fixed row joined in | translation |
| climb | a recursive query: join a row with itself n times | translation (recursive) |
| adding copies (was flatten) | m steps of the recursion, then n, equals m + n | rewrite rule between equal queries |
| carry | push the lift through every join of a chain at once | rewrite rule (the view goes through the whole query) |
| apply | evaluate a row at a value: m·x + b | translation |
| absorb | a row with m = 0 makes every later join return its own b | rewrite rule |
| solve | the reverse lookup x = (c − b)/m, for m ≠ 0 | translation (needs division) |
| shrink | the inverse row (1/m, −b/m) | translation (needs division) |
| `constructive_ac` | compare each chain's atoms as a bag (GROUP BY atom, COUNT) | a canonical form, as a query optimiser keeps one |
| helix comparison | SUM of turning steps with a HAVING check | comparison (aggregate) |
| least | MIN(n) over the rows that pass a filter; no smaller row passes (page 9.2.5.3) | query (aggregate) |

So the answer to the question: the comparison is an aggregate, which in SQL is the step that turns a set of rows
into one value. Translations stay in the world of rows; a comparison leaves it, and what comes back is a yes with
its evidence attached.

The next round, [9.2.5.1](9_2_5_1__borrowed-operations/README.md), widens this to functional and shader
languages: a draft catalogue of thirty borrowed operations, which of them are already moves, and which could
shorten proofs (GROUP BY for the three-way expansion and the cross product for swap across dials among them).

## How to use it

Import `FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves` and `open Moves`. For an identity between composites, start
with `apply yield_equal_numbers_by_equal_affine_maps`, push `lift` through with `view_as_affine_map_compose` (or `carry` for a whole chain), move lines with `Aff.comp_assoc` (regroup), `swap` and `Aff.id_comp`
or `Aff.comp_id` (collapse), and finish when both sides match; the shortcut `yield_equal_aggregates_by_equal_affine_maps` does all of that in one word. For a slope fact, end with `yield_slope_of_composition_equal_product_of_slopes` and `slope_view_as_affine_map`, or use
`view_as_composed_affine_maps slopes`. For a fact about a chain of any length, look first at the three chain moves on
[9.2.5.9](9_2_5_9__core/README.md): regroup, carry, collapse.
Write a comment after each group of rewrites naming the move. For an equation between two chains on one dial that
differ only in grouping, order and zeros, `constructive_ac` closes it in one step. To bring a goal stated with a local copy, rung
one's `circ` or a turn into the one form, start with `view_as_composition_normal_form`.

## Shortcuts: named chains of moves (draft)

Rule (Dec 10, 2026): common chains of moves get names, as shortcuts do in programming, and are added to the proof
language with good names. Two were first marked as needing Mathlib, but the pieces are meant to be atomic moves, and
so they are: all of them are moves over fractions, in
[`Lean_9_2_5__Shortcuts.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__Shortcuts.lean).

| Name | The chain it names | Where it recurred | In Lean |
|---|---|---|---|
| `yield_equal_aggregates_by_equal_affine_maps` | lift both sides, push the lift through every compose, turn and climb, regroup, collapse | 6 proofs here (assoc, comm, zero, undo, turn after turn, flatten) | tactic: four of the six are now one word, the other two add one move |
| `by_slopes` | write each 1 + k·a as a line's slope, push the lift through, multiply slopes | 4 proofs here | tactic |
| yield bound by join (was join) | bound each link of 1 + F = ∏(1 + xᵢ), join the bounds at k = 1 (from above) and k = −1 (from below) | Lee–Yang: the error, the Stirling factors, V | `aggregate_bound_by_links`, `aggregate_bound_by_links_below` (any bound per link; were `join_above`, then `yield_bound_by_join`, and the same below); `aggregate_bound`, `aggregate_bound_below` (exact sizes) |
| split | a number as turn and stretch: stretches multiply, turns compose by multiplying arrows, no logarithm | Lee–Yang throughout; split then join is its "lift-and-join" | `size2_cmul`, `turn_cmul`, `relative_turn` |
| bend | curvature = stretch × cos(2 × turn); with the turn as an arrow (c, s), cos(2 × turn) = c² − s², and a turn bound is a curvature bound | Lee–Yang: the curvature link, both sides of the saddle | `bend_double`, `bend_relative`, `bend_from_turn` |
| is unimodal | the test: the slope changes sign at most once, which a turn that moves one way guarantees; a setting says which way the hump goes, peak (up, then down) or valley (down, then up) | Lee–Yang: unimodality on both sides of the saddle | `is_unimodal` with `Hump.peak` (`IsUnimodal`) or `Hump.valley` (`IsValley`; was the candidate is end peaked) |
| yield bound by unimodal maximum | the step that uses the test: a bound at the one place the largest value can sit (the peak, or the two ends of a valley) bounds every value | the same | `yield_bound_by_unimodal_maximum` (merged Dec 13, 2026 from yield bound by peak, was `bound_by_peak`, and yield bound by end) |
| yield square of area to infinity equal by shrinking bound | the square of a limit (the square recipe of yield limit of composition equal composition of limits), then the two closenesses added and shrunk | Γ(1/2)² = π ([9.2.5.4.39](9_2_5_4__limits/9_2_5_4_39__gamma-half-square/README.md)); split Dec 14, 2026, kept as a shortcut on review (Dec 15) | `yield_square_of_area_to_infinity_equal_by_shrinking_bound` |
| `swap_middle` | regroup, swap, regroup | four-element regroupings | already named; `yield_equal_aggregates_by_equal_affine_maps` plus one swap does it too |
| GROUP BY, swap across | expand by layers; swap lines on two dials with a shift | the open items above | [9.2.5.1](9_2_5_1__borrowed-operations/README.md) |

Names are verbs or tests (rule, Dec 10). Is unimodal and yield bound by peak were first one
move, "one hump" (`one_sign_change`, `one_hump`); on review they were split, and became a true-or-false test and the
step that uses it, so each move does one thing.

**Naming scheme for moves (Dec 10).** Every other name in the Lean code follows [the naming rule](../../../docs/NAMING-RULE.md), which
points here for moves. Three kinds of name, each saying what the move does:

- `is_` for a yes-or-no test (`is_unimodal`, `yield_affine_maps_commute_iff_cross_product_is_zero`).
- `yield_` for a move that changes no shape and hands back a proved fact to assemble later, as a proof step yields a
  fact (the turnstile ⊢), as the word is used in mathematics; its other meaning in Python was weighed and judged no
  problem, since the language is about mathematics. `yield_` is kept for those moves only.
- A plain verb for a move that changes the shape (bend, split, slide, morph).

Names say the quality, the way `is_unimodal` does, over generic verbs (pin, for one, read as unclear). Under the scheme `bound_by_peak` became `yield_bound_by_peak`, and two candidates joined at 0 uses:
**is end peaked** (the largest value of a range sits at an end: `IsEndPeaked`, proved from a valley-shaped run of
slopes, `IsValley`) and **yield bound by end** (after that test, a bound at both ends bounds the whole range,
`yield_bound_by_end`). Other moves that may fit `is_` or `yield_` were listed for review before any rename. (Dec 13,
2026: the two pairs merged on review into **is unimodal** with a peak or valley setting and **yield bound
by unimodal maximum**.)

**Precise, unique names (Dec 11, 2026, from the move review).** A name may be precise even if verbose: the set of
steps will grow large, and names must not collide, so each step name is unique and not generic. So every move name says
exactly what the move gives, even if longer, is unique in the set and is not a generic word. The first rename on that
rule: **yield loops** became **yield period divides size** (if every place comes back after d steps and none sooner,
d divides the size of the set). Other moves are renamed one at a time as they are reviewed.

**Witness names (Dec 11, 2026).** A **witness** is the actual object a move hands back with
its proof, as Lean's ∃ pair or Mathlib's `Nat.find` does, against a plain fact. "Witness" marks a yield that hands
back a specific object with its proof; a yield that hands back only a fact doesn't use it. Renamed on that rule:
yield least → **yield minimum witness**, yield diagonal miss → **yield diagonal missing row witness**, yield shared
hole → **yield collision witness pair**, yield lone step → **yield lone step witness**.

**What a witness is for (Dec 12, 2026; one overall comment for the language).** A witness move
hands back an object with its proof, and the object can be used two ways. As an **example** it shows that something
exists: yield minimum witness, given that some number above 1 divides 119, hands back 7, the smallest one, and
nothing from 2 to 6 divides 119. As a **counterexample** it breaks a claim about every case: yield diagonal missing
row witness hands back the flipped diagonal, so "this table lists every row" fails at that row (Cantor); yield shared
hole witness pair hands back two different pigeons in one hole, so "every hole holds at most one pigeon" fails at
that hole. This is said once here; each witness move's doc comment points to it. Names stay "witness" (decided on review, Dec
12, 2026). The words "example" and "counterexample" live only in the docs, never in a move's name
(rule, Dec 13, 2026).

**Two explanations (rule, Dec 13, 2026: the public docs give a layman's explanation of what each move does, and a
formal one).** Every move's Lean doc comment has a *Plain words:* line, what the move
does with no symbols, and a *Formal:* line, the exact statement; its checked example is in the register below.

**Fields as well as moves (rule, Dec 14, 2026).** The design surface for the language includes fields as well as
moves (a field is a property an object carries). Anything that might be added as a move is first checked to see
whether it could be a field, and anything already a field is checked against the rest of the language. So before anything is added as a move, candidate or promoted, check first whether it is
really a part a structure already holds, read as Lean's own field access; if so it becomes a field, not a move. The
first: **stretch**, a line's slope, was a move that only read the slope; it is now the field `Aff.slope` of the line
`Aff` (y = stretch·x + b), so a proof writes `f.slope` (made a field on review, Dec 14, 2026). Its lemmas stay
as plain facts about the field (`yield_slope_of_composition_equal_product_of_slopes`, `slope_view_as_affine_map`). Mathlib: `AffineMap.linear`.
Fields already there are checked the same way against the rest of the language as they come up.

**View-as names (Dec 11, 2026).** Flip sounded too generic. A move that changes only the view should say so, by a
convention short of full Hungarian notation: a verb that means the view is about to change. The pick was
"view as". So beside `is_` (tests) and `yield_` (facts and witnesses), a **view as** name marks a move that changes only
how something is looked at. First rename: flip → **view as mirror about half** (a ◯[−2] 1 = 1 − a). Other view-type moves keep their
names until they are reviewed.

**One mirror move (Dec 12, 2026).** The mirror moves were merged into one move with a parameter, and it works for
pairs, triples or more, since that makes it much more useful. The mirror about half and `swizzle` are now one candidate, **view as reflected**: `view_as_reflected nrm c p`
mirrors a point p with any number of parts across the flat mirror nrm·x = c (a line for pairs, a plane for triples;
`Lean_9_2_5_1__ViewAsMirror.lean`). It is its own undo and keeps the mirror in place. Familiar names are this move with
fixed settings, as its doc comment says, so readers can map them: **flip** is
`view_as_reflected (pairParts 1 0) (1/2)`, the mirror across x = 1/2, so a goes to 1 − a; **swizzle** is
`view_as_reflected (pairParts 1 (-1)) 0`, the mirror across y = x, so (a, b) goes to (b, a). Both stay as named settings,
proved equal to the move, so Cantor and Russell build unchanged. The name is open to review. The same day zoom
became **view as scaled** (`view_as_scaled`, s the parameter), with zoom named in its doc comment so readers can map it.
Later that day it became per direction, with the scale in each direction as a parameter, not just one value. It
now takes a scale vector s, one number per direction, over any index type ι as Mathlib writes it, so a scale with the wrong number of directions doesn't type-check (each part on its own dial); uniform scaling is the constant vector (`view_as_scaled_uniform`) and zoom is one
number on one part (the base fact `circK_rescale`). Mathlib's name for the per-direction scale is `Matrix.diagonal`.

**Single responsibility (rule, Dec 11, 2026).** No large moves that do too many things: the move set follows the
single responsibility principle. Each move does one
job. A move that does two jobs is split into two; a move that repeats another's work calls it instead. First case:
yield fills is now built on yield fits (fills is fits plus the size check the other way), and both names stay.

**Work or flow (rule, Dec 22, 2026).** Single responsibility reads two ways, and every move is one of them. A
work move does one thing itself. A flow move does no work of its own: it only calls other moves and library facts in
order, like a coordinator, and never redoes what a lower step already proves. A flow move's doc comment says it is one
and names the steps it calls. Example: yield aggregate bound by stepwise bound walks along the list and calls yield
composition monotone in both inputs once per step, with no order fact of its own.

**Special cases are recipes (rule, Dec 22, 2026).** A special case of a general move, the general move with set
parameters, is written as a recipe in that move's doc comment: which parameters to use and what they give, with the
familiar names the case goes by. It becomes a move of its own only when many proofs use it. First cases: the comparison
with a geometric series and the rise of a power sum with nonnegative coefficients, both recipes of yield aggregate bound by
stepwise bound at dial 0.

**Same action, open parameters (rule, Dec 11, 2026).** A move should be useful, with a name that makes sense and
parameters that are a little more open. It keeps a single responsibility, but the same action on a different object
may be one move, and that is preferred. So one move may take the object or the setting as
a parameter (view as reflected, for any number of parts), and its doc comment names the familiar settings; two
different actions never share a move.

**Draw the line with Mathlib (rule, Dec 11, 2026).** Where Mathlib's names are better than ours, the language
should not reinvent them. A very thin veneer can be fine, but not one whose name is no better than Mathlib's (as a
move named apply was not). The rule: a move must use the operation's dial or a
picture Mathlib lacks. Where Mathlib (or Lean itself) already has the fact, use and cite Mathlib's name; a thin veneer
stays only when its name fits the RCL family and reads better, and its doc comment names the Mathlib lemma it wraps.
Every move is checked against Mathlib on [MOVES-VS-MATHLIB.md](../../../docs/MOVES-VS-MATHLIB.md), with a keep or
drop proposal for each; nothing is dropped, renamed or merged until the review decides.

**The rename (Dec 10).** Eleven moves took `is_` or `yield_` names. Each new name is the
proved theorem; the old Lean name stays as a one-line alias, so earlier proofs and claim rows still build. Dated notes
on these pages keep the old names as written.

| old move | new move | new Lean names (old names kept as aliases) |
|---|---|---|
| undo test (squash) | **is undo** | `is_undo` (`undoes_iff`) |
| probe (on the wall) | **yield zero product property of aggregate** | `yield_zero_product_property_of_aggregate` (`probe_wall`); the general `probe` stays as the tool behind it |
| the commute test inside swap across | **is commuting**, its own move | `yield_affine_maps_commute_iff_cross_product_is_zero` (`comm_iff_cross`); swap across keeps `yield_commutator_equal_translation_by_cross_product` |
| pin | **yield wall fixed** | `yield_wall_fixed` (`pin`) |
| join | **yield bound by join** | `yield_bound_by_join`, `yield_bound_by_join_below` (`join_above`, `join_below`); `aggregate_bound` stays as the exact-size form |
| bracket | **yield composition monotone in both inputs** | `yield_composition_monotone_in_both_inputs` (`bracket`) |
| clamp | **yield probabilistic sum stays in unit interval** | `yield_probabilistic_sum_stays_in_unit_interval` (`guard_chance`) |
| drop | **yield part bound** | `yield_part_bound`, `yield_part_bound_size` (`drop`, `drop_size`) |
| discriminate | **yield bound by discriminant** | `yield_bound_by_discriminant`, `_above`, `_stretch` (`discriminate`, `discriminate_above`, `discriminate_stretch`) |
| hull | **yield bound by hull**, since Dec 13 a named setting of **yield weighted average on same side of line** | `yield_weighted_average_on_same_side_of_line`; settings `yield_bound_by_hull`, `_below`, `_bezier`, `_bezier_below` (`hull_above`, `hull_below`, `hull_bezier_above`, `hull_bezier_below`) |
| bisect | **yield crossing**, since Dec 13 **yield zero crossing witness** | `yield_zero_crossing_witness` (built on yield minimum witness), `yield_zero_crossing_witness_by_halving` (was `yield_crossing_find`, `bisect_find`) |

Five of these left the move list on Dec 12, 2026 as copies of Mathlib facts, and their lemmas took plain names
([docs/MOVES-VS-MATHLIB.md](../../../docs/MOVES-VS-MATHLIB.md)): `is_undo` is now `circK_eq_zero_iff_view_as_affine_map_comp_eq_id`,
`yield_bound_by_join` is `aggregate_bound_by_links`, and `yield_part_bound` is `sq_le_of_add_sq_eq`; `yield_wall_fixed` has no
lemma of its own, and `yield_bound_by_discriminant` is a setting of yield discriminant sign of quadratic.

Morph, push, slide, unwrap, split, bend, descent and the other shape-changing moves keep their verbs. Zoom changed only the
view, so it became **view as scaled** (Dec 12, 2026; its doc comment says it was zoom).

What stays outside core Lean is not a move but calculus about one particular function: that sinh along the Lee–Yang
ray really has curvature stretch × cos(2 × turn), and the derivative form of yield bound by unimodal maximum (the mean value theorem). Core
Lean has no real numbers, so it can't state those; they would come from Mathlib, as the real-number limit of the
fraction moves.

How it went. The first `yield_equal_aggregates_by_equal_affine_maps`, a plain macro (`apply yield_equal_numbers_by_equal_affine_maps; simp only [...]`), failed on every goal: `apply
yield_equal_numbers_by_equal_affine_maps` leaves the dial unknown, and the rewrites can't match an unknown dial. The fix reads the dial off the goal
first, as `circ_ac` did (now `constructive_ac`). The bound on an aggregate needed one fact the Lee–Yang page didn't write down: a size sends 0 to 0.
And split and bend were first listed as needing Mathlib, because the Lee–Yang page wrote them with a logarithm and
a cosine. Writing a turn as its arrow removed both: arrows multiply, and the cosine of a double turn is c² − s².

## Try-list: likelier moves first (draft)

Rule (Dec 10, 2026): moves more likely to work go at the top of the list, and less likely ones at the bottom.
`try_moves`, in
[`Lean_9_2_5__TryMoves.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__TryMoves.lean), tries the
moves in that order, follows each with `grind` on whatever it leaves, and reports which one closed the goal. The
odds are measured: [`try-list/try_list.py`](try-list/try_list.py) runs every entry on 25 goals written in the
library's recurring shapes and counts what closes ([saved output](try-list/try_list_output.txt)).

| Order | Entry | Closes | Why it sits here |
|---|---|---|---|
| 0 | `view_as_directions_by_removing_positive_scale_factors`, when a helix point is in the goal | 6 of the 6 helix goals | goes first only when a helix shows up; it closes nothing else |
| 1 | `circ_ac` (now `constructive_ac`) | 5 of 25 | every regroup and reorder; reflection, so fast |
| 2 | `yield_equal_aggregates_by_equal_affine_maps` | 4 | turns and climbs as well as regroups; ties `by_slopes` and is broader |
| 3 | `by_slopes` | 4 | slope identities, and lifts read as slopes |
| 4 | fold lines back to numbers, then `circ_ac` | 2 | the reverse of `yield_equal_aggregates_by_equal_affine_maps`: equations between chains of lines |
| 5 | `carry` | 1 | lifts and slopes in one step; mostly covered by the entries above |
| 6 | `view_as_composition_normal_form`, then `circ_ac` | 1 | covered by the entries above on this set |
| 7 | `view_as_directions_by_removing_positive_scale_factors`, no helix in sight | 0 of 19 | kept so a helix written in other words still gets a try |
| 8 | unfold the operation, then `grind` | 13 | closes the most, but the proof is arithmetic, not moves |
| 9 | `grind` alone | 6 | the baseline with no move |

Together they close all 25 goals; the moves alone (entries 0 to 7) close 21. Entries 8 and 9 would top the list by
raw odds. They come last on purpose, because a proof they close is not a chain of moves, and `try_moves` says so
when one of them wins. That is one call, easy to flip.

The table is the first order, measured before the use counts existed; it is kept as the record. The measuring script ([`try-list/try_list.py`](try-list/try_list.py)) was brought up to the renamed moves on Dec 18, 2026 (the naming pass of Dec 14 had renamed lift, stretch and carry, and dropped turn, so one goal went), and its current counts are in [`try-list/try_list_output.txt`](try-list/try_list_output.txt): 24 of 24 goals closed, `constructive_ac` still closes every regroup, reorder and zero. **Since the use
counts (Dec 10):** `try_moves` reads its order from the generated count table (`Lean_9_2_5__MoveCounts.lean`, written
by [`tools/move_counts.py`](../../../tools/move_counts.py) and checked on every CI run), most used first. Every move
in the register is on it, the shortcuts and the candidates at 0 uses too, so the earlier note that shortcuts taking
arguments are applied by hand no longer holds: `try_moves` tries each one by `apply` and by `rw`, then `grind` on what
is left. Setting the stretch aside still goes first when a helix point is in the goal. A new tactic, `by_numbers`,
folds lines back to numbers and finishes with `constructive_ac` (the old entry 4, named). Unfolding the operation and `grind`
alone stay last, as fallbacks, and `try_moves` says when one of them wins.

**A time budget per move (Dec 10).** A move could run on forever, so each one gets a budget, as a matter of
responsible design, and a warning whenever a move runs out of it. Each try in `try_moves`
now runs within a budget (`moveBudget`, 20000 thousand heartbeats, a tenth of Lean's default for a whole proof;
`try_moves n` sets another). A try that runs out is stopped, the proof goes back as it was, Lean shows a warning
naming the move and the goal, and the next move runs. No skip is silent. Run on the 25 goals
([`try-list/try_moves_budget.py`](try-list/try_moves_budget.py), [saved output](try-list/try_moves_budget_output.txt)):
at the default budget all 25 close, 21 by a move and 4 by the fallbacks, and one move ran out once: **join**, on the
fraction goal `linear Rat`, which `grind` then closed. At a tiny budget (`try_moves 20`) the warnings come thick, one
for each move skipped, and 12 goals still close, which shows the skip and the warning work. Fixed along the way: the
fallback that unfolds the operation now unfolds `chain` too, so the one goal it had missed (`chain list`) closes.

**Promoting candidates (Dec 11).** A candidate may be promoted once a real proof uses it, never at zero uses, and at
one use only if it is strong enough. The move set is kept clean, since a promotion is hard to back out. The bar: a known theorem's proof uses it (not just another move's
building), it is general (not tied to one proof's details), and its name says what it does. Ten met it and are now
marked **move** in the register:

| Promoted | Used by | Why it clears the bar |
|---|---|---|
| morph | Rouché, Brouwer (through `rouche_frames`), the fundamental theorem's chain | the turn count survives a fine deformation; three proofs |
| yield within 45 | Rouché, the fundamental theorem's leash | a short leash keeps two arrows within 45°; two proofs |
| yield winding number of constant loop equal zero | Brouwer, the argument principle | a still arrow turns zero times; two unrelated proofs |
| yield octants at most one apart by closeness within eighth turn | Rouché, and through it Brouwer and Rouché counting zeros | the angle reader; every winding proof here reads through it |
| yield bound by hull (now a setting of yield weighted average on same side of line) | Gauss–Lucas, Jensen | an average stays inside the hull of its points; two proofs |
| yield squared norm of sum at most square of summed norm bounds | the fundamental theorem's leash | the triangle inequality, as general as a bound gets |
| descent | √2 irrational | Fermat's infinite descent, a whole proof method |
| yield bound by discriminant | AM–GM | a real root bounds the product by the sum; general |
| yield winding number of product equal sum of winding numbers | the argument principle | windings add under multiplication; general and strong |
| blend | Rouché's 90° form, and through it Brouwer | a straight deformation from one curve to another in 45° hops; general |

Used once but kept as candidates for now: **yield part bound** (Cauchy–Schwarz; general but close to plain
arithmetic), **yield root of zero** (Gauss–Lucas; general, but tied to a polynomial given by its roots, and the name
could say more), **push** (only the fundamental theorem's chain, whose analysis is still a hypothesis), and **yield
bound by line** (Jensen; it is the hull move with a slanted floor and may belong inside that move rather than beside
it; merged into it Dec 13, 2026, as **yield weighted average on same side of line**). Used only inside other moves' building, so kept: view as directions by removing positive scale factors, guard, a chain of chains, yield zero product property of aggregate.
Everything at 0 uses stays a candidate.

**Candidate move: view as directions by removing positive scale factors.** Rule (Dec 10): a trick used once is recorded as a candidate move
with a use count, so it is watched. This one comes from the Lee–Yang work
([2.2.5](../../2__shapes/2_2_5__shape-dial-survey/README.md)): for a helix lift, divide by the radius and keep only
the turning, as a camera going from perspective to orthographic. **Used once** (Lee–Yang). **Condition:** the radius
is never zero; in Lean it is positive, so dividing never flips a sign. The verb is not chosen yet; compress, dolly,
level and untaper are on the table, so the Lean names say what it does (`stretch_aside_*`, `view_as_directions_by_removing_positive_scale_factors`).
What it does in Lean: a point of the helix is r·u, a stretch times an arrow; signs and turns read off u alone
(`stretch_aside_pos`, `stretch_aside_neg`, `stretch_aside_side`), products and climbs carry the stretch as one
factor (`stretch_aside_cmul`, `stretch_aside_climb`: n steps of r·u are rⁿ times n steps of u), and sizes take it
squared (`stretch_aside_size`).

How it went. The first count said every move closed every fraction goal: Lean stops after 100 errors, so the later
goals were never read. The script now refuses to count when that happens. The first `view_as_directions_by_removing_positive_scale_factors` closed 2 of
the 6 helix goals: it unfolded the scaled points before the product and climb rules could see them, and a goal that
asks for 0 < r·r·x needed the product of two stretches counted as one stretch. Keeping the point folded fixed both.
Several moves first failed on goals they had in fact finished, because "then `grind`" errors when nothing is left;
`<;> grind` fixed that.

## Two kinds of move: camera and query (draft)

Observation (Dec 10, 2026): the SQL-type operators and the graphics-type operators do different jobs. One is about the
data in the shapes, the other about moving the shapes around. The split is part of the language.

- A **query move** asks the data a question and leaves the shape alone. It reads a number (an intercept, a slope, an
  order gap), answers yes or no (is unimodal, do two lines commute), or bounds a value (yield bound by unimodal maximum, join).
- A **camera move** changes how a shape is seen, or moves it, without changing what is tested. **Rule: every camera
  move says which property it keeps**, because it counts in a proof only if it keeps what is being tested. In
  Lean ([`Lean_9_2_5__CameraQuery.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__CameraQuery.lean))
  that is `Keeps f P Q` (P before the move exactly when Q after it), and `test_after` is the step that uses it:
  test in the easier view, conclude about the original. For the rewrites the equation itself is the statement.

These were the "translations" of the SQL reading above; the comparisons there are queries.

| Camera move | What it keeps | In Lean |
|---|---|---|
| view as affine map (was lift) | equality and composition: equal lines mean equal numbers, a chain stays a chain | `view_as_affine_map_keeps_eq`, `view_as_affine_map_compose` |
| regroup, swap, `swap_middle`, collapse, adding copies, swap across | the value itself (each is an equation) | the moves |
| composing with c on the right (axiom 6's turn) | equality, whenever c can be undone | `right_composition_keeps_eq` |
| climb | composition: m steps then n is m + n | `wpow_add_copies`, `yield_affine_map_of_composition_power_equal_iterated_affine_map` |
| `constructive_ac`, `yield_equal_aggregates_by_equal_affine_maps`, `view_as_composition_normal_form`, folding lines back to numbers | equality (chains of the rows above) | the tactics |
| view as directions by removing positive scale factors (candidate) | zero crossings (radius never zero), every sign (radius positive), the ray, so the turning, and products up to one stretch. **Drops the size** | `aside_keeps_zero_fst/snd`, `aside_keeps_sign_fst/snd`, `aside_keeps_ray`, `aside_keeps_product`, `aside_drops_size` |

| Query move | What it asks |
|---|---|
| stretch | the slope. It loses equality: on dial 0 every line has slope 1 (`slope_does_not_determine_element_on_dial_zero`) |
| cross, is commuting (`yield_affine_maps_commute_iff_cross_product_is_zero`), `comm_iff_same_dial`, is undo (`is_undo`) | the order gap; do two lines commute; does one undo the other (`is_undo` is the lemma `circK_eq_zero_iff_view_as_affine_map_comp_eq_id` since Dec 12, 2026) |
| absorb, solve, shrink | what a slope-0 line does to the rest; which input gives c; the undoing line's slope |
| is unimodal, yield bound by unimodal maximum | does the slope change sign at most once; then the top of the hump (or the two ends of a valley) bounds every value |
| yield bound by join, `aggregate_bound`, bend | bounds on a chain, from bounds on its links; curvature from a turn bound |
| GROUP BY | what each layer of the expansion adds up to (it is an equation too, so it borders on camera) |

**Doing both jobs (flagged).**

- **Split** turns a number into turn and stretch (a camera move) and reads both off at once (two queries,
  `turn_cmul` and `size2_cmul`). Its camera half is exactly the candidate move: setting the stretch aside keeps the
  turn and drops the size, and reading the size is the query left over. So split could become view as directions by removing positive scale factors
  plus a size query. Not done yet; it would rename a shortcut, so it waits for a yes.
- **`by_slopes` and `carry`** lift (camera) and then read slopes (query). Since reading the slope loses equality,
  they prove only slope statements, never that two numbers are equal.
- **The helix comparison** of 2.2.5 is a camera move (the helix view) followed by an aggregate query.

`try_moves` now names the kind of whichever move closed the goal.

## Which moves come in, and the veneer (rule)

**The bar for a move (Dec 10, 2026).** A step that is reversible, and whose source you can see, is the kind of move
that helps. A step is admitted as a move when it can be undone and its source is
visible: a theorem in the library, or a known idea under its usual name. It does not have to make a proof shorter:
a known idea earns a move, as a nice function, even when a proof with it is longer. So the three
operations of [9.2.5.1](9_2_5_1__borrowed-operations/README.md) once marked as bringing no gain (NULL, lazy streams,
swizzle) are kept: `decline` and `swizzle` are candidate moves, and a stream is read as the aggregate of its first n
values.

**Every move is tried (Dec 10).** A move goes on the tactic's try list at once, even at 0 uses. All the moves in the register, candidates at 0 uses included, are on `try_moves`' list; the
untried ones sit low and climb as their counts grow. No move stays off the list for being new.

**The veneer (Dec 10).** A veneer is a name and the Lean thing it stands for: a very thin layer over the core
function. `zip` and `scan` are our names over Lean's list functions, with the operation as the combining step. A list
function that doesn't use the operation keeps Lean's own name (`List.map`, `List.filter`, `List.flatMap`), and what other
languages call a fold or a reduce is here a chain's aggregate, so neither has a second name. The facts that tie the list
functions to the operation:
`map_aggregate_of_any_operation` (a map that carries one operation to another, as from one dial to the next, and one identity to the other, can be done before or after composing),
`filter_guard` and `scan_guard` (a property that holds at 0 and survives the operation survives the filter or every
running total), `zip_aggregate` (the aggregate of two lists zipped is the two aggregates composed). From the LINQ survey on 9.2.5.1 (SelectMany),
`aggregate_flatten` and `aggregate_flatMap` say a chain of chains is one chain. In
[`Lean_9_2_5_1__Candidates.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__Candidates.lean),
namespace `Moves.Veneer`.

**Names checked against standard terms (rule).** After the second review round (Dec 14, 2026), another pass over
the names makes sure the language is industry standard, across graphics libraries and other engineering disciplines
as well as the fields of mathematics, and including computer science and physics. Every move and field name is checked against the standard terms of these disciplines, and a name that has a
standard term in one of them follows it, unless the term collides or says less than the name:

- **Mathematics**, with Mathlib's names (the line with Mathlib above still holds);
- **computer science**: programming languages (functional and C#'s LINQ, surveyed on
  [9.2.5.1](9_2_5_1__borrowed-operations/README.md)), SQL and relational algebra, algorithms and data structures;
- **computer graphics**: shader languages (GLSL, HLSL), WebGL and Three.js, splines and animation;
- **physics**;
- **other engineering fields**: signal processing and control first.

Renames from the check wait for review, one at a time, under the naming rules above (precise, unique, formal terms,
no person names, fields before moves, no duplicates). A move's doc comment names the standard term in each discipline
where one exists.

**No monads, on purpose.** The language leaves monads out so it stays readable and
usable by non-specialists. A step that might fail returns an option (`decline`), and a stream is read
as far as asked, as the aggregate of its first n values; nothing needs a monad's bind. Performance tuning waits.

**Long proofs as independent lemmas (guideline, Dec 10).** So that proofs can be checked in parallel, write a long
proof as separate lemmas that do not lean on each other's insides, then one short proof that joins them. Lean, run
from the command line, checks the proofs of separate theorems on several threads (its `Elab.async` option, on by
default there), so independent lemmas are checked side by side; one long proof is checked on one thread. Nothing
async goes into the language itself. `try_moves` could also run its tries in parallel: each try starts from the same
saved state and changes nothing when it fails, so the tries are independent, and the first in list order that closes
the goal would win. That is not built; it waits until speed matters.

## Showcase: known proofs in the moves (Dec 10)

[9.2.5.2](9_2_5_2__showcase/README.md) writes seven known theorems in the moves and sets each beside a plain proof:
three with a picture (odd numbers make squares, Pythagoras by rearrangement, the winding proof of the fundamental
theorem of algebra, the last as a move chain with the analysis as hypotheses) and four standard ones (the geometric
series, Cauchy–Schwarz in the plane, AM–GM, √2). The moves help in five; in AM–GM and √2 they help nowhere, and
Cauchy–Schwarz comes out longer than the plain proof. Those three name the missing moves: **drop a part**,
**discriminant reading** and **descent**. Slide, zoom, unwrap and morph, built the same day from the Three.js round,
are on [9.2.5.1](9_2_5_1__borrowed-operations/README.md).

Later on Dec 10 the three missing moves were built as **drop**, **discriminate** and **descent**,
and they close all three gaps: AM–GM becomes one line, √2 nine lines against sixteen, Cauchy–Schwarz split, relative
turn, drop. **Hull**, **push** and **bisect** from the spline and alternatives surveys were built next; push already
turns one of the fundamental theorem's hypotheses into a leash. Both rounds have pictures on their pages.

## Rules versions (Dec 11)

These are the versions of RCL, the move set (working name).

Each proof on the index should say which rules version it used (Dec 11, 2026). So the move set has its own version,
separate from the repo's release version:

- **0.1** (Dec 9): the sixteen moves in the table above.
- **0.2** (Dec 10): shortcuts, every candidate built with a use count, level and kind, the is_/yield_ names, and the
  showcase candidates.
- **1.0** (Dec 10): the ten promotions above; the first time the set was settled on purpose.
- **1.1** (Dec 11): yield loops (renamed yield period divides size on review, Dec 11) promoted, after two unrelated proofs used it (Euler's theorem by loops and Fermat by
  necklaces, pages 9.2.5.3.5 and 9.2.5.3.6).
- **1.2** (Dec 11): yield least (renamed yield minimum witness on review, Dec 11, 2026) promoted, after three unrelated proofs used it (a prime factor of n, Euler's theorem
  by loops and Bézout's identity, pages 9.2.5.3 and 9.2.5.3.5 and 9.2.5.3.7).
- **1.3** (Dec 11): yield diagonal miss (renamed yield diagonal missing row witness on review, Dec 11, 2026) promoted, after three famous results used it (Cantor's theorem, Russell's
  paradox and the halting problem, pages 9.2.5.3.8, 9.2.5.3.9 and 9.2.5.3.11).
- **2.0** (Dec 12): the line with Mathlib. On review, 39 moves that copy or
  thinly wrap a Lean or Mathlib lemma left the register; seven proofs in moves were reworked off them
  ([MOVES-VS-MATHLIB.md](../../../docs/MOVES-VS-MATHLIB.md)).
- **next**: candidates not yet promoted (yield zero count by pointwise closeness within quarter turn, yield equal composition power and power mod prime, yield prime divides
  combination count, view as reflected, yield collision witness pair, yield power curve above tangent line, yield alternating sum
  between zero and first term, yield lower bound by reverse triangle, yield upper bound of limit by every lower bracket end, yield lower bound of limit by every upper bracket end, yield equal by shared point at every step, yield equal by close points at every step, and the rest of the register's candidates), waiting for a promotion.

Each proof written in moves carries the version it was written under in the
[proof index](../../../docs/PROOF-INDEX.md#rules-versions), with any candidates it leans on after a +. Moves promoted and candidates added since 1.0 wait for review in [docs/MOVES-REVIEW.md](../../../docs/MOVES-REVIEW.md). The second review round (Dec 14, 2026: the area rules from the Γ work, the older candidates and the names that came before the naming rules) is applied on main (five landings, all in on Dec 14, 2026), so every move in the register now has a verdict; its verdicts and their status are in the round 2 table on that page, and each renamed move's doc comment keeps a "Was:" line with its old name. The list,
with commits and register counts, lives in [docs/moves-versions.tsv](../../../docs/moves-versions.tsv); a new
version is added there when a round of promotions lands.

## Every move, its use count and an example (generated)

Rule (Dec 10, 2026): a use count is built in, counting how many times proofs depend on each step, and it drives what
the tactics try first; each move also has an example, so people see the expected syntax. The register is
[`Lean_9_2_5__MoveExamples.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveExamples.lean): one
line per move and one example Lean checks. [`tools/move_counts.py`](../../../tools/move_counts.py) counts uses and
writes this table and the order `try_moves` follows; CI fails if either is stale. Every move is on the try-list,
candidates with no uses included, since use shows itself only over time; new moves sit low and climb as
they get used. **Four lists.** The tables below follow the last three columns of
[docs/move-labels.tsv](../../../docs/move-labels.tsv): the core language (facts about an expression you can build), recipes
(a core move with its settings filled in), named theorems and views, and general tools. A new move needs a row there.

**Call sites** count every call of the move's Lean names across the library's files, however the call is written, comments and
declarations left out; **real proofs** are the theorems and lemmas among them (examples, definitions and tactics left
out). A move can have several Lean names: its general theorem and its everyday settings. So most of regroup's calls are to its two
halves (`aggregate_append`, `aggregate_perm`), and most of collapse's to its dial-0 setting (`rsum_telescope`), not to the general
theorem. Both are counted on every build, and the same numbers go into the Uses column of
[docs/MOVES-REVIEW.md](../../../docs/MOVES-REVIEW.md) (Dec 12, 2026: the usage counts go on the
index, added automatically). The try order follows call sites.

**Levels (Dec 10).** As Three.js sits over the WebGL under it, each step can be at a lower or a higher level, and
there should be a way to tell which. Each move's
level is read off the Lean text, not set by hand: level 0 is a move built on no other move, only on the operation
itself; otherwise a move sits one above the highest move its theorems, tactic or definitions mention. The "Built on"
column names those moves. The levels say how each move is proved here, so the operation's own rules (compose rules),
proved through the lift, sit above the lift; the lift, fold, regroup, setting the stretch aside, `constructive_ac` and the
other level-0 moves are the floor. On Dec 10 the levels run from 0 to 4: `yield_equal_aggregates_by_equal_affine_maps`, `by_slopes` and the guard family
(`filter_guard`, `scan_guard`, `clamp`) are the highest.
The model is Three.js over WebGL: Three.js gives simple objects (a mesh, a camera) built from WebGL's lower calls, and
our level-0 moves play WebGL's part.

**A picture you can work (intuition, Dec 10).** Proofs could be something with a graphical user interface. Recorded in [docs/INTUITIONS.md](../../../docs/INTUITIONS.md); not built. Prior
art: Lean 4's ProofWidgets library draws pictures and controls inside the editor, so a move could one day show its
camera or its helix while the proof is written.

<!-- moves:begin (written by tools/move_counts.py) -->

### The core language

Each one is a fact about an expression you can build, grouped by the expression. [Page 9.2.5.9](9_2_5_9__core/README.md) shows the expressions underneath.

| About | Move | Kind | Status | Real proofs | Call sites | Level | Built on | Example (the expected syntax) |
|---|---|---|---|---|---|---|---|---|
| composition | yield slope of composition equal product of slopes | query | move | 67 | 77 | 0 | the operation alone | `example (k a b : Int) : (view_as_affine_map k a ⊚ view_as_affine_map k b).slope = (1 + k * a) * (1 + k * b) := by rw [yield_slope_of_composition_equal_product_of_slopes, slope_view_as_affine_map, slope_view_as_affine_map] example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := CircleOp.slope_of_circK_equal_product_of_slopes k a b` |
| composition | view as scaled | camera | candidate | 16 | 16 | 0 | the operation alone | `example (a b : Fin 2 → Int) : (fun i => 2 * circK 6 (a i) (b i)) = fun i => circK 3 (2 * a i) (2 * b i) := view_as_scaled_uniform (fun _ => 6) (fun _ => 3) a b 2 (fun _ => by decide) example (a b : Int) : 2 * circK 6 a b = circK 3 (2 * a) (2 * b) := CircleOp.circK_rescale 6 3 2 a b (by decide)` |
| composition | yield composition with absorbing element equal absorbing element | query | move | 13 | 13 | 1 | view as affine map | `example (k a b : Int) (h : (view_as_affine_map k a).slope = 0) : circK k a b = a ∧ circK k b a = a := yield_composition_with_absorbing_element_equal_absorbing_element h b example (k a : Moves.Fraction) (hk : k ≠ 0) : (view_as_affine_map k a).apply (-1 / k) = -1 / k := Moves.Borrowed.yield_composition_with_absorbing_element_equal_absorbing_element_at_wall k a hk` |
| composition | view as affine map | camera | move | 6 | 8 | 0 | the operation alone | `example (k a b : Int) : view_as_affine_map k (circK k a b) = view_as_affine_map k a ⊚ view_as_affine_map k b := view_as_affine_map_compose k a b` |
| composition | yield equal aggregates by equal affine maps | camera | tactic | 0 | 7 | 0 | the operation alone | `example (k c d v : Int) : circK k (circK k v c) d = circK k v (circK k c d) := by yield_equal_aggregates_by_equal_affine_maps` |
| composition | view as composed affine maps | both | tactic | 1 | 3 | 0 | the operation alone | `example (k a b : Int) : (view_as_affine_map k (circK k a b)).slope = (view_as_affine_map k a).slope * (view_as_affine_map k b).slope := by view_as_composed_affine_maps example (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by view_as_composed_affine_maps slopes` |
| composition | yield equal numbers by equal affine maps | camera | move | 2 | 2 | 1 | view as affine map | `example (k a b : Int) (h : view_as_affine_map k a = view_as_affine_map k b) : a = b := yield_equal_numbers_by_equal_affine_maps h` |
| composition | view as composition normal form | camera | tactic | 0 | 1 | 0 | the operation alone | `example (a b : Int) : circ a b = circK 1 a b := by view_as_composition_normal_form` |
| composition | yield composition monotone in both inputs | query | candidate | 0 | 1 | 0 | the operation alone | `-- Setting: fractions (P := ofLinearOrder, "not negative" is 0 ≤ x) on a nonnegative dial with nonnegative inputs, -- where both slopes are at least 1. example (k a₁ a₂ b₁ b₂ : Moves.Fraction) (hk : 0 ≤ k) (ha : 0 ≤ a₁) (hb : 0 ≤ b₁) (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) : circK k a₁ b₁ ≤ circK k a₂ b₂ := by have m : (0 : Moves.Fraction) ≤ circK k a₂ b₂ - circK k a₁ b₁ := yield_composition_monotone_in_both_inputs Moves.Limits.NonnegPart.ofLinearOrder (show (0 : Moves.Fraction) ≤ 1 + k * a₁ by have : 0 ≤ k * a₁ := yield_product_keeps_sign_above_zero .weak hk ha; constructive_linarith) (show (0 : Moves.Fraction) ≤ 1 + k * b₂ by have : 0 ≤ k * b₂ := yield_product_keeps_sign_above_zero .weak hk (show 0 ≤ b₂ by constructive_linarith) constructive_linarith) (show (0 : Moves.Fraction) ≤ a₂ - a₁ by constructive_linarith) (show (0 : Moves.Fraction) ≤ b₂ - b₁ by constructive_linarith) constructive_linarith` |
| chain | yield aggregate relation by stepwise relation | query | candidate | 44 | 44 | 0 | the operation alone | `-- Example (setting: the property "even", kept by composing on dial 2): even numbers compose to an even number. example (l : List Int) (h : ∀ a ∈ l, a % 2 = 0) : (chain 2 l).aggregate % 2 = 0 := by have c := yield_aggregate_relation_by_stepwise_relation (op := circK 2) (e := 0) (.ofProperty (fun a : Int => a % 2 = 0) rfl fun a b ha hb => by show circK 2 a b % 2 = 0 rw [circK_eq_add_add_mul, Int.mul_assoc, Int.add_mul_emod_self_left, Int.add_emod, ha, hb]; rfl) (fun a => a) (fun _ => ()) l h rwa [List.map_id'] at c` |
| chain | yield end equal start composed with aggregate of steps | query | candidate | 36 | 43 | 1 | yield aggregate relation by stepwise relation, yield start composed with aggregate equal aggregate composed with end by stepwise intertwining | `-- Example (dial 1, growth): from 1 to 3 to 7 by steps of 1, since 1 ∘₁ 1 = 3 and 1 ∘₁ 3 = 7. example : circK (1 : Int) 1 (chain 1 ((List.range 2).map fun _ => 1)).aggregate = 7 := yield_end_equal_start_composed_with_aggregate_of_steps (fun _ => 1) (fun i => [1, 3, 7].getD i 0) 2 (by decide)` |
| chain | yield aggregate equal by regrouped composition | query | candidate | 28 | 34 | 0 | the operation alone | `-- Example (dial 2): compose [1, 2] and [3], then compose the two aggregates; the order inside the list does not matter. example : (chain (2 : Int) [3, 1, 2]).aggregate = (chain 2 [(chain 2 [1, 2]).aggregate, (chain 2 [3]).aggregate]).aggregate := yield_aggregate_equal_by_regrouped_composition (blocks := [[1, 2], [3]]) (by decide)` |
| chain | yield start composed with aggregate equal aggregate composed with end by stepwise intertwining | query | candidate | 11 | 11 | 0 | the operation alone | `-- Example (joining words, where order matters): "ab" in front of "cab", "cab" and "cab" in front of "c", carried over by "ab". example : ["a", "b"] ++ (Chain.mk (· ++ ·) [] ((List.range 2).map fun _ => ["c", "a", "b"])).aggregate = (Chain.mk (· ++ ·) [] ((List.range 2).map fun _ => ["a", "b", "c"])).aggregate ++ ["a", "b"] := yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining _ _ (fun _ => ["a", "b"]) 2 fun _ _ => rfl` |
| layers | yield layer aggregate of steps equal dial power times iterated sum | query | candidate | 7 | 11 | 0 | the operation alone | `example (k : Int) (u v : Bool → Int) : (Moves.Layers.layerAggregatesOfSteps k [u, v]).face false true = k * (u false * v true) := by refine (Moves.Layers.yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum k [u, v] false [true]).trans ?_ show k ^ (0 + 1) * ((0 + v false * 0) + u false * (0 + v true * 1)) = _ rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero]; constructive_ring` |
| layers | yield commutator of layer aggregates equal cross product of lengths | query | candidate | 2 | 2 | 0 | the operation alone | `example (k : Int) (a b : Moves.Layers.LayerAggregates Int Bool) : (Moves.Layers.LayerAggregates.compose k a b).face false true - (Moves.Layers.LayerAggregates.compose k b a).face false true = k * cross (a.length false, a.length true) (b.length false, b.length true) := Moves.Layers.yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths k a b false true` |
| layers | yield layer aggregates equal composition of layer aggregates split at point | query | candidate | 2 | 2 | 0 | the operation alone | `example (C : Moves.Layers.Curve Bool (0 : Moves.Fraction) 2) (h1 : (0 : Moves.Fraction) ≤ 1) (h2 : (1 : Moves.Fraction) ≤ 2) : C.layerAggregates = Moves.Layers.LayerAggregates.compose 1 (C.part OrderedFieldFacts.le_refl h1 h2).layerAggregates (C.part h1 h2 OrderedFieldFacts.le_refl).layerAggregates := Moves.Layers.Curve.yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point C h1 h2` |
| layers | yield opposite faces and step corners equal product of lengths | query | candidate | 1 | 1 | 1 | yield aggregate relation by stepwise relation | `example (k : Int) (l : List (Bool → Int)) : (Moves.Layers.layerAggregatesOfSteps k l).face false true + (Moves.Layers.layerAggregatesOfSteps k l).face true false + k * (chain 0 (l.map fun v => v false * v true)).aggregate = k * ((Moves.Layers.layerAggregatesOfSteps k l).length false * (Moves.Layers.layerAggregatesOfSteps k l).length true) := Moves.Layers.yield_opposite_faces_and_step_corners_equal_product_of_lengths k l false true` |
| limit | yield equal by close points at every step | query | candidate | 74 | 77 | 0 | the operation alone | `example (x : Moves.Limits.Bracket Moves.Fraction) : x ≈ x := Moves.Limits.Bracket.yield_equal_by_close_points_at_every_step x x fun n ε hε => ⟨x.lo n, x.lo n, Moves.Limits.Bracket.holds_lo x n, Moves.Limits.Bracket.holds_lo x n, by constructive_arith, by constructive_arith⟩` |
| limit | yield bound of limit by every bracket end | query | candidate | 28 | 52 | 0 | the operation alone | `example : Moves.Limits.e ≤ Moves.Limits.Bracket.ofRat (3 : Moves.Fraction) := Moves.Limits.Bracket.yield_bound_of_limit_by_every_bracket_end .below _ 3 (fun n => yield_weak_bound_from_strict_bound (CircleOp.E.s_lt_three (n + 1)))` |
| limit | yield area to end within tail bound of area to infinity | query | candidate | 21 | 31 | 0 | the operation alone | `-- (used on page 9.2.5.4.29: Γ's area out to 1 + j is within its tail of Γ at fractions) example (n Q j : Nat) : Moves.Limits.GammaFractions.fracArea (α := Moves.Fraction) n Q j ≤ Moves.Limits.Bracket.add (Moves.Limits.GammaFractions.fracOutward n Q).toInfinity (Moves.Limits.Bracket.ofRat ((Moves.Limits.GammaFractions.fracOutward n Q).tail j)) := (Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity (Moves.Limits.GammaFractions.fracOutward n Q) j).1` |
| limit | yield area to infinity equal by shrinking bound | query | candidate | 11 | 11 | 1 | yield area to end within tail bound of area to infinity | `example : Moves.Limits.ToInfinity.expNegOutward.toInfinity ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) := Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound _ _ (fun j => ⟨Moves.Limits.Bracket.le_trans (Moves.Limits.ToInfinity.expNegArea_near_one (α := Moves.Fraction) j).1 (Moves.Limits.Bracket.add_le_add (Moves.Limits.Bracket.le_refl _) (fun _ => by show Moves.Limits.ToInfinity.expNegTailBound j ≤ 2 * Moves.Limits.ToInfinity.expNegTailBound j have := Moves.Limits.ToInfinity.expNegTailBound_nonneg (α := Moves.Fraction) j; constructive_arith)), Moves.Limits.Bracket.le_trans (Moves.Limits.ToInfinity.expNegArea_near_one (α := Moves.Fraction) j).2 (Moves.Limits.Bracket.add_le_add (Moves.Limits.Bracket.le_refl _) (fun _ => by show Moves.Limits.ToInfinity.expNegTailBound j ≤ 2 * Moves.Limits.ToInfinity.expNegTailBound j have := Moves.Limits.ToInfinity.expNegTailBound_nonneg (α := Moves.Fraction) j; constructive_arith))⟩) example (n Q : Nat) : (Moves.Limits.GammaFractions.fracOutward (α := Moves.Fraction) (n + Q + 1) Q).toInfinity ≈ Moves.Limits.Bracket.scale (Moves.Limits.GammaStep.frac n Q) (Moves.Limits.GammaFractions.fracOutward n Q).toInfinity := Moves.Limits.ToInfinity.yield_area_to_infinity_equal_by_shrinking_bound _ _ (Moves.Limits.GammaStep.stepBound n Q) (Moves.Limits.GammaStep.stepBound_small n Q) (fun j => Moves.Limits.GammaStep.fracArea_step_within n Q j)` |
| limit | yield limit of composition equal composition of limits | query | candidate | 1 | 1 | 0 | the operation alone | `-- Example (setting: fractions, dial 1): a within one hundredth of 1 and b within one hundredth of 2 (\|a\| ≤ 2, \|2\| ≤ 2) -- give a ∘₁ b within 1/100 + 1/100 + 1·(2·(1/100) + 2·(1/100)), six hundredths, of 1 ∘₁ 2 = 5. example (a b : Moves.Fraction) (ha : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (a - 1) (1 / 100)) (hb : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (b - 2) (1 / 100)) (haM : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost a 2) : Moves.Limits.NonnegPart.ofLinearOrder.sizeAtMost (circK 1 a b - circK 1 1 2) (1 / 100 + 1 / 100 + 1 * (2 * (1 / 100) + 2 * (1 / 100))) := yield_limit_of_composition_equal_composition_of_limits Moves.Limits.NonnegPart.ofLinearOrder (h := (1 / 2 : Moves.Fraction)) (by decide +kernel) (by show (0 : Moves.Fraction) ≤ 1 - 1 ∧ (0 : Moves.Fraction) ≤ 1 + 1; decide +kernel) ha hb haM (by show (0 : Moves.Fraction) ≤ 2 - 2 ∧ (0 : Moves.Fraction) ≤ 2 + 2; decide +kernel)` |
| pieces | partition into level sets | query | candidate | 0 | 0 | 0 | the operation alone | `-- Example (setting: the 5 × 5 grid, key x² + y²): fixing the squared radius slices the grid into six circles. example : (Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5).map (fun U => (Moves.LevelSets.grid5.filter U).length) = [1, 4, 4, 4, 8, 4] := by decide` |
| pieces | restrict to cover | camera | candidate | 0 | 0 | 0 | the operation alone | `-- Example: every piece of a restriction holds the whole's values (here the height x + y), read on its own patch. example (cover : List (Int × Int → Bool)) (p : Moves.LevelSets.Piece (Int × Int) Int) (hp : p ∈ Moves.LevelSets.restrict_to_cover cover (fun q => q.1 + q.2)) : p.localSection = fun q => q.1 + q.2 := Moves.LevelSets.restrict_to_cover_keeps_values cover _ hp` |
| pieces | is agreeing on overlaps | query | candidate | 0 | 0 | 0 | the operation alone | `-- Example (setting: the left half x ≤ 0 and the right half x ≥ 0 of the grid, overlapping on x = 0): they agree there. example : Moves.LevelSets.is_agreeing_on_overlaps [(⟨fun p => decide (p.1 ≤ 0), fun p => p.1 * p.1 + p.2⟩ : Moves.LevelSets.Piece (Int × Int) Int), ⟨fun p => decide (0 ≤ p.1), fun p => p.1 * p.1 + p.2⟩] Moves.LevelSets.grid5 = true := by decide` |
| pieces | glue pieces | camera | candidate | 0 | 0 | 1 | restrict to cover | `-- Example: restrict the height x + y to the circles, glue it back, and read it at (1, 2): 3, the height itself. example : Moves.LevelSets.glue_pieces (Moves.LevelSets.restrict_to_cover (Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5) (fun q : Int × Int => q.1 + q.2)) 0 (1, 2) = 3 := by decide` |
| pieces | yield glued whole agrees with every piece | query | candidate | 0 | 0 | 2 | is agreeing on overlaps, glue pieces | `-- Example: two pieces that agree on overlaps; the glued whole matches the second piece wherever it covers. example (ps : List (Moves.LevelSets.Piece Int Int)) (xs : List Int) (h : Moves.LevelSets.is_agreeing_on_overlaps ps xs = true) (x : Int) (hx : x ∈ xs) (p : Moves.LevelSets.Piece Int Int) (hp : p ∈ ps) (hpx : p.patch x = true) : Moves.LevelSets.glue_pieces ps 0 x = p.localSection x := Moves.LevelSets.yield_glued_whole_agrees_with_every_piece ps xs 0 h hx hp hpx` |

### Recipes

A core move with its settings filled in, kept under its own name because proofs call it.

| Recipe of | Move | Kind | Status | Real proofs | Call sites | Level | Built on | Example (the expected syntax) |
|---|---|---|---|---|---|---|---|---|
| yield aggregate equal by regrouped composition | yield equal area of sum and sum of areas | query | candidate | 3 | 4 | 3 | yield equal by close points at every step, yield area equal by antiderivative | `theorem slope_two_x_zero_one : Moves.Limits.Integral.SlopeBound (fun x : Moves.Fraction => x + x) 0 1 2 := by intro x y _ hxy _ show y + y - (x + x) ≤ 2 * (y - x) ∧ x + x - (y + y) ≤ 2 * (y - x) constructor <;> constructive_linarith example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x + x) 0 1 2 (by decide +kernel) (by decide +kernel) slope_two_x_zero_one ≈ Moves.Limits.Bracket.add (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_x_zero_one) (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_x_zero_one) := Moves.Limits.IntegralRules.yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ _ example : ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).add (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel))).area (by decide +kernel) ≈ Moves.Limits.Bracket.add ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel)) ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel)) := Moves.Limits.NumberCurveRules.yield_equal_area_of_sum_and_sum_of_areas _ _ _` |
| yield aggregate equal by regrouped composition | yield aggregate equal by levelwise composition | query | candidate | 1 | 3 | 1 | partition into level sets | `-- Example (setting: dial 1, the heights x + y on the grid, sliced into circles): total circle by circle. example : (chain (1 : Int) (Moves.LevelSets.grid5.map (fun p => p.1 + p.2))).aggregate = (chain 1 ((Moves.LevelSets.partition_into_level_sets Moves.LevelSets.radiusSq Moves.LevelSets.grid5).map (fun U => (chain 1 ((Moves.LevelSets.grid5.filter U).map (fun p => p.1 + p.2))).aggregate))).aggregate := Moves.LevelSets.yield_aggregate_equal_by_levelwise_composition 1 Moves.LevelSets.radiusSq _ Moves.LevelSets.grid5` |
| yield aggregate equal by regrouped composition | yield aggregate zero by undoing permutation | query | candidate | 1 | 1 | 1 | yield aggregate equal by regrouped composition | `-- Example (recipe, a sign-reversing permutation on dial 0): 1, 2, −1, −2 with x ↦ −x, which swaps the two halves of -- the list: the total is 0. example : (chain 0 ([1, 2, -1, -2].map fun x : Moves.Fraction => x)).aggregate = 0 := Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation 0 [1, 2, -1, -2] (fun x => -x) (List.perm_append_comm (l₁ := [(-1 : Moves.Fraction), -2]) (l₂ := [1, 2])) (fun x => x) (fun x _ => by rw [CircleOp.circK_weight_zero]; constructive_ring) (fun h => by rw [CircleOp.circK_weight_zero] at h; constructive_linarith) -- Example (recipe, undo pairs on dial 1 with slopes above zero): 1 and −1/2 undo each other, 1 − 1/2 − 1/2 = 0, -- with slopes 2 and 1/2; the reshuffle x ↦ 1/2 − x swaps them, so they compose to 0. example : (chain 1 ([1, -1 / 2].map fun x : Moves.Fraction => x)).aggregate = 0 := Moves.LevelSets.yield_aggregate_zero_by_undoing_permutation 1 [1, -1 / 2] (fun x => 1 / 2 - x) (by decide +kernel) (fun x => x) (fun x hx => by rcases List.mem_cons.mp hx with rfl \| hx · decide +kernel · rw [List.mem_singleton.mp hx]; decide +kernel) (Moves.LevelSets.aggregate_self_compose_zero_forces_zero_of_slopes_pos 1 _ (fun x hx => by rcases List.mem_cons.mp hx with rfl \| hx · decide +kernel · rw [List.mem_singleton.mp hx]; decide +kernel))` |
| yield aggregate relation by stepwise relation | yield area monotone in curve | query | candidate | 17 | 26 | 3 | yield equal iterated areas by swapping order, yield product monotone in one input, view as directions by removing positive scale factors, yield area equal by antiderivative | `example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x * x) 0 1 2 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_sq_zero_one ≤ Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_x_zero_one := Moves.Limits.IntegralRules.yield_area_monotone_in_curve_of_fraction_curves (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (fun x hx hx1 => by have := yield_product_monotone_in_one_input .weak .first hx1 hx simp only [ProductInput.withFactor] at this; grind) example : (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel) ≤ (Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).shift.area (by decide +kernel) := Moves.Limits.NumberCurveRules.yield_area_monotone_in_curve _ _ _ (fun t ht => ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).value_shift t ht).2)` |
| yield aggregate relation by stepwise relation | yield equal area of scaled curve and scaled area | query | candidate | 12 | 14 | 3 | yield area to end within tail bound of area to infinity, yield equal by close points at every step, view as directions by removing positive scale factors, yield area to infinity equal by shrinking bound, yield area equal by antiderivative | `theorem slope_three_x_zero_one : Moves.Limits.Integral.SlopeBound (fun x : Moves.Fraction => 3 * x) 0 1 3 := by intro x y _ hxy _ show 3 * y - 3 * x ≤ 3 * (y - x) ∧ 3 * x - 3 * y ≤ 3 * (y - x) constructor <;> constructive_linarith example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => 3 * x) 0 1 3 (by decide +kernel) (by decide +kernel) slope_three_x_zero_one ≈ Moves.Limits.Bracket.scale 3 (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_x_zero_one) := Moves.Limits.IntegralRules.yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ example : ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).scale 3).area (by decide +kernel) ≈ Moves.Limits.Bracket.scale 3 ((Moves.Limits.NumberCurves.expNegCurve (1 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel)) := Moves.Limits.NumberCurveRules.yield_equal_area_of_scaled_curve_and_scaled_area _ _ _` |
| yield aggregate relation by stepwise relation | yield affine map of composition power equal iterated affine map | camera | move | 2 | 2 | 1 | view as affine map | `example (k a : Int) (n : Nat) : view_as_affine_map k (wpow k a n) = Aff.iter (view_as_affine_map k a) n := yield_affine_map_of_composition_power_equal_iterated_affine_map k a n` |
| yield aggregate relation by stepwise relation | yield zero product property of aggregate | query | candidate | 1 | 2 | 1 | yield aggregate relation by stepwise relation | `example (a b c : Int) (h : 1 + 2 * b = 0) : 1 + 2 * (chain 2 [a, b, c]).aggregate = 0 := (yield_zero_product_property_of_aggregate (fun x y => Int.mul_eq_zero.mp) (by decide) _).mpr ⟨b, by simp, h⟩` |
| yield aggregate relation by stepwise relation | yield aggregate bound by stepwise bound | query | candidate | 2 | 2 | 1 | yield aggregate relation by stepwise relation | `-- Example (setting: fractions, dial 1, compounding): up to one tenth, then up to one fifth, is at most 0.32 in all. example : (0 : Moves.Fraction) ≤ (chain 1 ([((1 : Moves.Fraction) / 20, (1 : Moves.Fraction) / 10), (1 / 10, 1 / 5)].map Prod.snd)).aggregate - (chain 1 ([((1 : Moves.Fraction) / 20, (1 : Moves.Fraction) / 10), (1 / 10, 1 / 5)].map Prod.fst)).aggregate := yield_aggregate_bound_by_stepwise_bound Moves.Limits.NonnegPart.ofLinearOrder 1 _ (by intro p hp show (0 : Moves.Fraction) ≤ p.2 - p.1 ∧ (0 : Moves.Fraction) ≤ 1 + 1 * p.1 ∧ (0 : Moves.Fraction) ≤ 1 + 1 * p.2 revert p hp; decide +kernel) -- Example (setting: bracket numbers, dial 0, the Stirling gaps d(n) = log n! − (n + ½)·log n + n against the ceiling -- staircase 1/(12n)): over any run of steps, d(n) ≤ d(n + m) + (1/(12n) − 1/(12(n + m))); here n = 1, m = 3. example := Moves.Limits.StirlingRemainder.gap_run_above (α := Moves.Fraction) 0 3` |
| yield aggregate relation by stepwise relation | yield winding number of loop raised to power equal power times winding number | camera | candidate | 1 | 1 | 1 | yield equal winding numbers by pointwise closeness within quarter turn | `example (p m : Int) (n : Nat) (P : Nat → Int) (h : ∀ i < n, Small p (m * shortStep p (P ((i + 1) % n) - P (i % n)))) : turnSum p n (fun i => m * P i) = m * turnSum p n P := Moves.Curves.yield_winding_number_of_loop_raised_to_power_equal_power_times_winding_number P h` |
| yield aggregate relation by stepwise relation | yield probabilistic sum stays in unit interval | query | candidate | 0 | 0 | 1 | yield product keeps sign above zero | `example (l : List Moves.Fraction) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) : 0 ≤ (chain (-1) l).aggregate ∧ (chain (-1) l).aggregate ≤ 1 := guard_aggregate yield_probabilistic_sum_stays_in_unit_interval l hl` |
| yield area to end within tail bound of area to infinity | yield square of area to infinity equal by shrinking bound | query | shortcut | 5 | 5 | 2 | yield area to end within tail bound of area to infinity, view as directions by removing positive scale factors | `-- Example (setting: the bell e^(−u²)): its area out to infinity, squared, is π/4, so Γ(1/2)² = π. example := Moves.Limits.GammaHalfSquare.gamma_half_squared_equal_pi (α := Moves.Fraction)` |
| yield area to end within tail bound of area to infinity | yield area to infinity within dominating area to infinity | query | candidate | 1 | 1 | 1 | yield area to end within tail bound of area to infinity | `-- Example (setting: the remainder of Watson's lemma, held by the error curve K·t^(λ+N−1)·e^(−xt)): its area out to -- infinity lies between minus and plus K·x^(−(λ+N))·Γ(λ+N), rung 7 of the Lee–Yang bound ladder. example (W : Moves.Limits.WatsonError.LaplaceExpansionSetting Moves.Fraction) (F : Moves.Limits.WatsonError.HalfLineCurve Moves.Fraction) (hF : W.Hugs F) := Moves.Limits.WatsonError.yield_area_to_infinity_within_dominating_area_to_infinity (Moves.Limits.WatsonError.LaplaceExpansionSetting.remainder hF)` |
| yield end equal start composed with aggregate of steps | yield area equal by antiderivative | query | candidate | 18 | 19 | 2 | yield equal by close points at every step, view as directions by removing positive scale factors | `theorem slope_one_zero_two : Moves.Limits.Integral.SlopeBound (fun _ : Moves.Fraction => 1) 0 2 0 := by intro x y _ _ _; constructor <;> constructive_arith example : Moves.Limits.Integral.areaUnder (fun _ : Moves.Fraction => 1) 0 2 0 (by decide +kernel) (by decide +kernel) slope_one_zero_two ≈ Moves.Limits.Bracket.ofRat ((fun x : Moves.Fraction => x) 2 - (fun x : Moves.Fraction => x) 0) := Moves.Limits.Integral.yield_area_equal_by_antiderivative_of_fraction_curve (by decide +kernel) (by decide +kernel) slope_one_zero_two (fun x => x) (M := 0) (by decide +kernel) (fun x y _ _ _ => by constructor <;> constructive_arith)` |
| yield end equal start composed with aggregate of steps | yield equal winding numbers by pointwise closeness within quarter turn | query | move | 5 | 6 | 0 | the operation alone | `example (p : Int) (n : Nat) (P Q : Nat → Int) (hp : 0 < p) (hP : Fine p n P) (hQ : Fine p n Q) (hL : CloseWithinQuarterTurn p n P Q) : turnSum p n Q = turnSum p n P := yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn hp hP hQ hL` |
| yield end equal start composed with aggregate of steps | yield corner sum within widest step times total rise | query | candidate | 4 | 4 | 0 | the operation alone | `-- Stairs up the line y = 2x with no step wider than 1: the corners fit in a box 1 wide and as tall as the line's rise. example (c x : Nat → Rat) (m : Nat) (hx : ∀ t, t < m → x (t + 1) - x t ≤ 1) (up : ∀ t, t < m → 2 * x t ≤ 2 * x (t + 1)) (hc : ∀ t, t < m → -((x (t + 1) - x t) * (2 * x (t + 1) - 2 * x t)) ≤ c t ∧ c t ≤ (x (t + 1) - x t) * (2 * x (t + 1) - 2 * x t)) : -(1 * (2 * x m - 2 * x 0)) ≤ CircleOp.E.rsum c m ∧ CircleOp.E.rsum c m ≤ 1 * (2 * x m - 2 * x 0) := Moves.Layers.yield_corner_sum_within_widest_step_times_total_rise (V := fun t => 2 * x t) hx up hc` |
| yield end equal start composed with aggregate of steps | yield zero count by pointwise closeness within quarter turn | query | candidate | 0 | 1 | 3 | yield equal winding numbers by pointwise closeness within quarter turn, yield winding number of product equal sum of winding numbers | `example : Moves.RoucheZeros.lf.countP (fun r => Moves.RoucheZeros.winding 64 Moves.Rouche.sq64 r = 8) = 2 := by open Moves.RoucheZeros in rw [yield_zero_count_by_pointwise_closeness_within_quarter_turn (n := 64) (z := Moves.Rouche.sq64) (lf := lf) (lg := lg) cached_sq64_sampled_finely_for_P_lf cached_sq64_sampled_finely_for_P_lg cached_sq64_P_lf_to_P_lg_squared_gap_under_half cached_sq64_misses_roots_of_lf cached_sq64_misses_roots_of_lg cached_sq64_sampled_finely_round_roots_of_lf cached_sq64_sampled_finely_round_roots_of_lg cached_sq64_sampled_finely_for_partial_products_of_lf cached_sq64_sampled_finely_for_partial_products_of_lg cached_sq64_winds_round_each_root_of_lf_once_or_not cached_sq64_winds_round_each_root_of_lg_once_or_not] exact cached_sq64_winds_round_two_roots_of_lg` |

### Named theorems and views

Facts people look up by name, built with the language.

| About | Move | Kind | Status | Real proofs | Call sites | Level | Built on | Example (the expected syntax) |
|---|---|---|---|---|---|---|---|---|
| affine map | yield aggregate equal weighted sum of elementary symmetric polynomials | query | shortcut | 5 | 5 | 0 | the operation alone | `example (k : Int) (l : List Int) : (chain k l).aggregate = layers k l l.length := yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials k l` |
| affine map | yield commutator equal translation by cross product | camera | move | 3 | 5 | 1 | view as affine map | `example (f g : Aff Int) : Aff.comp f g = Aff.comp ⟨1, cross (arrow f) (arrow g)⟩ (Aff.comp g f) := yield_commutator_equal_translation_by_cross_product f g example (k a b : Int) : view_as_affine_map k a ⊚ view_as_affine_map k b = view_as_affine_map k b ⊚ view_as_affine_map k a := yield_commutator_equal_translation_by_cross_product_same_dial k a b` |
| affine map | yield affine maps commute iff cross product is zero | query | shortcut | 1 | 1 | 2 | yield commutator equal translation by cross product | `example (f g : Aff Int) : f ⊚ g = g ⊚ f ↔ cross (arrow f) (arrow g) = 0 := yield_affine_maps_commute_iff_cross_product_is_zero f g` |
| affine map | invariant derivative | query | candidate | 1 | 1 | 1 | view as affine map | `example (p : List Int) (a : Int) : Moves.InvariantDerivative.invariant_derivative 1 p a = (view_as_affine_map 1 a).slope * Moves.InvariantDerivative.polynomial_derivative p a := Moves.InvariantDerivative.invariant_derivative_equal_slope_times_derivative 1 p a` |
| affine map | view as homogeneous coordinates | camera | candidate | 0 | 0 | 0 | the operation alone | `example (f : Aff Int) (c : Int) : applyH f (solveH f c) = (f.slope * c, f.slope) := view_as_homogeneous_coordinates_solve f c` |
| affine map | yield equal composition power and power mod prime | query | candidate | 0 | 0 | 2 | yield affine map of composition power equal iterated affine map | `example (p : Nat) (hp : CircleOp.Cube.IsPrime p) (x : Int) : CircleOp.Cube.MEq p (wpow 1 x p) (x ^ p) := Moves.ProofGolf.Fermat.yield_equal_composition_power_and_power_mod_prime hp x` |
| area | yield equal area and sum of areas split at point | query | candidate | 15 | 17 | 3 | yield equal by close points at every step, yield area equal by antiderivative | `example : Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 1 1 (by decide +kernel) (by decide +kernel) Moves.Limits.Integral.slope_x_zero_one ≈ Moves.Limits.Bracket.add (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) 0 (1 / 3) 1 (by decide +kernel) (by decide +kernel) (Moves.Limits.IntegralRules.slopeBound_left Moves.Limits.Integral.slope_x_zero_one (by decide +kernel))) (Moves.Limits.Integral.areaUnder (fun x : Moves.Fraction => x) (1 / 3) 1 1 (by decide +kernel) (by decide +kernel) (Moves.Limits.IntegralRules.slopeBound_right Moves.Limits.Integral.slope_x_zero_one (by decide +kernel))) := Moves.Limits.IntegralRules.yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve (by decide +kernel) (by decide +kernel) (by decide +kernel) _ example : (Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).area (by decide +kernel) ≈ Moves.Limits.Bracket.add (((Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).restrict 0 1 (by decide +kernel) (by decide +kernel)).area (by decide +kernel)) (((Moves.Limits.NumberCurves.expNegCurve (2 : Moves.Fraction) (by decide +kernel)).restrict 1 2 (by decide +kernel) (by decide +kernel)).area (by decide +kernel)) := Moves.Limits.NumberCurveRules.yield_equal_area_and_sum_of_areas_split_at_point _ (by decide +kernel) (by decide +kernel) -- (used on page 9.2.5.4.33: Γ's area on [1, 3] is its area on [1, 2] plus its area on [2, 3], here at s = 1) example := Moves.Limits.GammaOfNumber.gammaPiece_join (Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (a := 1) (b := 2) (c := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)` |
| area | yield equal area by substitution | query | candidate | 9 | 9 | 3 | view as directions by removing positive scale factors, yield area equal by antiderivative | `-- Example (setting: stretching the ruler by c): Γ's area on [ca, cb] is c^s times the area under t^(s−1)·e^(−ct) on [a, b]. example := @Moves.Limits.GammaWithRate.gamma_piece_equal_scaled_rate_piece -- Example (setting: turning the slope by 1/5): the area under 1/(1 + s²) from 1/5 to 5/12 is the area from 0 to 1/5. example := Moves.Limits.AreaBySubstitution.angle_area_keeps_by_turning (c := (1 / 5 : Moves.Fraction)) (a := 0) (b := 1 / 5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)` |
| area | yield equal area of box heights by squeeze | query | candidate | 8 | 8 | 0 | the operation alone | `-- (used on page 9.2.5.4.26: the flat height 1 on [0, 1] has area 1) example : Moves.Limits.BoxAreas.flatOne.toBoxHeights.area ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) := Moves.Limits.BoxAreas.flatOne_area_equal_one` |
| area | yield close antiderivative of product | query | candidate | 6 | 6 | 1 | yield product keeps sign above zero, yield product monotone in one input | `example : Moves.Limits.Gamma.CloseAntiderivative (fun t : Moves.Fraction => t * t) (fun t => 1 * t + t * 1) 0 1 := Moves.Limits.Gamma.yield_close_antiderivative_of_product (Moves.Limits.Gamma.close_id 0 1) (Moves.Limits.Gamma.close_id 0 1) (BF := 1) (fun t _ _ => by constructor <;> constructive_arith) (Bf := 1) (fun t _ _ => by constructor <;> constructive_arith) (BG := 1) (fun t _ _ => by constructor <;> constructive_arith) (Moves.Limits.Gamma.slope_id 0 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)` |
| area | yield close antiderivative along rising curve | query | candidate | 5 | 5 | 1 | yield product keeps sign above zero, yield product monotone in one input | `example (Q : Nat) (X : Moves.Fraction) (hX : 0 ≤ X) (L : Nat) : Moves.Limits.Gamma.CloseAntiderivative (fun u => -Moves.Limits.expSum (-(u ^ (Q + 1))) (L + 1)) (fun u => -(-Moves.Limits.expSum (-(u ^ (Q + 1))) L) * (((Q : Moves.Fraction) + 1) * u ^ Q)) 0 X := Moves.Limits.ChainRule.yield_close_antiderivative_along_rising_curve (Moves.Limits.Gamma.close_neg (Moves.Limits.Gamma.close_expSum_neg (OrderedFieldFacts.pow_nonneg hX) L)) (Moves.Limits.Gamma.close_pow hX Q) (Moves.Limits.ChainRule.pow_rises X (Q + 1)) (Moves.Limits.ChainRule.pow_mapsInto (Q + 1)) (Moves.Limits.Gamma.slope_pow (Q + 1)) (fun t h1 h2 => by have := Moves.Limits.Gamma.expSum_neg_boundedBy (OrderedFieldFacts.pow_nonneg (n := Q + 1) hX) L t h1 h2 constructor <;> constructive_arith) (Moves.Limits.Gamma.powSlope_nonneg hX (Q + 1)) (Moves.Limits.Gamma.negSumBound_nonneg (OrderedFieldFacts.pow_nonneg hX)) -- Example (recipe, the reciprocal rule: outer curve 1/u, inner curve 1 + s², rising on [0, 1]): 2/(1 + s²) has rate -- −2s·2/(1 + s²)², the rule behind the half-angle walk of the quarter circle. example := Moves.Limits.WallisSinePowers.close_halfAngleRate (α := Moves.Fraction)` |
| area | yield lower box sum at most upper box sum | query | candidate | 4 | 4 | 0 | the operation alone | `-- (used on page 9.2.5.4.26: floors under any cutting stay below ceilings over any other) example {a b s : Moves.Fraction} (H : Moves.Limits.BoxAreas.Heights a b) (L U : List (Moves.Fraction × Moves.Fraction × Moves.Fraction × Moves.Fraction)) (hL : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsFloorOn H) s L) (hU : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsCeilingOn H) s U) (he : Moves.Limits.BoxAreas.pieceEnd s L = Moves.Limits.BoxAreas.pieceEnd s U) : Moves.Limits.BoxAreas.pieceSum s L ≤ Moves.Limits.BoxAreas.pieceSum s U := Moves.Limits.BoxAreas.yield_lower_box_sum_at_most_upper_box_sum H hL hU he` |
| area | yield equal area of number curve and box heights by pointwise equal heights | query | candidate | 3 | 3 | 0 | the operation alone | `-- (used on page 9.2.5.4.27: the flat curve 1 and the flat boxes 1 on [0, 1]) example : (Moves.Limits.CurveBoxes.oneCurve 0 1).area (by constructive_arith) ≈ Moves.Limits.Bracket.ofRat (1 : Moves.Fraction) := Moves.Limits.CurveBoxes.oneCurve_area_equal_one` |
| area | yield equal iterated areas by swapping order | query | candidate | 3 | 3 | 0 | the operation alone | `-- Example (setting: the wedge 0 ≤ y ≤ x ≤ 1): added by rows it equals added by columns along the rays y = x·s. example := Moves.Limits.SwapOrder.wedge_rows_equal_columns (α := Moves.Fraction) 1 (by decide)` |
| area | yield number curve area between lower and upper box sums | query | candidate | 2 | 2 | 0 | the operation alone | `-- (used on page 9.2.5.4.27 to show a curve's area and a box area agree) example {a b : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b) (hab : a ≤ b) (L U : List (Moves.Fraction × Moves.Fraction × Moves.Fraction × Moves.Fraction)) (hL : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsFloorOn c.value) a L) (heL : Moves.Limits.BoxAreas.pieceEnd a L = b) (hU : Moves.Limits.BoxAreas.Pieces a b (Moves.Limits.BoxAreas.IsCeilingOn c.value) a U) (heU : Moves.Limits.BoxAreas.pieceEnd a U = b) : Moves.Limits.Bracket.ofRat (Moves.Limits.BoxAreas.pieceSum a L) ≤ c.area hab ∧ c.area hab ≤ Moves.Limits.Bracket.ofRat (Moves.Limits.BoxAreas.pieceSum a U) := Moves.Limits.CurveBoxes.yield_number_curve_area_between_lower_and_upper_box_sums c hab hL heL hU heU -- (used on page 9.2.5.4.29 for the blow-up near t = 0: heights between 0 and 1 on [0, α] give an area at most α) example {a b m M : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b) (hab : a ≤ b) (hm : ∀ t ht, Moves.Limits.Bracket.ofRat m ≤ c.value t ht) (hM : ∀ t ht, c.value t ht ≤ Moves.Limits.Bracket.ofRat M) : Moves.Limits.Bracket.ofRat (m * (b - a)) ≤ c.area hab ∧ c.area hab ≤ Moves.Limits.Bracket.ofRat (M * (b - a)) := Moves.Limits.GammaTFormToInfinity.yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box c hab hm hM` |
| area | yield area by parts | query | candidate | 2 | 2 | 2 | view as directions by removing positive scale factors | `-- Example (setting t^s times e^(−t)): s = 1 on [1, 2]: the area under t·e^(−t) is the area under e^(−t) plus 1·e^(−1) − 2·e^(−2). example := Moves.Limits.GammaStepOfNumber.yield_area_by_parts_of_power_times_exp (Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (a := 1) (b := 2) (by decide) (by decide)` |
| area | yield area equal scaled area by scaled antiderivative rises | query | candidate | 1 | 1 | 3 | yield equal by close points at every step, yield product monotone in one input, view as directions by removing positive scale factors, yield area equal by antiderivative | `-- (used on page 9.2.5.4.23 for u = v^k: area out to Y for kp/kq is 1/k of the area out to Y^k for p/q) example {a b a' b' : Moves.Fraction} (c : Moves.Limits.NumberCurves.NumberCurve a b) (d : Moves.Limits.NumberCurves.NumberCurve a' b') (hab : a ≤ b) (hab' : a' ≤ b') (r : Moves.Fraction) (hr : 0 ≤ r) (F G : Nat → Moves.Fraction → Moves.Fraction) (hF : ∀ k, Moves.Limits.Gamma.CloseAntiderivative (F k) (c.approx k) a b) (hG : ∀ k, Moves.Limits.Gamma.CloseAntiderivative (G k) (d.approx k) a' b') (hFG : ∀ k, G k b' - G k a' = r * (F k b - F k a)) : d.area hab' ≈ Moves.Limits.Bracket.scale r (c.area hab) := Moves.Limits.GammaSameFraction.yield_area_equal_scaled_area_by_scaled_antiderivative_rises c d hab hab' r hr F G hF hG hFG` |
| area | yield cross moment bound by completed square | query | candidate | 1 | 1 | 4 | view as directions by removing positive scale factors, yield area monotone in curve, yield equal area of scaled curve and scaled area, yield equal area of sum and sum of areas | `-- Example (recipe, the bell: f = 1, g = u, weight e^(−u²), λ = 1, out to the end 1): 2·A₁ ≤ A₀ + A₂, the area under -- e^(−u²)·(1 − u)² never below 0. example := Moves.Limits.GammaHalfSteps.midpoint_at_end (α := Moves.Fraction) 0 1 0` |
| logarithm | yield log of product equal sum of logs | query | candidate | 8 | 13 | 1 | yield equal by close points at every step, yield equal one from product with inverse, yield inverse keeps sign above zero, yield product keeps sign above zero, yield weak bound from strict bound | `-- (used on page 9.2.5.4.31: log 6 = log 2 + log 3) example : Moves.Limits.log (2 * 3) (by decide +kernel) ≈ Moves.Limits.Bracket.add (Moves.Limits.log (2 : Moves.Fraction) (by decide +kernel)) (Moves.Limits.log (3 : Moves.Fraction) (by decide +kernel)) := Moves.Limits.AreaLog.yield_log_of_product_equal_sum_of_logs (by decide +kernel) (by decide +kernel)` |
| logarithm | yield exp of log of fraction equal same fraction | query | candidate | 4 | 6 | 2 | yield equal one from product with inverse, yield inverse keeps sign above zero, yield weak bound from strict bound, yield log of product equal sum of logs | `-- e undoes log at 3. example : Moves.Limits.PowerOfNumber.expOfNumber (Moves.Limits.log (3 : Moves.Fraction) (by decide +kernel)) ≈ Moves.Limits.Bracket.ofRat (3 : Moves.Fraction) := Moves.Limits.ExpOfLog.yield_exp_of_log_of_fraction_equal_same_fraction (by decide +kernel)` |
| logarithm | yield log rise between inner and outer box areas | query | candidate | 5 | 5 | 4 | yield inverse keeps sign above zero, yield weak bound from strict bound, yield area under reciprocal equal log rise, yield area equal by antiderivative, yield area monotone in curve | `-- Boxes under 1/x on [1, 2]: 1/2 ≤ log 2 − log 1 ≤ 1. example := Moves.Limits.ExpOfLog.yield_log_rise_between_inner_and_outer_box_areas (a := (1 : Moves.Fraction)) (b := 2) (by decide +kernel) (by decide +kernel)` |
| logarithm | yield area under reciprocal equal log rise | query | candidate | 2 | 3 | 1 | yield inverse keeps sign above zero, yield product keeps sign above zero, yield weak bound from strict bound | `-- (used on page 9.2.5.4.31: the area under 1/x from 1 to 2 is log 2 − log 1) example : Moves.Limits.AreaLog.areaUnderReciprocal 1 2 (by decide +kernel) (by decide +kernel) ≈ Moves.Limits.Bracket.sub (Moves.Limits.log (2 : Moves.Fraction) (by decide +kernel)) (Moves.Limits.log (1 : Moves.Fraction) (by decide +kernel)) := Moves.Limits.AreaLog.yield_area_under_reciprocal_equal_log_rise (by decide +kernel) (by decide +kernel)` |
| logarithm | yield equal area under reciprocal by scaling both ends | query | candidate | 1 | 1 | 1 | yield equal by close points at every step, yield product keeps sign above zero, yield product monotone in one input, yield weak bound from strict bound | `-- (used on page 9.2.5.4.31 for log(x·y) = log x + log y) example : Moves.Limits.AreaLog.areaUnderReciprocal (3 * 1 : Moves.Fraction) (3 * 2) (by decide +kernel) (by decide +kernel) ≈ Moves.Limits.AreaLog.areaUnderReciprocal 1 2 (by decide +kernel) (by decide +kernel) := Moves.Limits.AreaLog.yield_equal_area_under_reciprocal_by_scaling_both_ends (by decide +kernel) (by decide +kernel) (by decide +kernel)` |
| sums and curves | yield weighted average on same side of line | query | move | 7 | 7 | 1 | yield product monotone in one input | `example : 2 * Moves.Curves.wsum ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction)) + (-1) * Moves.Curves.wtot ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction)) ≤ Moves.Curves.wsum (Moves.Curves.mapv (fun x : Moves.Fraction => x * x) ([(1, 3), (1, 7)] : List (Moves.Fraction × Moves.Fraction))) := Moves.Curves.yield_weighted_average_on_same_side_of_line .above (fun x => x * x) 2 (-1) _ (by decide) (fun q _ => by have := OrderedFieldFacts.mul_self_nonneg (q.2 - 1); show 2 * q.2 + -1 ≤ q.2 * q.2; constructive_arith)` |
| sums and curves | yield bound by unimodal maximum | query | shortcut | 1 | 4 | 1 | is unimodal | `example (S d : Nat → Moves.Fraction) (hS : ∀ i, S (i + 1) = S i + d i) (hv : IsValley d) (a b : Nat) (M : Moves.Fraction) (ha : S a ≤ M) (hb : S b ≤ M) (i : Nat) (h1 : a ≤ i) (h2 : i ≤ b) : S i ≤ M := yield_bound_by_unimodal_maximum .valley S d hS hv a b M (fun j hj => by rcases hj with h \| h <;> subst h <;> assumption) i h1 h2` |
| sums and curves | yield alternating sum between zero and first term | query | candidate | 2 | 2 | 0 | the operation alone | `example : 0 ≤ Moves.ProofGolf.Alternating.altSum (fun _ => (1 : Moves.Fraction)) 3 ∧ Moves.ProofGolf.Alternating.altSum (fun _ => (1 : Moves.Fraction)) 3 ≤ 1 := Moves.ProofGolf.Alternating.yield_alternating_sum_between_zero_and_first_term 3 (fun _ => 1) (fun _ => by decide) (fun _ => OrderedFieldFacts.le_refl)` |
| sums and curves | yield successive cross product sum at most twice end product | query | candidate | 1 | 2 | 0 | the operation alone | `-- Example: with r and f both the constant 1, the gaps are all 0 and stay under the box 2·1·1. example := Moves.Limits.GammaStepOfNumber.yield_successive_cross_product_sum_at_most_twice_end_product (fun _ => Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ => Moves.Limits.Bracket.ofRat (1 : Moves.Fraction)) (fun _ _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (fun _ _ => (by decide : (0 : Moves.Fraction) ≤ 1)) (fun _ => Moves.Limits.Bracket.le_refl _) (fun _ => Moves.Limits.Bracket.le_refl _) 3` |
| sums and curves | is unimodal | query | shortcut | 0 | 1 | 0 | the operation alone | `example (t d : Nat → Moves.Fraction) (T : Moves.Fraction) (ht : ∀ i, t i ≤ t (i + 1)) (hd : ∀ i, 0 < d i ↔ t i < T) : IsUnimodal d := is_unimodal .peak t d T ht hd` |
| sums and curves | yield squared norm of sum at most square of summed norm bounds | query | move | 1 | 1 | 1 | yield product keeps sign above zero | `example (a b : Moves.Fraction × Moves.Fraction) (ha : size2 a ≤ 1 * 1) (hb : size2 b ≤ 2 * 2) : size2 (Moves.Roots.cadd a b) ≤ 3 * 3 := by have := Moves.Roots.yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds (A := 1) (B := 2) (by decide) (by decide) ha hb; constructive_arith` |
| sums and curves | yield power curve above tangent line | query | candidate | 1 | 1 | 1 | view as power with one factor split off, yield product keeps sign above zero, yield product monotone in one input | `example : (1 : Moves.Fraction) ^ 2 * ((2 + 1) * 2 - 2 * 1) ≤ 2 ^ (2 + 1) := Moves.ProofGolf.AMGM.yield_power_curve_above_tangent_line (by decide) (by decide) 2` |
| winding number | yield winding number of product equal sum of winding numbers | query | move | 3 | 4 | 2 | yield equal winding numbers by pointwise closeness within quarter turn, yield product keeps sign above zero, yield product monotone in one input, yield weak bound from strict bound, yield octants at most one apart by closeness within eighth turn | `example : Moves.Animate.turnSum 8 16 (Moves.Rouche.reading (fun i => Moves.Shortcuts.cmul (Moves.Rouche.sqLoop i) (Moves.Rouche.sqLoop i))) = 16 := by rw [Moves.RoucheZeros.yield_winding_number_of_product_equal_sum_of_winding_numbers (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by unfold Moves.RoucheZeros.NZ; decide +kernel) (by decide +kernel) (by decide +kernel)]; decide` |
| winding number | yield winding number of constant loop equal zero | query | move | 2 | 2 | 1 | yield equal winding numbers by pointwise closeness within quarter turn | `example (n : Nat) (k : Int) : Moves.Animate.turnSum 8 n (fun _ => k) = 0 := Moves.Rouche.yield_winding_number_of_constant_loop_equal_zero (by decide) n k` |

### General tools

Steps any proof may need. They are not about the operation, so they sit outside the core.

| About | Move | Kind | Status | Real proofs | Call sites | Level | Built on | Example (the expected syntax) |
|---|---|---|---|---|---|---|---|---|
| arithmetic of fractions | yield product monotone in one input | query | candidate | 126 | 293 | 0 | the operation alone | `example : (2 : Moves.Fraction) * 5 ≤ 3 * 5 ∧ (5 : Moves.Fraction) * 2 < 5 * 3 := ⟨yield_product_monotone_in_one_input .weak .first (by decide) (by decide), yield_product_monotone_in_one_input .strict .second (by decide) (by decide)⟩` |
| arithmetic of fractions | yield product keeps sign above zero | query | candidate | 139 | 274 | 0 | the operation alone | `example : (0 : Moves.Fraction) < 2 * 3 ∧ (0 : Moves.Fraction) ≤ 2 ^ 5 := ⟨yield_product_keeps_sign_above_zero .strict (by decide) (by decide), yield_product_keeps_sign_above_zero_power .weak (by decide)⟩` |
| arithmetic of fractions | yield weak bound from strict bound | query | candidate | 43 | 91 | 0 | the operation alone | `example : (2 : Moves.Fraction) ≤ 3 := yield_weak_bound_from_strict_bound (by decide)` |
| arithmetic of fractions | yield inverse keeps sign above zero | query | candidate | 58 | 80 | 0 | the operation alone | `example : (0 : Moves.Fraction) < 4⁻¹ := yield_inverse_keeps_sign_above_zero .strict (by decide)` |
| arithmetic of fractions | view as power with one factor split off | camera | candidate | 36 | 51 | 0 | the operation alone | `example (a : Moves.Fraction) : a ^ 3 = a ^ 2 * a := view_as_power_with_one_factor_split_off a 2` |
| arithmetic of fractions | yield equal one from product with inverse | query | candidate | 33 | 50 | 0 | the operation alone | `example : (3 : Moves.Fraction) * 3⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second 3 (by decide)` |
| arithmetic of fractions | yield discriminant sign of quadratic | query | move | 3 | 3 | 1 | yield product monotone in one input, yield slope of composition equal product of slopes | `example (a b : Moves.Fraction) : 4 * (a * b) ≤ (a + b) * (a + b) := Moves.Missing.yield_discriminant_sign_of_quadratic_of_monic_root (x := a) (by constructive_arith) example (s p : Moves.Fraction) (h : ∀ t : Moves.Fraction, 0 ≤ 1 * t * t + s * t + p) : s * s ≤ 4 * 1 * p := Moves.Missing.yield_discriminant_sign_of_quadratic .neverNegative ⟨by decide, h⟩` |
| arithmetic of fractions | yield equal nonnegative numbers by equal positive powers | query | candidate | 2 | 2 | 0 | the operation alone | `-- (used on page 9.2.5.4.24: any number ≥ 0 whose q-th power is T is the q-th root of T) example (x : Moves.Limits.Bracket Moves.Fraction) (hx : Moves.Limits.Bracket.ofRat (0 : Moves.Fraction) ≤ x) (Q : Nat) (T : Moves.Fraction) (hT : 0 ≤ T) (h : Moves.Limits.FractionPowers.powNum x (Q + 1) ≈ Moves.Limits.Bracket.ofRat T) : x ≈ Moves.Limits.FractionPowers.rootNum Q T hT := Moves.Limits.FractionPowers.yield_equal_nonnegative_numbers_by_equal_positive_powers hx (Moves.Limits.FractionPowers.rootNum_nonneg Q hT) Q (Moves.Limits.Bracket.equal_trans h (Moves.Limits.Bracket.equal_symm (Moves.Limits.FractionPowers.rootNum_pow Q hT)))` |
| plane geometry | view as directions by removing positive scale factors | camera | candidate | 5 | 6 | 1 | view as power with one factor split off, yield product keeps sign above zero, yield product monotone in one input | `example (r x y : Moves.Fraction) (hr : 0 < r) (h : 0 < x) : 0 < (scale r (x, y)).1 := by view_as_directions_by_removing_positive_scale_factors; exact h` |
| plane geometry | view as reflected | camera | candidate | 4 | 6 | 0 | the operation alone | `example (a b d : Moves.Fraction) : Moves.Borrowed.view_as_reflected (Moves.Borrowed.tripleParts 0 0 1) 0 (Moves.Borrowed.tripleParts a b d) = Moves.Borrowed.tripleParts a b (-d) := Moves.Borrowed.view_as_reflected_floor a b d` |
| plane geometry | yield octants at most one apart by closeness within eighth turn | query | move | 5 | 5 | 1 | yield product monotone in one input, yield weak bound from strict bound, yield closeness within turn fraction by squared gap bound | `example (P Q : Moves.Fraction × Moves.Fraction) (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : Moves.Rouche.CloseWithinEighthTurn P Q) : Moves.Animate.Small 8 (Moves.Animate.shortStep 8 (Moves.Rouche.oct Q - Moves.Rouche.oct P)) := Moves.Rouche.yield_octants_at_most_one_apart_by_closeness_within_eighth_turn hP hQ h` |
| plane geometry | yield neighbouring interpolation steps within eighth turn | query | move | 1 | 3 | 2 | yield octants at most one apart by closeness within eighth turn | `example (N j : Nat) (A B : Moves.Fraction × Moves.Fraction) (hj : j < N) (hd : 0 < Moves.Roots.dot A B) (hR : Moves.Rouche.Room N A B) : Moves.Rouche.CloseWithinEighthTurn (Moves.Rouche.interpolate_linearly N j A B) (Moves.Rouche.interpolate_linearly N (j + 1) A B) := Moves.Rouche.yield_neighbouring_interpolation_steps_within_eighth_turn hj hd hR` |
| plane geometry | yield closeness within turn fraction by squared gap bound | query | move | 1 | 1 | 2 | yield octants at most one apart by closeness within eighth turn | `example (P Q : Moves.Fraction × Moves.Fraction) (h : 2 * size2 (Moves.Roots.csub Q P) < size2 P) : Moves.Rouche.CloseWithinEighthTurn P Q := Moves.Rouche.yield_closeness_within_turn_fraction_by_squared_gap_bound .eighth h example (P Q : Moves.Fraction × Moves.Fraction) (h : size2 (Moves.Roots.csub Q P) < size2 P) : 0 < Moves.Roots.dot P Q := Moves.Rouche.yield_closeness_within_turn_fraction_by_squared_gap_bound .quarter h` |
| plane geometry | yield lower bound by reverse triangle | query | candidate | 0 | 0 | 1 | yield product keeps sign above zero, yield weak bound from strict bound | `example : ((3 : Moves.Fraction) - 1) * (3 - 1) ≤ size2 (Moves.Roots.cadd ((3 : Moves.Fraction), (0 : Moves.Fraction)) (-1, 0)) := Moves.ProofGolf.ReverseTriangle.yield_lower_bound_by_reverse_triangle (A := (3 : Moves.Fraction)) (B := (1 : Moves.Fraction)) (by decide) (by decide) (by unfold size2; constructive_arith) (by unfold size2; constructive_arith)` |
| search and counting | yield diagonal missing row witness | query | move | 4 | 7 | 0 | the operation alone | `example : ∀ n : Nat, (fun x : Nat => x * n % 2 == 1) ≠ fun x => !(x * x % 2 == 1) := Moves.ProofGolf.Cantor.yield_diagonal_missing_row_witness (fun n x => x * n % 2 == 1) _ (by decide)` |
| search and counting | yield property holds nowhere by descent along well-founded order | rule | move | 6 | 6 | 0 | the operation alone | `example (P : Nat → Prop) (h : ∀ n, P n → ∃ m, m < n ∧ P m) (n : Nat) : ¬ P n := Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order_of_whole_numbers h n` |
| search and counting | yield minimum witness | query | move | 3 | 3 | 0 | the operation alone | `example : ∃ m, (2 ≤ m ∧ m ∣ 119) ∧ ∀ k, k < m → ¬ (2 ≤ k ∧ k ∣ 119) := Moves.ProofGolf.yield_minimum_witness ⟨119, by decide, Nat.dvd_refl 119⟩` |
| search and counting | yield period divides size | query | move | 2 | 2 | 0 | the operation alone | `example : 2 ∣ ([1, 3, 7, 9] : List Nat).length := Moves.ProofGolf.Loops.yield_period_divides_size (g := fun y => 9 * y % 10) (by decide) 4 _ (by decide) (by decide) (by decide) (by decide) (fun x hx k h0 h2 => by obtain rfl : k = 1 := (by constructive_linarith); revert x; decide)` |
| search and counting | yield prime divides binomial coefficient | query | candidate | 1 | 1 | 0 | the operation alone | `example (q j : Nat) (hp : CircleOp.Cube.IsPrime (q + 1)) (hj : j < q) : q + 1 ∣ CircleOp.Cube.layer (q + 1) (j + 1) := Moves.ProofGolf.Fermat.yield_prime_divides_binomial_coefficient hp (by constructive_linarith) (by constructive_linarith) (CircleOp.Cube.absorb q j)` |
| search and counting | yield collision witness pair | query | candidate | 1 | 1 | 0 | the operation alone | `example : ∃ p ∈ [2, 7, 11, 15], ∃ q ∈ [2, 7, 11, 15], p ≠ q ∧ p % 3 = q % 3 := Moves.ProofGolf.Pigeonhole.yield_collision_witness_pair (n := 3) (by decide) (· % 3) (by decide) (by decide)` |
| search and counting | yield zero crossing witness | query | candidate | 0 | 0 | 1 | yield minimum witness | `example (f : Nat → Moves.Fraction) (n : Nat) (h0 : f 0 ≤ 0) (hn : 0 < f n) : ∃ i, i < n ∧ f i ≤ 0 ∧ 0 < f (i + 1) := Moves.ProofGolf.yield_zero_crossing_witness f n h0 hn` |

<!-- moves:end -->

## Assumptions

- The shortcuts (section above): `yield_equal_aggregates_by_equal_affine_maps` reads the dial from the first composition, turn or climb in the goal, so it is for goals on one dial. Join takes any size that multiplies, satisfies the triangle inequality, ignores sign and sends 0 to 0 and 1 to 1, valued in the fractions; the complex absolute value is irrational in general, so Lee–Yang would apply it through Mathlib or through fraction bounds. Bend, is unimodal and yield bound by peak are the algebraic and step forms; that a given function obeys them is calculus, not in Lean. The Lee–Yang links themselves are not in Lean.
- Camera and query: the sorting is ours and covers the moves on this page and 9.2.5.1; a move can border both (GROUP BY is an equation and an aggregate). What each camera move keeps is proved in Lean where a theorem is named, and is the move's own equation for the rewrites. Setting the stretch aside is over the fractions.
- The try-list: the 25 goals are ones we wrote in the library's recurring shapes, 6 of them helix goals, so the counts are rough odds for ordering, not a survey of the library; a different set would move ties. Setting the stretch aside is over the fractions, with the stretch positive.
- The candidates and the veneer: `decline` and `defer` need a field, `swizzle` and setting the stretch aside are over pairs of fractions, `guard` and `clamp` over the fractions with their order; the rest need only a commutative semiring. The use counts are counts of names in the library's Lean files that touch the moves (comments, a name's own declaration and tactic bodies skipped), so they measure how often a move is written, not how much a proof leans on it.
- The values form a commutative semiring (whole numbers, fractions, and anything with + and × that commute); the dial
  −1 reads need minus (a commutative ring). Nothing smooth and no logarithms.
- Is unimodal and yield bound by unimodal maximum are in steps over the fractions (values Sᵢ, slopes dᵢ = Sᵢ₊₁ − Sᵢ), like
  the rest of the shortcuts; the derivative form would need the mean value theorem.
- The moves are proved theorems, not new axioms; nothing in [docs/AXIOMS.md](../../../docs/AXIOMS.md) changes.
- Only the rewrites listed here (two in round one, four in round two) and the operation's own rules are redone in
  moves. Every other theorem is untouched, including the two round-two misses.
- `solve` needs a field (division); `absorb` and `apply` need only a semiring.
- `constructive_ac` works on one operation at a time and only proves equations that hold by grouping, order and the unit; anything
  that needs the dial's arithmetic (a slope reading, an inverse) is outside it. The timings are one machine's
  wall-clock runs, not a benchmark.
- The SQL reading is notation. None of it runs, and the helix comparison it sketches is the numerical check B10 of
  2.2.5, not a Lean theorem.

## Known vs new

- Join is the standard product inequality |∏(1 + xᵢ) − 1| ≤ ∏(1 + |xᵢ|) − 1, with its lower partner; split is the multiplicativity of |z|² (Brahmagupta–Fibonacci); bend is cos 2θ = cos²θ − sin²θ; is unimodal and yield bound by peak are the discrete form of a function with one sign change in its slope. All known; writing them as moves with the operation at k = ±1 is a reframing. Naming recurring move chains as tactics is ordinary proof engineering; the names are ours.
- **Known.** Elements as affine maps y = m·x + b, composition as the ax + b group, and the operation as multiplication
  in the unitization of a ring (Jacobson's circle composition; the quasi-regular elements). Proving identities by
  passing to a faithful representation is a standard technique.
- **Reframing.** Naming those facts as a small closed set of proof moves, keeping the intercept so one proof covers
  every dial with no division, and writing library proofs as chains of them.
- **Known (moves as programs).** Proof by reflection: write terms as data, normalise by a verified program,
  compare by evaluation. It is the technique behind Lean's `ac_rfl`, `ring` and `omega` and Coq's `ring`
  (Boutin 1997; Grégoire and Mahboubi 2005). The tree follows AlgebraicJoint's `OpTerm`
  ([3.3.3.3.1](../../3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/3_3_3_3_1__algebraic-joint/README.md)), cut to one dial.
- **Reframing (SQL).** Reading the moves as views, rewrite rules and aggregates is a way of writing, not a new
  result: equal queries under join reassociation and reordering are the standard rules a database's query optimiser
  uses, and the helix comparison is Rouché's theorem with the winding written as a sum. The SQL here is notation.
- Setting the stretch aside is the polar form z = r·u, with |z| multiplicative and the argument unchanged by a positive scale; known. Ordering tactics by measured success is ordinary proof engineering (Lean's `first` tries tactics in a fixed order).
- Camera and query: a map that keeps a property, so a test can be done after it, is the standard notion of an invariant (or a property reflected by a map). Sorting proof steps into transformations and observations is our way of writing; the names are ours.
- The candidates of 9.2.5.1 are known ideas under their usual names: homogeneous coordinates (`defer`), a fixed point (`pin`), an invariant kept by a closure (`guard`, `filter_guard`, `scan_guard`), interval monotonicity (`clamp`, `bracket`), repeated squaring (`halve`), an option type (`decline`), reading a stream as far as asked (`aggregate_range_add`) and the shader swizzle v.yx, which swaps a vector's parts (`swizzle`; on a complex number it is the mirror across the line y = x, i times the conjugate, not the conjugate itself). `zip` and `scan` are standard functional list operations, as are Lean's map, filter and flatMap, and `map_aggregate_of_any_operation` is the usual fusion rule for a homomorphism and a fold. Counting how often a lemma is used is ordinary proof engineering; letting the count set the order of a tactic's tries is our choice.
- The valley setting of is unimodal is the known fact that a quasi-convex run (falls, then rises) takes its maximum at an end of any
  range; the naming scheme (`is_`, `yield_`, plain verbs) is ours.
- **New here.** Nothing new as mathematics. The language is a way of writing.
