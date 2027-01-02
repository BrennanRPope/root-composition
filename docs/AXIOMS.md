# The axioms and the core results: what is in the theory, and what is not

Read this before proposing any addition, and update it in the same push as any approved addition. It is the one
picture of what is in the theory and what is not, kept since Dec 1, 2026 so that every piece of work can check against
it.

**Two parts (Dec 25, 2026).** The mathematics and the physics are two projects in one repo, and this page keeps them
apart. [Part I](#part-i-root-composition-the-mathematics) is **Root Composition**, the mathematics: it stands on axiom 1
alone and says nothing about nature. [Part II](#part-ii-causal-composition-the-physics-built-on-root-composition) is
**Causal Composition**, the name here for the physics built on Root Composition: it adds the axioms about points,
frames and agreement, and the named readings. (Causal composition is also an ordinary phrase in some papers on the
foundations of quantum theory; here it is only this project's name.) Part II uses Part I, never the other way round, and
a build check holds the Lean files to that. The mathematics is the wider of the two: much of it has no counterpart in
nature. Nothing in the split changes an axiom, a number or a result, and each axiom and core result keeps the number it had. Which files, claims and
results sit on which side, and why, is on [MATH-AND-PHYSICS.md](MATH-AND-PHYSICS.md).

Every change to the axioms or the core results, with what it fixed and what it broke, is listed newest first in
[AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md).

**Words (Dec 1, 2026).** The repo no longer calls the theory "the law", a word too muddy for the job. It uses two
words instead:

- **Axioms:** the starting assumptions, taken as true without proof (section 1). The first is the operation
  a ∘ₖ b = a + b + k·ab, which older pages call "the operation" and which since Dec 14, 2026 is a
  chain of three single-purpose parts on finite counts (axioms 1a to 1c); the others are local frames (finitely many points with neighbours, each with its own clock and
  rulers and its own state of motion, axioms 2a to 2c, split Dec 14 and accepted Dec 15), their tendency to agree (axiom 3: locality 3a, a pull 3b and a floor 3c), and their meetings (a pull is a meeting, axiom 6 until Dec 18, 2026, now core result 2.11; records are values, axiom 7a until Dec 18, 2026, now core result 2.13; meetings group, axiom 7b until Dec 18, 2026, now core result 2.14; meetings lose nothing, axiom 7c until Dec 18, 2026, now core result 2.15; split Dec 15), flagged where they are readings, not derived. Two more patches were retired: long threads (axiom 4) on Dec 2, since it follows
  from axioms 6 and 7 (C95, C98), and the log reading its last x entries (axiom 5) on Dec 4, folded into axiom 6 (C113).
- **Core results:** the main path from the axioms to what we observe (section 2). A core result proved in Lean
  is a **core theorem**. Each core result is a heading, and the quicker follow-ons that lean on it sit under it as
  **corollaries** (Dec 4, 2026). Unproven pieces and forced fits stay labelled as such (section 4).

Older quotes keep their own words. Physics keeps its names (Newton's laws, Hooke's law, a power law), and so does
mathematics (a formal group law, a composition law, a plane law).

<p align="center"><img src="axioms/axioms_map.png" width="49%" alt="From above: the axioms at the centre, core theorems and core results in rings, the limits as the outer ring; unproven, open and ruled out outside"> <img src="axioms/axioms_tree.png" width="49%" alt="From the side: the axioms as the root, each core result above what it rests on, the limits branching off"></p>

*Two pictures of the same lists (Dec 3, 2026), since each shows something the other doesn't. From above: the axioms sit at the centre. The green ring is what is proved from them in
Lean, the blue ring what is derived but only checked numerically; core result headings are bold, corollaries plain. The grey outer ring is
the limits, where the theory stops. Outside the rings: orange is added by hand (unproven), purple is open and pending
the maintainer's review, red was tried and ruled out. From the side: the axioms are the root and each core result with a claim id
sits one level above the highest result it rests on (claims.csv's depends column), with the limits branching off;
thick boxes are core result headings, thin ones corollaries.
Redraw with `python3 docs/axioms/axioms_map.py` and `python3 docs/axioms/axioms_tree.py`.*

## How to use this page

- Before proposing that something be added to the axioms or the core results, find it here. If it is already in
  sections 1 and 2, it follows from the axioms as they stand: say so, don't offer an addition.
- Nothing is added to the axioms or the core results without the maintainer's approval (rule since Dec 1, 2026:
  after a Lean proof, ask whether it should be). In the same push, move the item into section 1 or 2 (a new heading, or a
  corollary under the heading it leans on), update both pictures, and
  note the date.
- Heading or corollary: a result becomes a new heading only if many results build on it or it rebuilds a major piece of
  mathematics or physics in a new way; otherwise it is a corollary under the heading it leans on, and it is just as
  much in the theory (Dec 4, 2026). Keep the headings in story order, lowest first.
- Every change to the axioms or the core results (added, widened, flagged, unflagged, retired, swapped) also gets an
  entry on top of [AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md) in the same push: what changed, why, what it fixed, what it
  broke or put at risk, what it affects, and the commit (rule since Dec 2, 2026).
- New unproven pieces go in section 4 with one line on how they might be derived.
- A result that marks what the axioms themselves can't do goes in Limits, with its own label; a model built on top
  that was tried and failed goes in section 6.
- Test against what was observed, not against numbers another theory already inferred from it (rule since Dec 2,
  2026). Where a page can only compare against a reading made with general relativity (a fitted mass, a calibrated
  shadow size), it marks that comparison as unproven. CONTRIBUTING.md has the rule.

# Part I. Root Composition: the mathematics

Everything here follows from axiom 1, the operation on finite counts. Nothing in this part uses an axiom, a reading or a
Lean file from Part II.

## 1. The axioms

**Axiom 1, the operation: three single-purpose parts on counts** (split Dec 14, 2026, reviewed on a
branch and merged with the maintainer's approval). The rules for axioms, since Dec 14: assume as little as possible,
rest on the finite work rather than on anything that needs continuous numbers, and keep each axiom single-purpose, like
a single-purpose function, so that axioms compose with one another; a chain that is often used may stay together when
its links are easy to see. Axiom 1 is now such a chain of three links, and "the operation" is the name
of the whole chain, so pages that cite axiom 1 still mean the same thing.

<p align="center"><img src="axioms/axiom1_picks.png" width="80%" alt="A grid of (1 + a) by (1 + b) cells with the 'pick nothing' corner taken away: a row of picks from A only, a column of picks from B only, and a block of one-of-each picks, doubled at dial 2"></p>

- **Axiom 1a, collections:** things come in finite collections, counted by whole numbers.
- **Axiom 1b, side picks:** a combined pick takes one from the first collection or one from the second (this
  alone gives a + b, plain adding).
- **Axiom 1c, pair picks:** a combined pick may also take one from each, in one of k kinds (k a whole number; this
  gives the term k·a·b).

*Reworded Dec 17, 2026*, so each part gives one term of a + b + k·a·b. *Before (Dec 14 to Dec
17), kept as it was:* 1b, combining: "two collections combine by picking one from the first, one from the second, or
one from each"; 1c, kinds of pairing: "a one-from-each pick comes in one of k kinds (k a whole number; k = 0 is no
pairing at all)". The count and every result are unchanged; the k = 0 clause is no longer needed, since with no kinds
there are no pair picks.

**What the chain gives (proved, core Lean, on finite lists):** counting the picks gives **a ∘ₖ b = a + b + k·a·b**,
complete and with no repeats (`SetsFromOperation.allTheseK_length`, `allTheseK_complete`, `allTheseK_nodup`). The
lift **1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b)** is the grid in the picture: add a "pick nothing" to each collection, take
the (1 + a) by (1 + b) grid, and remove the corner where nothing is picked from either (`CircleOp.circ_add_one`); dial k is
dial 1 on k copies (`unitsIso`, `circK_scale`), and the one-of-each block alone is the Cartesian product
(`product_is_dial_gap`, C117). The element a on dial k is the line y = mx + b with m = 1 + k·a and b = a (C05): a
reading, not a further assumption.

**What is no longer assumed here, and where it comes from instead:**
- *Signed numbers and fractions* are built from counts (differences and ratios; Lean's `Int` and `Rat` are definitions,
  not axioms). The rule uses only adding and multiplying, so it carries over unchanged: casting counts to integers and
  integers to fractions keeps the operation, and a fractional dial p/q is a count with a unit of q,
  q·(a ∘_{p/q} b) = q·a + q·b + p·a·b (`SetsFromOperation.circK_natCast_int`, `circK_intCast_rat`,
  `fraction_dial_is_count`; built in core Lean, Dec 14, 2026).
- *Negative dials* are unions inside a finite universe of N cells, dial −1/N (heading 2.4; core Lean since Dec 22, 2026).
- *Complex values, quaternions and the other levels* are picked by the problem's moves and built as pairs of fractions
  (core result 2.3, C115; FractionCore's turns). The levels list below is what the chain runs on once they are built.
- *Order mattering* (quaternions, matrices, lines on different dials) is a property of those built levels, by exactly
  k·(ab − ba); counting alone is order-free (A × B and B × A are the same size).

*Before (Nov 2026 to Dec 14, 2026):* **a ∘ₖ b = a + b + k·a·b** was itself the axiom, on values of any level, with
"k is a number"; since Dec 8 its values had fraction parts. It assumed adding and multiplying on every level at once.

- **Assumptions of the mathematics:** finite collections, combined by picking from one, the other or both, with k kinds of pairing (axioms 1a to 1c; k a whole number, fractional and negative dials built from counts as above). Values on the other levels are built, with fraction parts (real numbers enter only as limits of fractions, Dec 8).
- **Levels it runs on once they are built** ([0.4.4](../topics/0__trunk/0_4_4__operation-at-levels/README.md), C23): fractions (real
  numbers as their limit), complex numbers, **quaternions**, matrices and tensors. On quaternions and matrices order matters, by exactly
  k·(ab − ba). When a value's lift squares to −1 (quaternion and 2×2 levels), two steps give −1 and four give 1, the sign pattern of a spin-½ half turn; reading it as spin is our interpretation. Octonions keep only grouping two at a
  time, because the quaternions under them don't commute; sedenions lose that too (C124). *Noted Dec 1:* the quaternion level was already in the axioms,
  so anything built from quaternions follows from the axioms as it stands.
- **Lean:** Base (`CircleOp.circK`) proves the core over commuting numbers. `CircleOp.LawNonComm` proves the same
  core where order matters (any ring, the dial a plain number): `lift`, `assoc`, `zero_circ`, `circ_zero`,
  `order_gap`, `half_turn`, `full_turn_home`, and on actual quaternions `quat_half_turn`, `quat_full_turn`,
  `quat_order_matters`.

## 2. Core results: the story from the axioms up

Each numbered heading below is a **core result**: something many other results build on, or a piece of mathematics or
physics rebuilt from the axioms in a new way. Quicker follow-ons sit under it as **corollaries**, each under the core
result it leans on (Dec 4, 2026). The sort aims to tell the story clearly. The headings run from the lowest, most central result up: first the operation itself (2.1, 2.2), then the
mathematics it rebuilds (2.3 to 2.5), then the physics (2.6 to 2.11 and 2.13 to 2.16; the number says when a heading was added, not what it rests on, and neither 2.9 nor 2.10 rests on 2.11). 2.12, the undo, was added last and belongs with 2.1 and 2.2 in the story: it is the operation itself, run backwards. A corollary is as much in the theory as a
heading; it just isn't one of the load-bearing steps. Every item keeps its claim id and says how it stands: **Lean**
(proved in Lean) or **checked** (checked numerically only). "Lean" means the item's ingredients are proved in Lean;
the step from the axioms to the item is argued on its page, and is not yet one Lean theorem of the form "axioms imply
result" (a Dec 8, 2026 review asked that this be said plainly). Until Dec 4, 2026 this section held the Lean results and
section 3 the numerical ones; the sort is logged in [AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md).

*In this part:* 2.1 to 2.5 and 2.12. The physics headings, 2.6 to 2.11 and 2.13 to 2.16, are in Part II's section 2, and
so are the four corollaries that read 2.1 and 2.3 as physics.

### 2.1 The lift: the operation is multiplication in disguise (C01, C02 · Lean)

The operation has identity 0 and is commutative and associative over commuting values (`CircleOp.circK_comm`, `circK_assoc`, `circK_zero`), and the lift 1 + k·a turns it into plain multiplication: 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b) (`CircleOp.slope_of_circK_equal_product_of_slopes`). Nearly everything below goes through the lift. Page: [0.1](../topics/0__trunk/).

- **One curved dial and one flat one, up to scale, wherever k can be divided by** (C03 · Lean): `circK_weight_zero`, `circK_scale`. Page: 0.1. Over whole numbers the rescaling can't be undone and the dials differ: splitting is unique only on dials 0, 1 and 2 (`WholeNumberDial.every_irreducible_is_prime_on_dial_iff_le_two`, page [7.4.5](../topics/7__pure-math/7_4_5__whole-number-dial/README.md)).
- **The wall −1/k absorbs everything** (C04 · Lean): `circK_wall`, `no_circInv_at_wall`. Page: 0.1. Heading 2.6 reads the wall as light speed.
- **The jet: rates on one step combine by the operation** (C33 · Lean): `JetSolver.sample_hom`. Page: 7.2.9.
- **Stam's graphics fluid is Navier–Stokes with a grain** (C48 · checked). Page: 6.2.9.

### 2.2 Elements are lines y = mx + b, and order matters (C05, C06 · Lean)

**Order is a choice** (Dec 8, 2026). Elements with one centre (one dial, all holding −1/k fixed) commute; elements with different centres compose in an order that matters. Both are settings of the same operation, not two theories. This is framing only: no axiom or core result changed.

The element a on dial k is the line y = mx + b with slope m = 1 + k·a and intercept b = a, and lines on different dials compose with an order gap (`SlopeIntercept.lawMap_comp`, `order_gap_dials`; page [0.7](../topics/0__trunk/0_7__slope-intercept/)). The core runs unchanged where order matters (`CircleOp.LawNonComm.*`; page [0.4.4](../topics/0__trunk/0_4_4__operation-at-levels/README.md)). Order matters in the theory: the two order-free corollaries below describe a nice, known slice, the one-number families; they don't end the theory there, and the core where order matters is as central as they are. Quantum mechanics rests on order mattering (Dec 2): measuring position then momentum is not the same as the reverse, so the ordered compositions are where the theory has to carry quantum behaviour.

- **The order-free slice of straight-line maps is the operation** (C88 · Lean; a core result from Dec 2): if every element a acts as a line y = m·x + a and a then x always equals x then a, the slope is 1 + k·a, so the rule is a + b + k·ab and every element holds −1/k fixed. Order-free is a nice, known slice of the theory, not all of it: full straight-line maps, each with its own slope and offset, compose in an order that matters, and they stay central (the core where order matters, heading 2.2; mixed dials; quaternions; frames). Lean: `StraightLines.straight_comm_forces_slope`, `straight_comm_is_operation`. Page: [6.1.1.30.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/README.md).
- **Why that slice is order-free: one wall forces the operation** (C96 · Lean; a core result from Dec 2): over any numbers you can divide, if chaining two one-number elements y = m(a)·x + a gives another element's line, 0 does nothing and at most one element has slope 0, then the slope is 1 + k·a; order-freeness comes out instead of going in. It covers only families where each element is one number; once elements need more (their own slope and offset, mixed dials, matrices), order matters and stays in the theory. Lean: `OneWall.one_wall_forces_slope`, `one_wall_commutes`, `fixed_point_is_wall`. Page: [6.1.1.30.1.1](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/6_1_1_30_1_1__one-wall/README.md).

### 2.3 The problem's moves pick the number system (C115 · Lean; derived)

The problem's moves pick the number system, and one built home holds them all (a core result since Dec 4: number systems are central to the theory). A move with u² = p·u + q puts the operation in the complex plane if p² + 4q < 0, the dual plane if it is 0, the split plane if it is the square of a non-zero fraction, and a field with no wall (ℚ(√Δ), Δ = p² + 4q) if it is positive but not a square; over the reals the last two merge into the split plane, its wall reached only as a limit (reworded Dec 13; C127, `NumberRecipe.wall_iff`, `root2_no_wall`, `pell_gap`, page [0.4.4.3](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_3__number-recipe/README.md)); the built four-part join holds split, complex, dual and the quaternions as slices along one move each, and the Grassmann numbers as two anticommuting rays that each square to zero (added Dec 4). The biquaternions sit there too, as the quaternions with space's central quarter turn, and so do vectors, whose product is the dot product plus the wedge (both added Dec 8). Derived from axiom 1's three parts: in the join the four maps are only witnesses that each system has a home, so nothing from physics is needed. Reading the slices as physics (the −1 slice as a cell's mass) is the separate result *Number systems in physics* below, split off Dec 17, 2026; until then this heading said "the join is partly derived". Lean: `NumberJobs.move_complex`, `move_dual`, `move_split`, `plane_lift`, `split_in_join`, `complex_in_join`, `dual_in_join`, `quaternions_in_join`, `grassmann_in_join`, `biquaternions_in_join`, `vector_product`, `dot_part`, `wedge_part`, `vector_circ`. Page: [0.4.4.1](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md).

- **Runs unchanged on matrices, number systems, tensors; every signature allowed** (C23 · checked). Page: 0.4.4.
- **The half turn on quaternions** (0.4.4 · Lean): for a quaternion value whose lift squares to −1, two steps give −1 and four give 1, the sign pattern of a spin-½ half turn (`CircleOp.LawNonComm.*`); reading it as spin is our interpretation. Page: 0.4.4.
- *Where it stops:* no grouped home holds the octonions (C116, in Limits). Doubling says why: a doubled level groups only if the level below commutes, so the octonions keep the lift and grouping two at a time and lose full grouping; the operation's Jordan form ends at the 3×3 octonion matrices (C124, C125, in Limits; page [0.4.4.2](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md)).

### 2.4 Sets: the Cartesian product is the operation's cross term (C117 · Lean)

A core result since Dec 4. Picking from A, from B or from both counts (1+a)(1+b) − 1 = a ∘₁ b, so |A × B| is dial 1 minus dial 0; dial k is k labelled kinds of "both", k(a ∘ₖ b) = (ka) ∘₁ (kb). Derived from axiom 1 alone. *Originally from* pointed sets and the smash product (Haskell's `These`, the category Par). Not included: unions of freely overlapping sets (not a function of the sizes; they need the overlap dial below) and infinite sets when they are counted (a ∘ₖ b = max(a, b)), both kept as bounds on the page. Lean: `SetsFromOperation.product_is_dial_gap`, `allTheseK_length`, `allTheseK_complete`, `allTheseK_nodup`, `CategoryTheory.allThese_length`. Page: [7.1.5.1](../topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/README.md).

- **Power sets compose by the operation at dial 1** (C118 · Lean; a core result from Dec 4): the subsets of A ⊔ B are pairs of subsets, so the nonempty-subset counts give 2^(a+b) − 1 = (2^a − 1) ∘₁ (2^b − 1), and n single items compose to 2^n − 1, the nonempty corners of the n-cube. Derived from axiom 1 alone, at the same dial as the product (C117). *Originally from* the power set of a disjoint union (2^(a+b) = 2^a·2^b); first read through the operation on 7.5.1. Not included: Cantor's theorem (no set maps onto its power set) is not attempted. Lean: `SetsFromOperation.nonempty_subsets`, `ones_compose`, `Combinatorics.nonempty_subsets_lift`. Page: same.
- **Unions inside a universe are negative dials** (no claim id yet · Lean): inside a universe of N cells, independent (product-shaped) sets have |X ∪ Y| = x ∘ y at dial −1/N, the intersection is the cross term xy/N alone, the symmetric difference is dial −2/N, and the wall −1/k is N, the whole universe (`SetsFromOperation.card_union_cyl`, `card_inter_cyl`, `card_symmDiff_cyl`, `slope_at_universe`). Derived from counting finite lists (axiom 1a) since Dec 22, 2026, with no Mathlib and no choice. Placed here in the Dec 4 sort. *Originally from* inclusion–exclusion for independent events; the dial reading is ours. Not included: unions of freely overlapping sets, which no rule on sizes gives (`union_not_of_sizes`). Page: 7.1.5.1.
- **Every union is the operation at its overlap dial** (no claim id yet · Lean; placed Dec 5): a union sits on dial k exactly when |A ∩ B| + k·ab = 0 (`SetsFromOperation.AdditiveContent.size_union_on_dial_iff`), so for any two sets whose sizes are not zero, |A ∪ B| = a ∘ₖ b with k = −|A ∩ B|/(ab) (`size_union_overlap`). Disjoint sets sit at dial 0, nested sets at −1/b with the bigger set as the wall (`overlapDial_disjoint`, `overlapDial_nested`, `size_union_nested`), and in a universe of N the dial stays in Fréchet's window (`overlap_window`). The wall ab/|A ∩ B| is the size of the universe in which the two sets would look independent. *Originally from* inclusion–exclusion and Fréchet's bounds (1951); the dial reading is ours. Not included: three or more freely overlapping sets at one dial; when each pair sits on dial k, chaining gives the union exactly when the triple overlap is k²abc, as for independent sets (`size_union_three_on_dial_iff`, with the counterexample `three_way_miss`). Page: 7.1.5.1.
- **Infinite sets, measured, unite at the universe's dial** (no claim id yet · Lean; placed Dec 5): for any size that adds over sets sharing no point, with the whole space of size N, independent sets have μ(A ∪ B) = μA ∘ₖ μB at k = −1/N (`SetsFromOperation.AdditiveContent.measure_union_indep`), −1 in a probability space, however many points the sets hold. Since Dec 22, 2026 this uses only that one adding rule, with no measure theory, limits or real numbers; the repeating patterns on the whole numbers are an infinite example (`periodic`, `evens_and_threes`). *Originally from* the measure of a union and independence in probability; the reading that measuring brings back the dial that counting loses is ours. Not included: infinite sets counted, where with choice a ∘ₖ b = max(a, b) and the dial drops out (`op_infinite`, in the Mathlib copy, since infinite cardinals use choice), kept as a bound; and adding infinitely many pieces at once (countable additivity). Page: 7.1.5.1.

### 2.5 Fourier: waves turn the operation into a product (C109 · Lean; the integral form checked)

The Fourier transform: waves turn the operation into a product, and its convolution into a product of transforms (a core result since Dec 3, because what is central to mathematics belongs in the core results). Derived from axiom 1 alone, through the lift: for any map φ that turns multiplying into multiplying, χ(a) = φ(1 + k·a) gives χ(a ∘ₖ b) = χ(a)·χ(b); against such a wave the transform of the operation's convolution is the product of the two transforms; sliding by a keeps the weighting da/(1 + k·a); and at k = 1 mod a prime the elements off the wall form one cycle (checked for 7 and 13). *Originally from* Fourier analysis on groups (Weil 1940) and the Mellin transform (Mellin 1896). In Lean for weighted points; the integral form, its reading as the Mellin transform on the log ruler and ordinary Fourier at k = 0 are checked numerically (core Lean has no integrals). Not included: reading the mod-p form as quantum amplitudes, which stays unproven (axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15). Lean: `FourierBridge.wave_op`, `transform_conv`, `transform_conv_wave`, `weight_kept`, `cycle_mod13`. Page: [7.2.11](../topics/7__pure-math/7_2_11__fourier-from-the-operation/README.md).

### 2.12 The undo: the operation run backwards (C145 · Lean; from axiom 1, nothing new assumed)

A core result since Dec 18, 2026. It adds no second operation: the undo and the difference are both made from ∘ₖ
and its zero alone, so the theory is still built on one operation. The undo was in the author's first version of the
theory, about two decades ago, where the best way to do it was hard to find: composing was deterministic, decomposing
needed choices. This result says exactly where the choice is and where it is not.

**Setting.** Any commutative semiring R (whole numbers, fractions, any number system the operation lives in) and any
dial k ∈ R. An element a *carries an undo* when it comes with an element a⁻ and a proof that a ∘ₖ a⁻ = 0
(`InvertibleOnDial k a`, with field `inverse`): the undo is something an element carries, not a formula, so nothing
divides. The *difference* of a and a part b that carries an undo is a ⊖ₖ b = a ∘ₖ b⁻ (`differenceOnDial`).

**Statement.** On every dial k:

- **One undo, on both sides.** If a ∘ₖ b = 0 then b = a⁻, and a⁻ ∘ₖ a = 0
  (`InvertibleOnDial.eq_inverse_of_comp_eq_zero`, `InvertibleOnDial.inverse_comp`); the undo of a⁻ is a, and the undo
  of a ∘ₖ b is a⁻ ∘ₖ b⁻ (`InvertibleOnDial.symm`, `InvertibleOnDial.comp`).
- **Removing a known part is deterministic.** For b that carries an undo, x ∘ₖ b = a holds exactly when x = a ⊖ₖ b
  (`comp_differenceOnDial`, `eq_differenceOnDial_of_comp_eq`), and a ∘ₖ c = b ∘ₖ c gives a = b
  (`InvertibleOnDial.cancel_right`).
- **The wall has none.** The undo's slope is the reciprocal slope, (1 + k·a)(1 + k·a⁻) = 1
  (`InvertibleOnDial.slope_mul_slope_inverse`), so where 1 + k·a = 0 no undo exists (`not_invertibleOnDial_at_wall`).

*In plain words:* each element is a line y = (1 + k·a)x + a; its undo is the same line run backwards, its mirror
across y = x. If you know one part of a composite, the rest is one answer. The only line with no way back is the flat
one, the wall, which forgets x.

- **On whole numbers** (corollary, core `Nat`): only 0 carries an undo, yet removing a known part is still
  deterministic: x ∘ₖ b = a has a whole-number answer exactly when b ≤ a and 1 + k·b divides a − b, it is unique, and
  it is x = (a − b)/(1 + k·b) (`eq_zero_of_invertibleOnDial_nat`, `exists_comp_eq_iff_nat`, `comp_right_cancel_nat`,
  `eq_div_of_comp_eq_nat`).
- **On fractions, off the wall** (corollary): a⁻ = −a/(1 + k·a) and a ⊖ₖ b = (a − b)/(1 + k·b)
  (`inverse_ofSlopeNeZero_eq_div`, `differenceOnDial_ofSlopeNeZero_eq_div`); on any ring a reciprocal of the slope
  gives the undo with no division (`InvertibleOnDial.ofSlopeInverse`). On dial 1 these are page 0.1's circle inverse
  and circle subtraction, which are now this result's k = 1 case (`circInv_eq_inverse_on_dial_one`,
  `msub_eq_difference_on_dial_one`).

**Bounds kept.** Splitting a value with no part known is not determined by ∘ₖ: over fractions every value splits once
for each x picked, as x ∘ₖ (a ⊖ₖ x). On whole numbers the split into parts that split no further is unique on dials 0,
1 and 2 and fails from dial 3 up (110 = 2 ∘₄ 12 = 5 ∘₄ 5;
`WholeNumberDial.every_irreducible_is_prime_on_dial_iff_le_two`, page 7.4.5). So the choice lives in one place, and
the deterministic undo needs the part to be known; recording the parts when composing (the append-only log, 2.7)
supplies it. *Originally from* the quasi-inverse of ring theory (the circle operation, Perlis 1942, Jacobson 1945)
and the inverse of a formal group law; carried-as-data inverses are Mathlib's `Invertible`. Ours: one undo for every
dial and number system carried as a field, and whole-number removal in the same closed form as the fractional one, in
core Lean, free of choice and of real numbers. Page: [0.1.8](../topics/0__trunk/0_1_8__undo/README.md).

The full list, with every theorem, is [CLAIMS.md](CLAIMS.md) and the two theorem lists, [mathematics](../lean-library/THEOREMS.md) and [physics](../lean-causal-composition/THEOREMS.md).

## One job each: what holds up the math axioms and core results

Since Dec 17, 2026 the math axioms are held to the same rule as the physics ones: each is single-responsibility,
simple and composable. Several assumptions holding up one axiom is a sign that they should be split or derived, so the
math axioms get the same count.

**The picture.** Each box on the left should do one job, and each math core result on the right shows how many
assumptions hold it up. Axiom 1's three parts hold up all five, as one chain whose links are easy to see, which the
axiom rules allow. Green boxes are not assumptions: witnesses an existence proof writes out, or an input a theorem takes
("for any map φ that..."). Orange boxes are facts cited or checked, not yet derived from the finite work. The grey boxes
are physics: they hold up only *Number systems in physics* (C144), the reading of 2.3 split off Dec 17, 2026 (dotted
arrow), not 2.3 itself. The
same audit for the physics axioms (2b, 2c, 6, 7b, 7c) and their named assumptions is on
[PHYSICS-WITHOUT-TUNING.md](PHYSICS-WITHOUT-TUNING.md#one-job-each-every-physics-axiom-and-named-assumption);
axioms 3 and 7a are counted in the [axiom review of Dec 18, 2026](axiom-review/README.md), which checks every axiom
against these rules and proposes splits (none made).

![Math axioms and pieces on the left, one job each, with lines to the five math core results they hold up, each with
its count; grey physics pieces hold up only the reading of number systems in physics, which leans on 2.3](axioms/one_job_each_math.png)

**The pieces.**

| Piece | Kind | One job? | What it could become, and what that would take |
|---|---|---|---|
| 1a collections | axiom | yes | Every later "finitely many" is this axiom at work. |
| 1b side picks | axiom | yes | One from the first or one from the second, giving a + b. Reworded Dec 17: it used to name the one-from-each pick too, so 1c had to qualify it ("k = 0 is no pairing at all"). Now each part gives one term, as the Lean count already did (`TheseK`: two side constructors and one tagged pair). |
| 1c pair picks | axiom | yes | One from each, in one of k kinds, giving k·a·b; k = 0 needs no clause. |
| the join's four maps (2.3) | witnesses | not an assumption | Four 4×4 maps on fractions written out to show the systems sit inside one home. An existence proof writes its witnesses by hand; they are built from fractions, so from axiom 1. |
| a map that keeps products (2.5) | theorem input | not an assumption | The Fourier theorems hold "for any φ with φ(x·y) = φ(x)·φ(y)", so nothing about the world is assumed. |
| sizes that add (2.4) | theorem input | not an assumption | The union corollaries hold "for any size that adds over sets sharing no point" (`AdditiveContent`), so nothing about the world is assumed; counting finite lists (axiom 1a) is proved to be one. Before Dec 22, 2026 they rested on Mathlib's finite sets and measures. |
| real integrals and complex powers (2.5) | checked numerically | no, two | The integral form of the transform and the wave m^(iω/k). Both are limits of the weighted-point form, which is proved; they stay checked limits. |
| a full cycle for every prime (2.5) | cited (primitive roots) | yes | Lean checks p = 7 and 13. The general fact could come from whole-number work: a degree-d rule has at most d roots mod p, plus counting how often each cycle length occurs. That would make the mod-p cycle derived for every prime at once. |

**The results and what holds them up.**

| Result | Under it | What a split or derivation would take |
|---|---|---|
| 2.1 the lift (C01, C02) | 3: axioms 1a, 1b, 1c | Nothing to cut: the count *is* the chain. Since the Dec 17 rewording, 1b alone gives dial 0 (adding) and 1c adds the cross term. |
| 2.2 lines y = mx + b (C05, C06) | 3: the same chain | Nothing to cut: the line is a reading of an element, not an assumption. The order-free theorems below it (C88, C96) are if-then statements, so their conditions are inputs, not assumptions. |
| 2.3 number systems (C115) | 3: axioms 1a to 1c, through `plane_lift` | Done Dec 17. The claims table used to list 8: axiom 6 as it was then (turns as multiplications, C119, with a frame's tick as a turn, C121), the "hand-written join" and three physics results (speeds C10, jets C33, the light wall C114) as well. The Lean file uses none of them, so the math result is now derived, and those five hold up the separate reading *Number systems in physics* (C144), which imports 2.3 in Lean. |
| 2.4 sets (C117, C118) | 3: the same chain (C117 compares dial 1 with dial 0, so it uses 1c) | The heading needs nothing more. Its Mathlib corollaries add the library (above); moving the two finite ones into core Lean would bring them to 3 as well. |
| 2.5 Fourier (C109) | 3 plus one theorem input for the proved form; the integral form and the mod-p cycle add three cited or checked pieces | Primitive roots from whole-number work would remove one piece. The integral form stays a checked limit. |
| 2.12 the undo (C145) | 3: axioms 1a to 1c, through ∘ₖ and its zero only | Nothing to cut: the undo is defined by the operation, not added to it. Its whole-number split bound quotes page 7.4.5, proved there. |

So the math side is in better shape than the physics side: every heading stands on axiom 1's one chain, and what sits
above three is either a library (Mathlib), a limit to continuous numbers, or a record that lists more than the proof
uses. The number-systems split (8 listed to 3, done Dec 17) was the biggest cut; next come moving the finite Mathlib
corollaries into core Lean, then primitive roots.

**Axiom rewordings, made Dec 17, 2026.** Neither changes what follows from the axioms; each
takes a repeated or qualified word out.

1. **Axiom 1b and 1c, one term each.** 1b: *a combined pick takes one from the first collection or one from the
   second.* 1c: *a combined pick may also take one from each, in one of k kinds.* Together they still count
   a + b + k·a·b with no repeats, and 1b alone is plain adding.

## Limits: where the theory stops

Results that mark what the axioms can't do, however they are used (a section kept next to the core
results since Dec 3, 2026). Section 6 keeps the models built on top of the axioms that
were tried and failed; this section is for the edges of the axioms themselves. It has no number so that the section
numbers other pages cite stay put. Nothing here is a core result; each row keeps its own label.

| What | Claim | Evidence | Page |
|---|---|---|---|
| The operation cannot braid three strands | C67 | checked numerically | see CLAIMS.md |
| The operation halves the power set by joining, never by iteration | C20 | proved in Lean | see CLAIMS.md |
| No grouped home holds the octonions: the operation fails to group on them, so no faithful map into anything associative keeps it; the number-system workflow stops at the quaternions, biquaternions and Grassmann | C116 | proved in Lean | [0.4.4.1](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md) |
| Doubling pays one property per step: a doubled level groups only if the level below commutes, so the octonions keep the lift, sizes multiplying and grouping two at a time but not full grouping; sedenions lose two at a time, and their zero divisors compose onto the wall at its real level −1/k. Octonions would enter as cell values only if axiom 7 asked meetings of two to group (a decision left to the maintainer) | C124 | proved in Lean | [0.4.4.2](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md) |
| The operation made symmetric is the Jordan product through the lift; its 3×3 Hermitian home works up to the octonions (the Albert algebra) and fails for sedenions and for 4×4 octonion matrices | C125 | the lift and octonion identity in Lean; the matrix tables checked | [0.4.4.2](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md) |

## Taken from outside, used by no core result

Pages that cite "section 4" for this item mean this paragraph; it sat there until Dec 25, 2026.

- **The Riemann hypothesis, treated as proved** (Dec 2, 2026: dropped as a goal and treated as proved; the
  findings may still be useful, but not as leads on the Riemann hypothesis). A result taken from
  outside the theory, not a piece of the model, so not a forced fit, and no core result uses it. It is treated as proved
  by choice for this work. The proof as reported: *The Alpöge–Claude proof of the Riemann hypothesis explained for the
  Riemann zeta function*, working draft, 21 November 2026,
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper.pdf (by its own account unfinished: its key
  inequality (M) is quoted from a Lean development, not proved in the draft). Its method stands one formal-group rung
  above the operation and doesn't run on it ([6.1.1.30](../topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/README.md)). The Riemann pages (6.1 and 6.1.2) keep every finding, read as results about ζ's zeros and the tools
  around them (heat flow, Lee–Yang, Mayer's operator), not as leads toward the hypothesis. *Might come from:* nothing
  to derive.

# Part II. Causal Composition: the physics built on Root Composition

This part assumes more than Part I does: the axioms below are about nature, not about numbers. It may use anything in
Part I. The axioms are numbered in one run with Part I's axiom 1, so there is no axiom 1 here.

## 1. The physics axioms

**Axioms 2 and 3, local frames that tend to agree: six single-purpose parts** (split Dec 14, 2026, axiom 3 split
in two Dec 18, 2026 and in three Dec 19, 2026; accepted Dec 15, 2026, after review on a branch). Every axiom is to be single-responsibility and
composable. Each part below does one job, and results cite only the parts they use.

<p align="center"><img src="axioms/axiom2_frames.png" width="96%" alt="Four panels on the same six points: 2a the points and their links; 2b a clock at each point with its own hand and size; 2c the same clocks with two points moving, which no point can tell; 3 each hand turned part of the way toward its neighbours'"></p>

- **Axiom 2a, points and neighbours:** each point is linked to some others, its neighbours. The points are a
  collection, so by axiom 1a there are finitely many. *New in words:* every earlier statement took the points and
  their neighbours for granted; finiteness follows the finite rule for axioms (Dec 14) and the grainy space of axiom 6's note.
  *Reworded Dec 17, 2026*: "finitely many" left 2a because it repeated 1a; it was "there are
  finitely many points, and each is linked to some others, its neighbours". Smooth space, where it appears, is a
  limit of finite ones. *Finiteness kept, Dec 15, 2026*, after a check of the pages that use
  space: two results took a continuum as given and now read as limits, the ruler check (C80) and the smooth-soup knots (C110), both now
  restated and checked as grid limits (Dec 15, 4.4.29.30, 4.4.29.37); see the change log.
- **Point, what the word means** (*adopted Dec 29, 2026; a reading of axiom 2a, not an axiom*)**:** a point is a unit of the grid and not a particle. The *grid* is 2a's points and their links, and nothing here
  fixes its shape.
  *What it is for:* one meaning for the word that 2a starts from. No axiom, core result or claim rests on it, and the wording of the axioms is what it was.
  *What is open with it:*
  - **A particle's own time.** A point isn't a particle, so a point's clock isn't a particle's, and there is no time for a particle yet. The counts of the points it passes, added up, don't give it where every
    path has one point at each update, all points count at one rate and none is carried along: that is the same at every speed, and in known physics the traveller ages less ([4.1.7.7](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_7__a-particles-age/README.md)).
    In the reading *each event has an action*, below, "a particle left alone" and "its own clock's time" are said of a particle, so what that clock is, is open too.
  - **New points.** Where space grows, new points are needed, and 2a doesn't speak of them.

  *What it doesn't say:* whether points stay, or come and go. A [proposal under review](#under-review-proposed-axioms-not-adopted) says that free ones come and go.
- **Particle, what one does** (*adopted Dec 29, 2026; a reading, not an axiom*)**:** a particle passes from point to neighbour.
  *Beside locality (3a, below):* where the points and links it passes don't change, this follows from 3a with two conditions. Call a point *quiet* when it holds what it would hold with no particle anywhere, and
  take a particle, for this, to be where points aren't quiet. A point changes only at its own update, and that reads only the point and its neighbours. The two conditions:
  - *Same readings, same step:* where a point and its neighbours hold the same, before and now, an update gives the same.
  - *Same order:* the updates come in the same order with the particle and without.

  Then a point that is quiet now and was before, among neighbours that are quiet now, stays quiet. So a point stops being quiet only where it or a neighbour already wasn't, whatever that order is (by hand, not in Lean). Neither condition is in 3a. The first is
  how core result 2.11 writes a step, and the second is put in. Quiet doesn't mean that nothing happens, since 2.11 allows a rest.
  *Where links change:* points may come and go, or some may travel along, and 3a doesn't say how links change then. There the reading says something of its own.
  *How it is read here:* it speaks of updates. What a reading far away tells about where a particle is isn't counted as passing, and neither is what two far clocks share (*a hidden order*, below).
  *What is open with it:*
  - **What holds a particle together on its way.** The rings and the knot tried on the clock net in three directions shrink away (C101, C103). In a smooth field a knot kept its size with a cost that was added (C110).
  - **What a particle's own time counts,** as above. Core result 2.6 has a moving clock run slow, for a frame in motion (C122). If a particle has a frame of its own, 2.6 would give its time, and what is open is
    how it carries a frame.

  *What it doesn't say:* what a particle is, or whether it takes points with it.
  *Beside "the log is made of events", below:* those who take part are "such points, or paths through them". One way to read that log is to take the paths as the ones that particles take. That is a
  note and not part of what was adopted, and neither reading settles it. No axiom, core result or claim rests on this reading.
- **Axiom 2b, own zero:** each point reads everything against its own zero, a turn and a size together (its clock and
  rulers, one frame). There is no shared zero, and re-zeroing every point changes nothing that can be compared
  (`ClockSync.LocalClocks`, `relink_covariant`, `loop_invariant`). Axiom 6's turns come from this part alone (C119,
  `NoSharedZero.rezero_is_mult`).
- **Axiom 2c, own motion:** a point's zero also covers its state of motion, so no point can tell it is moving (the
  relativity principle). The speed ruler comes from this part (C122, `SpeedRuler.frame_change_is_turn`).
- **Axiom 3a, locality:** an update at a point reads only that point and its neighbours, and changes no other
  point. *New Dec 18, 2026* (split out of axiom 3, since axioms 3 and 6 both lean on locality and each
  concept is kept in its own axiom, as simple as possible). Axiom 3's
  "each update moves a point's zero toward its neighbours'" said this without naming it, and axiom 6's proof used it
  twice: a pull reads only the cell and its two neighbours, and a far reading leaves an unlinked near cell as it was
  (`OwnZeroTick.far_update_is_contraction`'s locality input). It is not the wall: the wall is how fast an update's
  effects can travel, while locality says what one update may touch. **Read on records** (Dec 18, 2026): what this point reads is its own record, so neither the frame a far cell was read in nor the
  far cell's values that share nothing with this point are inputs; an empty slot reads nothing. Read this way, and
  counted member by member (the named reading *ensemble additivity*, below), it gives no signalling for the form of a reading and for a pull on averages (`OwnZeroTick.pull_is_meeting_local`,
  `localReading_iff_readingNoSignal`, `unlinked_far_values_read_nothing`). Since Dec 29, 2026 core result 2.11 speaks of single numbers and rests on *a hidden order* there instead. The wording is unchanged.
- **Axiom 3b, agreement:** neighbouring zeros pull on each other: an update moves a point's zero by a pull from its
  neighbours that is not zero. They tend to be the same, not shared. *Since Dec 19, 2026* this part no longer says
  which way the pull points; toward, not away, follows from 3c. The form of the pull is settled by core result 2.11, on the named reading *a hidden order*
  (a straight line in the displacement, built from meetings with the neighbours); whether it settles to exact
  agreement stays open (section 5). A turn held round a loop of neighbours can't be synced away
  (`ClockSync.loop_invariant`).
- **Axiom 3c, a floor:** the quantity an update keeps (the motion squared plus the pull's strength times the stretch
  between neighbours) has a least value, on a world of any size. *New Dec 19, 2026.* With 2.11's pull this forces
  the pull toward the neighbours and bounds its strength (`OwnZeroTick.floor_iff_strength`); a push or an overshoot
  has no least value and runs away (`keptQ_no_floor`, `off_strength_runs_away`). This is the leapfrog stability bound
  (the CFL condition, Courant, Friedrichs and Lewy 1928) read as an axiom. The floor bounds the strength; it does not
  pick it. On a line, whole numbers leave only strength 1 (`floor_whole_strength`), the marginal edge (Courant number
  1), where the floor holds but isn't strict and a zigzag grows by one a tick (`magic_gap_grows`). In three space
  directions no whole-number strength passes: the floor asks a fraction at most 1/3 per link
  (`three_dims_whole_no_pull`), and below that edge it leaves room for a mass (`dims_mass_window`). Shown on the
  checkerboard pattern, which every even ring, the endless line and the cubic grid have; that the whole grid's kept
  quantity has the same floor for those strengths is the standard leapfrog result, not proved here. Page:
  [4.4.29.32.1.4, rounds 16 to 19](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md).
  The sign of mass rests on "one energy floor for every size of world"
  ([PHYSICS-WITHOUT-TUNING.md](PHYSICS-WITHOUT-TUNING.md), step 6). For the field's own pairs, a kink and an antikink in
  the stretch between neighbours, 3c gives that floor directly: at rest the kept quantity is n·Σ stretch², at least 0
  on a line of any length exactly when 0 ≤ n, and a kink costs what its antikink costs (`OneSignMass.field_floor_iff`,
  `kink_antikink_same`; page [4.4.29.18](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md),
  third pass). These are short facts once the energy is written down, and these pairs are waves, not resting matter
  (`bump_moves`), so they bound the sign of the field's own energy; they are not yet a statement about the mass of
  matter, and energy having weight is a separate assumption.

  *Before (Dec 18 to Dec 19, 2026), kept as it was:* **Axiom 3b, agreement:** neighbouring zeros tend to agree: each update moves a point's zero toward its neighbours'.
  They tend to be the same, not shared. *Since Dec 18, 2026* this part says only the direction (toward, not away);
  which points an update reads is 3a. The form of the pull is now partly settled: it is a straight line in the
  displacement if no far reading may signal, and built from meetings with the neighbours (axiom 6, unflagged Dec 18,
  2026); whether it settles to exact agreement stays open (section 5). A turn held
  round a loop of neighbours can't be synced away (`ClockSync.loop_invariant`).

**Named readings (not numbered).** These sit beside the axioms and are not counted among them. Each is assumed, not derived, and every core
result that uses one says so. *Meetings are combined picks* and *ensemble additivity* are named here since Dec 19, 2026; before, each was stated only under its core result. *A hidden order*, *a far step that adds* and
*any two pages can share a table* were adopted Dec 29, 2026. *The log is made of events*, *what an event is* (adopted Dec 29, 2026) and *each event has an action* say how to read the growing log, and no core result rests on them. Nor, since Dec 29, 2026, does any rest on *ensemble additivity*. Two more readings stand beside axiom 2a, what the word *point* means and what a particle does, and nothing rests on them.

- **Meetings are combined picks:** two cells interact by a meeting in 2.13's sense, axiom 1's combined pick on their
  collections. Core results 2.13 to 2.15, and through them 2.10, rest on it. It replaced axioms 7a to 7c (Dec 18,
  2026): three axioms became this one reading plus a definition.
- **A hidden order** (*adopted Dec 29, 2026; a reading, not an axiom*)**:** of two steps far apart, neither is first, not even in what the two share. In three parts:
  - **(a) a shared step:** two clocks far apart can share one table, with a row for each reading here, a column for each reading there, and a whole number in each cell. Any one cell may hold one
    step more than the two clocks' own parts make together.
  - **(b) every page:** a step at one end acts by one rule on each page of a shared table, one page for each reading at the other end.
  - **(c) no first:** what a shared table shows after both steps is the same, whichever end stepped first.

  *What rests on it:* core result 2.11, on all three parts, and core result 2.16, on (b) and (c).
  *Why adopted:* it is the likeliest picture of what the theory is after, one root under both sides: the straight pull between clocks on the relativity side, and steps that add arrows on the
  quantum side. It is not adopted because it is derived. It isn't.
  *What is missing:* for clocks, a reason for (a) and (b): why two far-apart clocks would share a step, and why each would tick on every page of what they share.
  *What would count against it:* two far steps whose order shows in what they share.
  *What isn't assumed:* that no order shows in what each clock writes from its own readings (from axiom 3a, read on the growing log, `OneHiddenOrder.same_history_in_every_order`), or in a table
  made of the two clocks' own parts alone (with axiom 2b, for any pull, `OneTiedStep.log_of_own_readings_hides_order`).
  *How strong it is:* for a clock's tick, the three parts together are exactly as strong as ensemble additivity (C165). It asks more than ordinary quantum theory does, which allows bent pulls that
  nobody far away can notice; so did ensemble additivity.
- **A far step that adds** (*adopted Dec 29, 2026, and reworded to ask for less on Dec 31, 2026; a reading, not an axiom, and put in by hand*)**:** far away, a step can add up two pages of arrows, so much of each. Neither amount is nought, and together they don't make exactly one whole.
  *What it is for:* it is the far step in core result 2.16. The hidden order says that a step here and a step far away trade places, and this says what one far step does. Nothing else rests on it.
  *What is missing:* any reason for it. *What could become one:* half a clock's tick, the mirror inside a cell ([3.3.3.4.20](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_20__two-mirrors/README.md)),
  has such a step in it (by hand, one of its two rows always is one), where some of each part stays and some is passed on (`FarStepAndRest.shares_without_rest_when_trades_with_far_mirror`), once it is settled how a path's arrow is made from clocks.
- **Any two pages can share a table** (*adopted Dec 29, 2026; a reading, not an axiom, and put in by hand for longer pages*)**:** any two pages of arrows, of any length, can stand in one table that two far ends share.
  *What it is for:* core result 2.16 tries its rule on every two pages, so every two have to be possible. Nothing else rests on it.
  *What is proved already:* for pages of two whole numbers each, one meeting between two paths of two values each can leave any two pages (`SharedTimePath.every_tie_from_one_meeting`), so there nothing is put in. Two blank pages
  are left out; by hand, 2.16 can do without them, since for any true mix the other pages already give f(0) = 0.
  *What is missing:* the same for longer pages. A complex arrow counts as two whole numbers, so two or more of them make a longer page.
  *What could supply it:* one meeting may make every longer table too, up to a common scale (worked by hand, not proved). A reason why a rule would treat a scaled table like the table itself is needed besides
  ([3.3.3.4.5](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_5__hidden-order-forces-adding/README.md#future-work)).
  *What would count against it:* two pages that no meeting can leave, at any scale. Ordinary quantum theory has none: it allows every shared table, up to scale.
- **Ensemble additivity:** a tick adds member by member over the readings a far frame leaves on a shared record, as
  in Gisin's argument. Core result 2.11 rested on it until Dec 29, 2026; none does now. It stays named because 3a's note on the form of a reading and two working pages use it
  ([3.3.3.4.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_1__write-order/README.md) and [4.5.6.2](../topics/4__gravity/4_5_6__shared-records/4_5_6_2__part-ties/README.md)). It is the same statement as no signalling on the pair
  (`OwnZeroTick.localPairTick_iff_steeredPairNoSignal`); it is read from axioms 1b and 3a, not derived from them.
- **The log is made of events** (*adopted Dec 28, 2026; a reading, not an axiom*): the log is made of events. An event says what happened; who took part is a property
  of it, and of those who took part none comes first. One participant's record is a view: the events it took part in, in order.
  *What it is about:* how the growing log is read. That the universe is such a log is claim C25, which is still open. *What it gives:* on the quantum side a tie is
  one event with two parties; on the relativity side there is no shared clock and no first party. *What changes:* for most pages nothing. The log of 4.4.38 is made of
  births with parents, and on 3.3.3.4.13 a birth already names the paths it acts on.
  *Beside axiom 2a:* the points and their neighbours are still where the physics starts. Those who take part are such points, or paths through them, and the reading
  doesn't build points out of events. Since Dec 29, 2026, it takes two or more points (*what an event is*, below), and how a path takes part is open. *Beside axiom 2b:* each point still reads its own view against its own zero.
  *Beside axiom 3a:* an update at a point changes no other point. So an event that two points take part in has to be read as an update at each of them, and not as one
  update that changes two. No page works out yet what one event between two points writes at each.
  *Still open:* what "take part" means. The pages here take it that a neighbour that is only read doesn't take part, since by axiom 3b every tick reads its neighbours, and
  would otherwise be a shared event. That is
  what the pages do so far, and the adopted reading doesn't settle it. With *what an event is*, below, a tick that no neighbour takes part in isn't an event. Page: [3.3.3.4.35](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md).
- **What an event is** (*adopted Dec 29, 2026; a reading, not an axiom*): an event is shared by two or more points, each a neighbour of the others, and it is the same event for each of them.
  *What it is for:* one meaning for the word that the reading above starts from. Nothing in the log belongs to one point alone, and no point of an event comes first.
  *Why a reading and not an axiom:* the axioms and the core results speak of updates and not of events, and nothing rests on this. It says what a word means in how the log is read, and that the universe is such a log
  is open (C25). A result that needed it would be the reason to look at it as an axiom.
  *Beside "the log is made of events":* the two stand together as they are worded. That one says that who took part is a property of the event and that none comes first. This one says how many points it takes.
  *Beside axiom 3a:* an update at a point changes no other point, so an event is an update at each of its points (above). One update by itself is then no event. It could be one point's side of one.
  *Beside "point" and "particle" (at axiom 2a):* no clash. When a particle passes, a point and its neighbour both change, so a passing could be an event of those two. Neither reading says that it is.
  *Beside "a hidden order":* two clocks far apart aren't neighbours, so a step that they share isn't an event of theirs. Where it comes from stays open there: it would have to reach them through events of
  other points, or by paths that met.
  *Beside "any two pages can share a table":* what is proved there takes one meeting of two *paths*. If the two are on two neighbouring points, that meeting can be an event of those points. If both are on one
  point, it needs a second. Two far points share no event, so paths have to bring the table there.
  *What it costs:* on a line, a square grid or a cubic grid, no two neighbours of a point are neighbours of each other. So every event there is between exactly two points, and a tick that takes in all of a clock's neighbours is
  several events, one with each, and not one. An event of three needs three points that are all linked, as in a net of triangles.
  *What is open with it:*
  - **How a particle takes part,** beyond the points it is on. "Or paths through them", above, is neither taken back nor explained.
  - **Whether a clock's tick is an event.** By 3b it reads its neighbours. If a neighbour that is only read doesn't take part, a tick is no event. If all of them take part, the cost above holds.
  - **What each point writes** at a shared event. No page works it out.
  - **Pages with an event of one party.** Each needs a second party, or another word. Their results are what they were: none of them uses this reading.
    - A birth that turns or reads one path: [3.3.3.4.13](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_13__one-record-nothing-reaches/README.md), and 3.3.3.4.14 to 3.3.3.4.16, which build on it. A tick on one path: 3.3.3.4.17 and 3.3.3.4.18.
    - A tick as an event of one clock: 3.3.3.4.34, and [3.3.3.4.35](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md), whose small log has such events too.
    - A turn at a corner of one path: [4.1.7.4](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md). A log with one writer: core result 2.7.
  - **Pages where clocks meet and part,** 3.3.3.4.35 among them. A point shares events only with its neighbours, so there a clock is something that travels, or links change.
  - **Pages where an event is a place in spacetime,** as on [4.1.6](../topics/4__gravity/4_1_6__causal-order/README.md), 4.1.7.6 and 4.4.38. They don't say who took part.

  Page: [3.3.3.4.40](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_40__counted-events/README.md), where it was sentence 1 of a proposal.
- **Each event has an action** (*adopted Dec 28, 2026; a reading, not an axiom*): each event has an action, an amount.
  *Which amounts are known:* one, a clock's tick, which counts as one mark. By *what an event is*, above, a tick is an event only with a second point, and whether it has one is open. The mark is the unit; how big it is as a turn is put in. That is ordinary physics: the action of a particle left alone goes with its own clock's time
  ([4.1.7](../topics/4__gravity/4_1_7__ticks-along-a-path/README.md)). *Which are put in by hand:* all others, among them a collision and any event that two clocks share, sizes
  and signs alike. Nothing here derives them. That the amounts sit on single events, and not on pairs of events, is the reading's own choice.
  *What isn't assumed:* that the action behind a reading is the total over the events behind it, each counted once. That is what adding up over events means, since a
  collection holds each of its events once. Not everything is such a total. A clock's own time isn't, if each event counts one: on an even log a straight clock has heard
  of its ticks squared ([3.3.3.4.38](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_38__one-last-event/README.md)). *What it doesn't say:* that the amount turns an arrow. That is a proposal of its own,
  [under review](#under-review-proposed-axioms-not-adopted), and so is reading where and when as properties of an event.

Nothing is loosened: 2b and 2c say what the Dec 1 to Dec 6 wording said, 2a says out loud what it took for granted,
and 3 is unchanged except that its locality is now its own part, 3a (Dec 18, 2026), and its direction now follows
from a floor, 3c (Dec 19, 2026), which implies the old direction rather than loosening it. Working assumptions outside the axioms stay outside (the cheapest sync cost behind the space
stretch, below). Pages that cite "axiom 2" or "axioms 1 to 3" keep their meaning: axiom 2 is the chain 2a to 2c, and axiom 3 is the
chain 3a to 3c (3c since Dec 19, 2026).

*Before (Dec 1 to Dec 14, 2026), kept as it was:*

- **Axioms 2 and 3, local frames that tend to agree** (local clocks added Dec 1, 2026, and widened to frames
  later the same day, both with the maintainer's approval). The move was to local turns with no shared clock, and a
  synchronization process that tends to make the clocks the same, not shared. So each point carries its own
  clock (its own zero of turn), there is no shared clock, and a sync process pulls neighbouring clocks toward the
  same value. Lean makes the assumption explicit as `ClockSync.LocalClocks`. The sync process's form (a soft sync of
  rates, or Kuramoto-style phase sync) is part of the axioms' stated content but still open; 4.4.29.18 found that only
  a rate sync gives clocks that run slow near a mass. The axioms here don't pick one (both pass every rule), but axiom 6's adopted reading
  that a pull is a meeting does: a pull added to a phase must repeat every full turn, so it can't be linear, and a
  meeting is linear, so that reading means rate sync, unless phases turn by whole numbers round the clock (untested) (round 4 of [4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md), Lean). The two
  questions stand or fall together.
  **Widened to frames (Dec 1).** The question was whether each point's clock should become a whole frame, and it
  did. So each point's clock is a whole frame: a clock and rulers (three of them: the 1 + 3 that one complex dial already
  has, C47), synced with its neighbours as one piece. The stretch then follows if the sync takes the cheapest cost that doesn't
  charge for sliding points around (sliding points is only relabelling, 4.4.29.20); at lowest order that cost is
  Fierz–Pauli's (4.4.29.21). That fairness is a working assumption of the derivation, not part of the approved
  axiom; it comes from a principle (relabelling), not from a target, and 4.4.29.21's Assumptions list it.
  **The count moved to axiom 6 (Dec 2).** The bare "three rulers" (four dimensions) was swapped for flagged axiom 6,
  values are complex, from which the 1 + 3 follows; axiom 2 now says only "a clock and rulers".
  Later the same day that axiom 6 was itself replaced by the two readings that make complex values fall out (axioms 6 and 7
  below), so the count now comes through a derived result (C82).
  **Widened to motion (Dec 6).** The question was whether axiom 2 should cover a frame's motion, and it was
  widened. So a frame's own zero covers its state of motion too, as it covers its zero of turn and its unit of size
  (C119) and its rest (C121): a frame's clock and ruler readings of a step are one two-part value, and a change to a
  moving frame multiplies by one value of the plane, a turn and a stretch (on the relativity plane a hyperbolic
  turn, familiar as a boost), and can't tell which frame it starts from. This is the relativity principle in the theory's
  words; it makes the speed ruler a core result (heading 2.6, C122) instead of a choice of ruler. *Originally from*
  Ignatowski (1910) and Lévy-Leblond (1976), relativity without a light postulate.
- **Axiom 4, long threads: retired Dec 2, 2026, because it follows from axioms 6 and 7.**
  The number stays empty; axioms 5 to 7 keep theirs. It was added flagged on Dec 1, since it read like a patch, with
  the rule: **a meeting can leave a thread whose two
  ends move apart; the thread carries no trade or sync; its two ends are one cell, so reading either settles both; a
  trade with an outsider breaks it.** It was chosen to match entanglement: without it the axioms stop at Bell's 2 (C71,
  Lean), with it a pair reaches exactly 2√2 and sends nothing (C72). All three parts are now results. The no-sync part
  follows from the thread part, 3D space and one light cone (C95,
  [3.3.3.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_1__no-sync-threads/README.md); flag narrowed Dec 2). The thread and one-cell parts follow from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, with the half-turn
  chances (C44) and readings that keep their entry: any meeting beyond local turns ties a pair's one record into a thread
  that local turns can't open or close, and such a reading settles the far end and sends nothing (C98,
  [3.3.3.2](../topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md), Lean for the algebra).
  So entanglement no longer has a patch of its own: it stands on turns as multiplications and on how two cells combine.
- **Axiom 5, the log reads its last x entries: folded into axiom 6, Dec 4, 2026**, by counting a frame's tick as one
  of axiom 6's turns. It is no longer an axiom
  of its own; the number stays empty and axioms 6 and 7 keep theirs. A frame's tick is one of axiom 6's turns, a multiplication by a value of a two-part plane, and such a turn
  done twice is a mix of once and not at all, which every two-entry tick is and no tick reading three or more entries
  is (round 5, Lean). Axiom 2's own clocks, with no shared clock and so no built-in rate, ask every steady run at every
  rate to go on steadily, and on two entries that leaves only the Verlet step y ∘ (y ⊖ y'), with no loss and no time
  direction, for any rule on the operation (round 4, Lean). So x = 2 and μ = 1 come out, and the pull is the second
  difference ([6.2.9.3.1.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/6_2_9_3_1_1__two-entries/README.md), C113). The history below is kept as it was.
  *Before the fold:* added flagged Dec 2, 2026, with the maintainer's approval, after momentum
  was added to the models and raised the question whether it belonged in the axioms. The rule: **each point's next entry is written from its last x entries, not only its last one.** x = 1 is
  plain sync: the frame steps toward its neighbours and keeps no memory of how it was moving, so agreement relaxes but
  never rings. x = 2 is momentum: θ_next = θ + μ·(θ − θ_prev) + (sync pull)·Δt², where the memory dial μ = e^(−γΔt)
  sets how much of the last step carries over (μ = 1 no loss, the Verlet step; μ = 0 back to x = 1). Why: x = 1 alone
  sticks particles on the grain past about 12 cells (C75), and three results so far came out right only with x = 2:
  frame sync ringing at light speed for Hulse–Taylor and GW170817 (4.4.29.23), prices reaching Newton's 1/r behind a
  light-speed front (4.4.29.25), and released particles meeting from 18 cells instead of 11 (C78). Not enough on its
  own: the momentum test still freezes once motion fades (C78). Chosen because the results needed it, not derived, so
  every use is a forced fit ([6.2.9.3.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/README.md)).
  What x = 3 or more would add is open and untested (section 5).
  *Now rests on one reading (Dec 3):* **every motion a frame's update allows is set by the
  pull.** With no time direction (C35, Lean): one entry can't hold a pull at all (only no pull or a flip); two entries
  can, only with no loss, μ = 1, and then every motion is set by the pull; three entries always allow a motion the pull
  doesn't set, a value that stays put or flips each tick ([6.2.9.3.1.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/6_2_9_3_1_1__two-entries/README.md), C113, Lean); more entries
  add more such motions (standard linear algebra, not Lean). So x = 2 exactly and μ = 1. Still flagged: the reading is a
  choice. The cost: lossy runs (μ < 1) carry a time direction, and a lossless update rings and never settles. Replaces
  the earlier reading "the update reads as few past entries as it can", which this now gives.

**Axioms 6 and 7, meetings: four single-purpose parts (axiom 6 moved to the core results Dec 18, 2026)** (split Dec 15, 2026; accepted Dec 15). Axioms are treated like single-responsibility functions: no duplication, each
single-responsibility and composable. An axiom that would need loosening, as axiom 7 would have, is a sign to split it
into smaller, simpler axioms. Since Dec 5 most of what axioms 6 and 7 said has been proved from axiom 2b plus a few readings
(C119, C120, C121, Lean). This split keeps only those readings as axioms, one job each, and lists what is proved as
the core results it already is.

<p align="center"><img src="axioms/axiom67_parts.png" width="100%" alt="Five panels: 6, a cell and its two neighbours meet, and the meeting gives the cell's next tick; 7a, cells a and b meet and their record is one value of the same kind; 7b, (a meet b) meet c equals a meet (b meet c); 7c, two different values leave two different marks; and what follows: turns multiply, a tick is a turn, two cells combine as a product"></p>

- **Axiom 6, a pull is a meeting: moved to the core results (2.11), Dec 18, 2026** (the formal wording
  reviewed and merged). It is no longer an axiom of its own: it
  followed from own zero (2b), locality read on records (3a) and counting by members (1b), by one argument on every dial, and since Dec 29, 2026 it rests on own zero, own motion (2c), locality and the named
  reading *a hidden order* ([2.11](#211-a-pull-is-a-meeting-with-the-neighbours-c121--lean-from-axioms-2b-2c-and-3a-and-the-named-reading-a-hidden-order)). The number stays empty,
  as axiom 5's did, and axiom 7 keeps its. Pages and claims written before then that cite axiom 6 mean this
  result. *Before the move, kept as it was:* the pull on a cell is that cell meeting its neighbours. *Unflagged Dec 18, 2026*
  (the flag first narrowed, then taken off in two steps). **Its straight-line part is
  proved:** a pull that lets no
  far reading send a signal (nothing outruns the wall; Gisin 1990, and Polchinski 1991 on the price of keeping the signals out) is a straight line in the
  displacement, and linear with no pull at rest, already on one shared record of two cells
  (`OwnZeroTick.steeredNoSignal_iff_noSignal`, `noSignal_linear`), so a cubic pull and sine sync, which pass every
  other rule tried (C121), are ruled out. The three reading rules that proof uses are proved too: each member of a
  collection is pulled by its own reading, from totals adding over side picks (`sidePicks_member_by_member`, axiom
  1b); a far reading along u leaves this cell holding Φu, from records adding up and a far reading touching only the
  far cell (`far_update_is_contraction`); and the displacement is an expected value, from no signalling for the reading
  itself (`readingNoSignal_iff_expectedValue`). **That the pull is built from meetings with the neighbours is proved
  too:** a pull that reads only the cell and its two neighbours and keeps the frame's own zero (axiom 2) reads only the
  two differences (`ownZero_reads_differences`), and no signalling through one shared record of the two neighbours and
  a far cell makes it a straight line in both at once (`steeredPairNoSignal_iff_pairNoSignal`), which is the frame's
  rest plus a whole-number meeting of the differences (`pull_is_meeting_steered`); the cross term (l − x)(r − x), which
  passes every rule taken one at a time, signals. **What it rests on:** locality (axiom 3a), axiom 2's own zero, and
  no signalling, which is used as a principle here, not through C98, which leans on axiom 6, so the step is not
  circular. For the pull that no signalling itself follows from locality read on the cell's record and counting by
  members (axiom 1b) (`localTick_iff_noSignal`, `pull_is_meeting_local`, Dec 18, 2026), and the form of a reading
  does too (`localReading_iff_readingNoSignal`), with an empty slot reading nothing, which steering can't see and
  which axiom 3a covers as read on records (Dec 18, 2026). So no signalling is no longer
  a separate assumption; axiom 6 stayed listed as an axiom pending the maintainer's review. On every dial k it holds by the same argument
  once readings count the dial's own steps (`OwnZeroTick.pull_is_meeting_on`, Dec 18, 2026); counted in values, the
  dial-k meeting carries 1c's pair-pick term and signals for every k ≠ 0 (`dialMeet_noSignal_iff`).
- **Axiom 7a, records are values: moved to the core results ([2.13](#213-records-are-values-a-meeting-is-the-operation-c146--lean-from-axiom-1-with-2b-picking-the-build)), Dec 18, 2026** (the question was whether
  7a could be a core result instead of an axiom). It is no
  longer an axiom of its own: once a meeting is defined as the operation acting on the two cells, axiom 1's combined
  pick of their collections, a record is a value of the same kind with one zero, proved in Lean. The number stays
  empty, as axioms 5 and 6 did, and 7b and 7c keep theirs; axiom 7 is now the chain 7b and 7c, and pages and claims
  written before then that cite axiom 7a, or "7a to 7c", mean this result together with 7b and 7c. One word changed:
  for cells with parts (complex cells) the record is a cell of the same kind, with more parts, not a value in the same
  set. *Before the move, kept as it was:* a meeting's record is a value the operation acts on, in the same set as a
  cell's values (axiom 1 read on records; with 2b, each record has one zero, and moving a cell's zero moves the
  record's).
- **Axiom 7b, meetings group: moved to the core results ([2.14](#214-meetings-group-and-turn-with-their-cells-c147--lean-from-the-meeting-of-213)), Dec 18, 2026**. It
  is no longer an axiom of its own: with a meeting as 2.13 defines it, brackets don't matter and a record turns the way
  its cells do, proved in Lean, because picking an item doesn't change it. The number stays empty; axiom 7 was then 7c
  alone. Pages and claims written before then that cite axiom 7b mean this result. *Before the move, kept as it was:*
  meeting a with b and then with c leaves the same record as meeting a with b-and-c already met; the brackets don't
  matter. *Flagged.*
- **Axiom 7c, meetings lose nothing: moved to the core results ([2.15](#215-meetings-lose-nothing-c148--lean-from-the-meeting-of-213)), Dec 18, 2026**.
  It is no longer an axiom of its own: with a meeting as 2.13 defines it, the record keeps both cells, proved in Lean,
  because its side corners are the cells as they are. The number stays empty, and axiom 7 has no part left: what stays
  a reading is 2.13's, that nature's interactions are meetings in this sense. Pages and claims written before then that
  cite axiom 7c mean this result, and those that cite axiom 7 mean 2.13 to 2.15. *Before the move, kept as it was:*
  different values leave different marks in a meeting's record, so each cell's placement keeps its value. *Flagged.*
- 7b and 7c were independent as axioms (both now follow from 2.13's meeting, as 2.14 and 2.15): a placement can pass every other rule and fail grouping (the fifth power z⁵/|z|⁴), or
  group and lose the sign (the size map), so neither follows from the other (`fifth_passes_but_not_grouping`,
  `absr_passes_and_groups_but_loses`). Together, with 2b and 7a, they give one consequence, meeting the empty cell
  changes nothing, J(a, e) = a, the meetings' version of a ∘ 0 = a (`OneJointZero.zero_meets_iff`). That line is a
  corollary, not an axiom: it bundles both jobs and only means them given 7a's one-zero rules, so stating it in their
  place would tie it to 7a, and each axiom should be single-responsibility and composable (Dec 15).

What the old wording said that is now proved, kept as core results and no longer assumed:

- **Steps are multiplications** by a cell's values, each a turn and a stretch: from 2b alone (C119, `NoSharedZero.rezero_is_mult`), on any set.
- **A frame's tick is one of those steps**, reading its last two entries (what was axiom 5): from 2b, 2c and the pull as a meeting (2.11, axiom 6 until Dec 18, 2026)
  (C121, C113; the proof moves a frame's rest as well as its zero, with C119's `NoSharedZero.rezero_is_mult` read on the step, and a frame's rest is
  its state of motion, 2c).
- **Two cells combine as a product** (the tensor product over fractions), and the four-product record: from 2b and
  7a to 7c (C120, Lean, for any number of cells since Dec 8: every adding record of n cells is a mix of the 2^n
  products, `ManyCells.multi_is_mix`, `ManyCells.mix_unique`).
- **Values have fraction parts**: from axiom 1's counts (1a to 1c, the fraction dial built from counts, Dec 14).

Nothing is loosened: 6 says what the Dec 5 tick reading said, 7a says what the Dec 5 "every record is a value in one
set" said (one zero per record was already axiom 2 on records), and 7b and 7c are the Dec 5 pair "meetings group" and
"meetings lose nothing", now each its own part. Every result the old wording gave still follows, now from named parts (C82's complex
values, C98's threads). Pages that cite "axiom 7" keep their meaning: axiom 7 is the chain 7a to 7c, and since Dec 18,
2026 its 7a part is core result 2.13. **Pages and
claims written before Dec 15, 2026 that cite "axiom 6" mean the old rule**, turns at a cell are multiplications by its
values together with the tick; that is now the core results above (C119, C121), and "axiom 6" since Dec 15 means only
"a pull is a meeting". So "axiom 6 follows from axiom 2" on an older page means "turns are multiplications follows from
2b", not that a pull being a meeting is proved.

*Before (Dec 2 to Dec 15, 2026), kept as it was:*

- **Axiom 6, turns at a cell are multiplications by its values (flagged: a patch, unproven until derived).** Added
  Dec 2, 2026, with the maintainer's approval, replacing the earlier axiom 6 ("values are complex", which stood for
  part of that day). "Values are complex" did not read like an axiom, so it was replaced by the two readings found to
  make complex values fall out. The rule: **the ways a cell's value can turn
  are multiplication by values of the same kind.** *Fraction parts (Dec 8, 2026):* a
  cell's values are complex numbers whose parts are fractions (whole numbers over whole numbers), not real numbers;
  statements about real numbers, smooth turns and e^… are read as limits of fraction ones, with the gap bounded
  ([0.9](../topics/0__trunk/0_9__fractions-underneath/README.md), C123, Lean). Turns and changes of moving frame stay
  exact on fractions; Tsirelson's 2√2, an eighth of a turn and half light speed become limits. "Real" values below
  mean values on the number line, now with fraction parts. It is one of the two readings the derivation of complex values
  needed ([4.4.29.32](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md)).
  *Now rests on axiom 2's own zero (Dec 5):* each point keeps its own zero, **its turn and its size both**, so a turn's rule can't
  tell where a cell's zero sits: moving the zero by any value c and then turning gives the same as turning and then
  moving it, T(c ∘ v) = c ∘ T(v). Then T(v) = v ∘ T(e), composition with one fixed value, which multiplies the slope by
  1 + k·T(e): axiom 6's form ([4.4.29.32.1.2](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_2__no-shared-zero/README.md), C119, Lean). The proof works on any
  set, grainy or finite included: it needs no smoothness, no "built by the operation" and no undoing, and undoing comes
  out for free. The two old readings (a turn is built by the operation; a turn can be undone) drop. The condition: the
  zero must move by a size as well as a turn, which reads axiom 2's own rulers as a cell's own unit of size; if the
  zero could move only by a turn, turns whose rate depends on a value's size (the Kerr type) and conjugation would get
  through (Lean). **Still flagged**, for the tick part only, which now rests on one reading (Dec 5, when "a pull is a
  meeting with the neighbours" was adopted as axiom 6's assumption): **a pull on a cell is that
  cell meeting its neighbours.** Axiom 2's own zero, read on a frame's last two entries and on its rest, makes the tick
  see only the step between them, built by the operation, and with no pull the tick is the dual turn 1 + ε on
  (step, now); a pull that is a meeting is built from the steps to the neighbours by the operation, so it is a
  whole-number mix of them on dial 0 and a multiplication on the lift on any dial, and each wave's tick is a turn,
  circular for a pull and hyperbolic for a push ([4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md), C121, Lean). Losing nothing and the light-speed
  wall don't give this: a cubic pull passes both. Nor do the other axioms (round 3, Dec 5): a cubic pull toward both
  neighbours and axiom 3's agreement written as sine sync keep own zero, mirror symmetry, undoing and the wall, and
  neither is a meeting (Lean, checks); the flag would come off if axiom 3's agreement were shown linear in the differences. Built pulls come in whole strengths, and at strength 1 a wave rides
  the wall exactly. The reading replaces "a frame's last two entries are one two-part value", which own zero now
  supplies.
  *Before (Dec 4 to Dec 5):* it rested on axiom 7's reading plus undoing, the weaker
  assumption chosen because assumptions should require less: **a turn can be undone: another turn built by the
  operation returns every value to itself. Values don't wrap round.** With axiom 7's reading this gave axiom 6 (degrees
  multiply when turns are chained, so undoing forces d = 1; [4.4.29.32.1.1](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_1__turns-built/README.md), C112, Lean). That replaced Dec 3's
  "a turn has finite order (Tⁿ = id)", which asked more.
  *Grainy steps (Dec 4):* this doesn't assume smooth space; steps may be grainy. Smoothness, if
  any, belongs to the average over possibilities, including where the grains fall: averaged over random ticks in time,
  the built light-speed rule comes out exactly smooth at every scale, while a fixed grid or fixed space grains get
  there only as the grain shrinks ([4.4.20.1](../topics/4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md),
  finding 18, checked, not Lean). A pointer, not a change to the rule.
  *Covers a frame's tick (Dec 4):* a frame's tick, the step that writes its next entry
  from its last ones, is one of these turns. That widening is what used to be axiom 5: such a tick reads exactly two
  entries (C115's rule, Lean), and with axiom 2's own clocks it is the lossless Verlet step (C113). The plane a tick
  turns in is picked by the pull: dual with no pull, complex while frames ring, split when they run away
  ([6.2.9.3.1.1](../topics/6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/6_2_9_3_1_1__two-entries/README.md)). So a frame's ticks are not all complex, though a cell's values are.
- **Axiom 7, two cells combine as a product (flagged: a patch, unproven until derived).** Added with axiom 6, for the
  same reason. The rule: **the joint values of two cells are the product of their values (the tensor product, taken over fractions since
  Dec 8, 2026; until then the real tensor product).** The
  other reading. *What axioms 6 and 7 pay for together:* with axioms 1 to 3 they are argued to pick complex values over real,
  quaternion and octonion ones (C82; the ingredients in Lean since Dec 7, over the constructive reals and free of choice since Dec 20, 2026, with the step from a shared quarter turn to complex values and the 16-of-16 count; each cell's quarter turn and sync's single turn still argued on the page): octonions break the operation's grouping
  (axiom 1); the clock axioms give one quarter turn per system (energy is a turning rate, C70; each point keeps its own
  zero, axiom 2; 3.1.8) and sync (axiom 3) makes neighbours share it, which a quaternion pair can't hold (its centre is
  real) and reals hold only by hiding part of the joint record from every local read. From complex values come the
  1 + 3 (2×2 Hermitian values have determinant t² − x² − y² − z² and the operation's wall on them is the light cone;
  [0.4.4](../topics/0__trunk/0_4_4__operation-at-levels/README.md) G3, G4; C47) and quantum's complex amplitudes (C61). The
  derivation also reads axiom 3's "tend to agree" as settling to exact agreement of neighbouring quarter turns (section 5).
  *Now rests on four rules (Dec 5, swapped in for "built by the operation itself"):* **every record is a value the operation acts on, in one set; each record has one zero; meetings group;
  and meetings lose nothing, meaning each cell's placement keeps its value.** One zero per record (axiom 2 read on a meeting's record) fixes the joint as one record
  moved by the two cells' placements, the product for cells of numbers, adding with no floor; grouping and losing
  nothing make each placement the value itself, so the joint is the operation, and the tripling z³/|z|² and
  conjugation fail; with every record in one set, the four-product record is picked because every reading that adds
  in each cell is a mix of the four products, so every other record can be read off it, while a·b or a·b̄ alone lose
  pairs. *Corrected Dec 5:* "lose nothing" doesn't mean the record keeps the pair; no record
  that adds in each cell can, since (a, b) and (−a, −b) give the same one (`OneJointZero.four_flip`, `adding_flip`)
  ([4.4.29.32.1.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/README.md), C120, Lean on any sets and two-part cells). The first two rules read axioms 1 and 2 on
  records; "meetings group" and "meetings lose nothing" are new readings. **Still flagged**, for those two readings
  and for records of three or more cells, which are checked by numbers only (eight products of three cells span all
  eight directions), not in Lean [corrected Dec 15, 2026: this line was out of date from Dec 8, when Lean proved any
  number of cells, `ManyCells.multi_is_mix`]. The old reading below drops.
  *Before (Dec 3 to Dec 5, swapped from round 4's "no tear at the wall"):* for finite cells, the product
  follows once **the joint is built from a cell's entries and numbers by the operation itself**, on its dials, with no
  log. Dial 0 adds and dial 1 multiplies after a shift by one, so this is the same as "built by adding and multiplying"
  (Lean, both ways), and then a copy that multiplies and keeps numbers adds, at any degree and cell size (Lean). Round 4's
  reading, no tear at the wall, is shown independent of the operation (a Lean placement multiplies, keeps numbers and
  every value, tears and doesn't add) and no frame or chart removes the wall
  ([3.3.3.3.1](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/3_3_3_3_1__algebraic-joint/README.md),
  C111). No order between cells follows from local frames: B can't see A's re-zeros, which needs clock and rulers
  together (axioms 2 and 6). The wall staying a wall rules out the side-by-side joint, and sync picks the complex half
  (C82). Still flagged: the reading is axiom 1 read literally as the only way anything is made, not derived; it needs
  the flat dial 0 besides a curved one (one curved dial alone can't add, its wall absorbs), values that never wrap round
  (mod 5 a polynomial impostor survives), and no log (a log lets the tear back in); and it fails for infinite cells
  ([3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md), C108;
  [4.4.29.32.1](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/README.md)).
- **Assumptions of the physics:** finitely many points (a collection, axiom 1a), each with neighbours (axiom 2a); each has its own clock
  and its own rulers, one frame (2b), whose own zero covers its state of motion (2c); frames tend to agree with their neighbours (3). Turns as multiplications (from 2b), a pull as a meeting with the neighbours (from 2b, 2c and 3a, with the named reading *a hidden order*; axiom 6 until Dec 18, 2026), a frame's tick as one of them (from 2b, 2c and that pull; axiom 5 folded in Dec 4) and a meeting's record as a value of the same kind (from axiom 1, with a meeting defined as the operation on the two cells and 2b picking that build; axiom 7a until Dec 18, 2026) meetings grouping and turning with their cells (from that meeting; axiom 7b until Dec 18, 2026), meetings losing nothing (from that meeting; axiom 7c until Dec 18, 2026) and two cells as a product (from 2b, that record, its grouping and losing nothing; three or more cells checked by numbers) follow. Complex values and the number of dimensions follow (C82). Nothing else is assumed beyond the named readings of section 1: no length unit, no time direction, no
  shared clock.

## Under review: proposed axioms, not adopted

**Under review** is a status for a drafted proposal that is on main so it can be read, built on and tested in the
open, but has not been adopted (status set Dec 21, 2026; docs/DECISIONS.md). A proposal under review:

- is not an axiom: it is not counted among the axioms in section 1, and the number of axioms is unchanged by it;
- carries the words "under review" wherever it is stated or used;
- holds up nothing adopted: no core result (section 2), no claim in docs/claims.csv, no README headline and no Reality
  Check score rests on it;
- passes its status on: a result that uses it is marked "rests on proposed axiom N, under review" in its page and its
  doc comments, and stays at that status until the proposal is adopted or withdrawn;
- leaves by the maintainer's word only: adopted (it moves into section 1, with a change-log entry) or withdrawn (it
  moves to [Withdrawn proposals](#withdrawn-proposals-kept-as-history), kept as it was, and the results that rest on it are marked "withdrawn").

The same status serves any drafted proposal from now on, an axiom, a core result or a rule.

**Proposed core result 2.11, a pull on the time each clock shows: proposed Dec 28, 2026; under review.** Not an axiom: a change to
what core result 2.11 speaks of and rests on. It was proposed while 2.11 rested on ensemble additivity. Since Dec 29, 2026 the adopted 2.11 rests on *a hidden order* and speaks of single numbers, so most of
(1) is in; what is left to decide is (2).

- **Proposed 2.11 (under review)**, in two parts, the second built on the first:
  (1) *what a pull acts on:* the time each clock shows, in each way that the clocks can stand, and not an average over the ways.
  (2) *the squares are kept:* an update leaves K = Σ over clocks (now − before)² + Σ over links n·(stretch now)·(stretch before) as it was, from every start. Each link has one strength n, the same from both ends, and every clock counts the same in K.
  With (1) and neither a hidden order nor (2), 2.11 would have no proof that the pull is straight.
- *What would follow:* let an update keep each clock's own zero and motion (2b, 2c), and let no clock read how another stood before. Then it keeps the squares exactly when
  next = 2·now − before + Σ over neighbours n·(neighbour − now), on any finite net. So the pull is straight, and equal and opposite on each link.
  In Lean for whole numbers, strengths included. In three directions of space no whole-number strength but nought has a floor (3c), so there it rests on the same algebra and on checks with fractions.
- *What it would trade:* the named reading *a hidden order*, as 2.11 uses it, for (2), which is meant as a stepping stone until it is derived. Nothing is had for free: (2) is as strong as a straight, equal and opposite pull with no rest, in a total where every clock counts the same.
- *Why:* (2) speaks only of what clocks show. It needs no shared table, so neither a reason for two far-apart clocks to share a step nor one for ticking on every page. It also gives pushes that are equal and
  opposite, which 2.11 doesn't. When it was proposed, 2.11's proof gave the pull an average to act on (`OwnZeroTick.pairReading`), which no clock need show; that reason has gone.
- *How (2) could be derived:* it is the same as three things together: a hidden order, now adopted, pushes that are equal and opposite, and nothing pulled when all clocks agree. What is missing is a reason for the last two.
  The hidden order has its own missing reasons, for its parts (a) and (b).
- *What it puts at risk:* a rest, which 2.11 allows today and the size tick ([4.4.36](../topics/4__gravity/4_4__time-study/4_4_36__content-in-the-tick/README.md)) uses for content. With one more term K is kept with a rest too, but then the floor of 3c can go; today's 2.11 meets the same trouble. Strengths that differ at the two ends of a link go as well, because every clock counts the same: in a total that weighs the clocks, it is weight times strength that has to be equal at both ends (by numbers, not in Lean).
- *Proved in Lean, whatever becomes of the proposal:* `KeptSquares.update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps` and `squares_kept_if_and_only_if_order_hidden_and_pushes_returned`.
  Page: [3.3.3.4.39](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_39__kept-squares/README.md).

**The proposal on the growing log, Dec 27, 2026, and what is left of it.** Not axioms: readings of the growing log that the pages build on. They were proposed as one, in three
parts. Part (1), the log is made of events, was adopted Dec 28, 2026. Part (2) was split the same day into two halves with one job each. Its first half, that each event has
an action, was adopted the same day. Both stand with the named readings of [section 1](#1-the-physics-axioms). The second half of (2), and part (3), are the two entries below.

**Proposed reading, an event's action turns the arrow: proposed Dec 27, 2026; under review, kept so by the maintainer on Dec 28, 2026.**

- **Proposed reading, the second half of (2) (under review):** an event's action turns the arrow that goes through it. This is quantum theory's own rule, put in and not derived.
- *What it would give:* the work that an amount does. Without it, an action does nothing to an arrow. With it, an event that a pair shares ties their arrows,
  unless its action is a whole number of turns or one of their own arrows is nought.
- *What would help earn it:* a reason why arrows add and cancel.
- *Proved in Lean, whatever becomes of the proposal* (`LogOfEvents`): counted once, the action behind two readings is each one's own, less the action behind both
  (`jointAction_equal_own_add_own_minus_action_behind_both`). In one small log, where two shared events of actions −1 and +1 and the readings they lie behind are
  put in by hand, that is exactly one tied step, of opposite sign to the action behind both (`jointAction_of_smallLog_equal_oneTiedStep`). A turn w that only the
  pair of arrows gets, put in by hand, ties them by w − 1 times the arrows (`tie_of_shared_turn`; no event or action stands in it). Two clocks that meet three
  times, at places put in by hand, with one step more between them at the second meeting than at the first and the third, share one tied step when read since they
  last met (`clocks_that_disagree_once_share_one_tied_step`).
- *What it would not give:* 2.11's straight pull. A log of events hides the order for bent pulls too. For a straight one both clocks would have to tick on every page of
  what they share, which on a pull is the hidden order again (`page_ticks_on_shared_action_hide_order_if_and_only_if_pair_tick_local`), and which a tick that is
  one number can't do (`no_pull_ticks_as_one_number_on_every_page`). Nor does it say which action an event has. That the action sets an arrow's turn is the proposal itself, not proved.
- *Page:* [3.3.3.4.35](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md). Its theorems don't rest on the proposal.

**Proposed reading, where and when are properties of an event: proposed Dec 27, 2026; under review, kept so by the maintainer on Dec 28, 2026.**

- **Proposed reading, part (3) (under review):** where and when are properties of an event too. Nothing on the page uses this part.
- *What it puts at risk:* axiom 2a starts from points and their neighbours, and reading places as properties of events isn't squared with that yet. *What an event is* (section 1) says an event by the points that share it, so building
  points from events would go in a circle unless events are said another way first.
- *What would make it ready:* the points and their neighbours of axiom 2a rebuilt from events alone.
- *Page:* [3.3.3.4.35](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md).

**Proposed: what a point's time is, and what a pull changes. Proposed Dec 28, 2026; under review.** The axioms use the word *clock* and don't say what
one is. Its sentence 1 was adopted Dec 29, 2026, as the reading *what an event is* ([section 1](#1-the-physics-axioms)). The rest is under review.

- **The proposal (under review)**, two sentences, numbered 2 and 4. Both use the adopted reading; otherwise each can be taken or left by itself:
  1. *Adopted Dec 29, 2026* (what an event is).
  2. **Time:** at each of its events, a point's time is how many events it has shared in up to that one, counted from its own zero.
  3. *Withdrawn Dec 29, 2026* (no last event).
  4. **Pull:** a pull changes how often a point's events happen, counted against a neighbour's events.
- *How to read them:* a *clock* is whatever shows the number in 2. A neighbour that is only read doesn't share in the event. The order of a point's own events comes from
  the log, taken to have no loops. That no point is without neighbours is axiom 2a's. That each shares an event with one is no longer said (*what is open*, below). *How often* needs no shared now: between two events that a point shares with a neighbour,
  count what each of them shared with others, and compare the two numbers. Where the two never share an event again, 4 says nothing. Nor does 4 say that there is a pull
  on time, only what one does.
- *What it costs,* by the sentence that brings it. What the adopted event leaves open is listed with it in section 1.
  - **On many nets, no straight pull on time from every start** (by 2). With events between pairs, two clocks alone never pull on each other, since each event adds one to both. On a line, a
    square grid or a cubic grid, 2.11's pull can't hold for counts from every start: the black points' total less the white points' never changes. 3c's worked cases use
    those nets, and the kept squares (the proposal above) can't hold for counts there either.
  - **No clock has a rate all its own** (by 2). Each event of a point is a neighbour's too. Two clocks alone count at one rate. With events between pairs on a line, a square grid
    or a cubic grid, the black points together gain as much as the white ones.
  - **A count never falls** (by 2). A straight pull can ask for that. So 2c, own motion, holds for counts only at rates of nought and up, and 3c's floor bounds the strength less
    tightly.
  - **Whole events pull hard** (by 2 and 4). On three clocks strength one works. On a flat net of triangles the one rule tried has strength two, and 3c allows at most four ninths
    there, if counts could fall.
  - **A count doesn't turn** (by 2). 2.9's quarter turn would need a source other than the clock.
  - **One frame becomes two things** (by 2). 2.6 and 2.8 treat a clock and its rulers as one frame with one size. A count has its own size, one event. Until it is worked out how
    a frame's clock part comes from counts, both lose their support.
  - **Two conditions from the quantum side** (by 2). Ways add only if the neighbours' counts don't tell which way was taken, and only if the count isn't something the thing
    carries along.
  - **The page's one known amount goes** (by 2), a clock's tick as one mark.
- *What works, by hand and by exact checks, not in Lean:* three clocks, each linked to each. Any two of their events have a clock in common, so the log puts all of them
  in order, with no shared now. Take the counts at events a fixed number apart. For patterns and starting gaps that fit, the straight pull of strength one holds at every
  event, exactly. In most of those runs the comparison in 4 changes along the way.
- *What is open:*
  - More than three clocks with no shared now. Far events have no order there.
  - Whether each point shares an event with a neighbour at all. Sentence 3 said so, together with 1. Nothing does now.
  - Which events come next. Nothing here says that a point has another event. Three linked clocks that agree, with events only where they differ, would stand still.
  - The straight pull is exact when all three clocks' events are counted. Against one neighbour's count alone it isn't. In one run, made
    in shared updates and read against one neighbour's count, the gap between the two came nearer to a straight pull of its own, three times the gap, the more events a
    stretch had.
  - 2.11 and 3c speak of an *update*. If an update is one event, each clock in it moves by one, whatever the gaps. They need a stretch of events instead.
  - What it means to take part in an event. The line on reading, above, is this proposal's choice.
  - Whether clocks near a mass count fewer events, and by the right amount.
  - A travelling particle's own time. Both sentences speak of points. Where all points count at one rate, adding up the events of the points that a particle passes
    gives it the same age at every speed, and in known physics the traveller ages less.
- *Page:* [3.3.3.4.40](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_40__counted-events/README.md), with the arguments and the checks. Nothing else on it is adopted.

**What would change in adopted text, if it were adopted**

| Where | Now | Then |
|---|---|---|
| **2b** (by 2) | "each point reads everything against its own zero, a turn and a size together (its clock and rulers, one frame)" | "each point reads its values against its own zero, a turn and a size together (its rulers)" |
| **3b** (by 4) | "neighbouring zeros pull on each other: an update moves a point's zero by a pull from its neighbours that is not zero" | The same words, said of the zeros of values only. What a pull on time does is sentence 4; that there is one would have to be said too. 2.9 still needs the values' part. |
| **Each event has an action** (by 2) | "*Which amounts are known:* one, a clock's tick, which counts as one mark. By *what an event is*, above, a tick is an event only with a second point, and whether it has one is open." and "*Which are put in by hand:* all others, among them a collision and any event that two clocks share, sizes and signs alike." | "*Which amounts are known:* none. A clock's tick is an event it shares. It adds one to each count, and that one isn't the event's amount. *Which are put in by hand:* all of them, sizes and signs alike." What stands between the two, on the mark and on a particle left alone, goes. |

Sentences 2 and 4 would be new lines among the axioms.

**Proposed: free points come and go, and a particle is a knot that takes some with it. Proposed Dec 29, 2026; under review.** A picture, not tried yet: no proof and no check stands behind it. No adopted text
changes.

- **The proposal (under review)**, in three parts. Each can be taken or left by itself:
  1. **Free points:** free points come and go.
  2. **Knot:** a particle is a knot in the points.
  3. **Carried points:** a particle takes some points with it.
- *How to read them:* as foam. Bubbles come and go, and a knot in the foam holds on to some of them. A *free* point is one that no particle holds. Beside the adopted readings of section 1: a point is still not a
  particle, and the knot passes from point to neighbour while some points travel along.
- *What it could give,* none of it shown:
  - No fixed grid that could be at rest (1). Coming and going isn't enough for that by itself (*no wind*, below).
  - A source for new points where space grows (1).
  - A clock of a particle's own, the points it carries (3).
  - What keeps a knot open, the points it holds (2 and 3).
- *The tests it has to pass:*
  - **No drag** (by 3). A particle in steady motion mustn't slow down from catching points, nor show who is at rest.
  - **No wind** (by 1). Points that stream have an average motion, and that is a rest again. Coming and going doesn't mend it by itself (by hand). A free point with two or more events has a motion of its own, from its
    first event to its last. A scatter of such points that is the same everywhere and favours no motion, with
    finitely many first events to each region on average, doesn't exist (known: the boosts have no finite even measure). So such points favour some motion, and that is a rest, whether they go or not. That they are
    the same everywhere, and finitely many on average, is assumed here; no axiom gives it. Two ways out are open without it (by hand). Points that fly apart evenly from one event, with their own first events after it,
    favour no motion, though they pick out that event. And in one direction of space there is a scatter, the same everywhere and favouring no motion, that has finitely many first events in each region but no finite average; three directions
    aren't settled. Points with one event each escape it too: events scattered at random through space and time pick out no rest (known: Bombelli, Henson and Sorkin 2009). But the same paper finds that such a
    scatter can't be joined into a net with finitely many links at each point without picking a direction, and 2a's points have links. Whether a favoured motion that no point can tell breaks 2c is open.
  - **No trace** (by 3). Two ways to one place add as arrows only if nothing on record tells them apart. Points caught or let go on one way would tell, unless both
    ways leave the same entries in the log. So would a carried clock whose count differed on the two ways. By known physics such a clock cuts the adding as far as its two counts can be told apart (worked out by
    Zych, Costa, Pikovski and Brukner 2011). Neutrons on two ways at different heights do add, and gravity shows as a turn between the arrows (Colella, Overhauser and Werner 1975). So what a particle carries
    mustn't be a record of its way.
- *What it touches:*
  - **2a, points and neighbours.** Its words don't say that the points or links are fixed, though many pages take them so. With no shared now, "the points there are now" means nothing, so the finite collection of 1a
    could be all the points that the log has had so far. That leans on the growing log (C25, open). Another choice is the points behind one event.
    A point that comes has to come with neighbours, and one that goes mustn't leave a neighbour with none.
  - **What an event is** (section 1). If a coming or a going is an event, a neighbour takes part in it. Then no point comes or goes by itself.
  - **3a, locality.** An update "changes no other point". When a point comes, goes or is carried off, its neighbours lose or gain a link. Either that is an update at each of them, or it clashes. It has to be said.
  - **3c, a floor.** The quantity that an update keeps has a part for each link. A link that comes or goes changes it, unless something is said.
  - **Core result 2.11.** A step reads a clock's value before and its value now. A point that has just come has no value before.
  - **A carried point's neighbours.** Links inside the bunch may stay. Those to points outside can't all stay, or the particle wouldn't pass. And a turn held round a loop is safe from the pull only while the
    loop's links hold (`ClockSync.loop_invariant` speaks of links that are there). So what protects a knot on links that change is open.
  - **The growing log.** No clash found. When a point goes, its entries stay, and so does the one that it went. *To go* means that it has no further event.
  - **A hidden order, a far step that adds, and any two pages can share a table.** All three speak of two ends far apart, one step at each. No clash found while the two are apart. But a point that is carried changes
    who is far from whom, so two clocks that share a table can become neighbours, and then the readings no longer speak of them. And when a point goes, its end of a shared table takes no further step. Its entries
    stay in the log, but whether the other end goes on as before isn't said.
  - **The clock proposal above, its costs.** It says that ways add only if the count isn't something the thing carries along. A particle that carries its clock meets that head on (*no trace*, above).
  - **The proposal on where and when, above.** Points that come and go are nearer to events, which that proposal wants to build points from.
- *Known beside it,* from general knowledge:
  - Causal sets have a finite scatter of events for spacetime (Bombelli, Lee, Meyer and Sorkin 1987). There a point is one event. Here it has events, and comes and goes.
  - Quantum foam (Wheeler 1955) and spin foams, where a net of links changes step by step. The likeness is in part 1. There, histories are added up as arrows. Here nothing of the kind is said yet.
  - Particles as braids in such a net (Bilson-Thompson, Markopoulou and Smolin 2007; [4.4.29.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_3__braided-ribbons/README.md)), and knots as particles since Kelvin 1867. That is close to
    part 2.
  - A smoke ring takes its air along, which is close to part 3. So was the ether that bodies drag with them, tried in the 19th century and given up: light from the stars and light in moving water didn't fit a
    full drag. Part 3 has to say why it isn't that.
- *Hunches behind it:* [INTUITIONS.md](INTUITIONS.md), on brief events, on caught events and on knots in a soup.

**What would change in adopted text, if it were adopted:** 2a would have to say that points come and go (by 1), and 3a what an update does to links (by 1 and 3). The new wording isn't worked out.

**Proposed: the crowd rule, what a thing left to run is. Proposed Dec 29, 2026, in new words since Jan 1, 2027; under review.** A rule of quantum theory's kind, put in and not derived. No adopted text changes.

- **The proposal (under review)**, in two sentences. The second uses the first:
  1. **Arrow.** A thing has an arrow at each place and moment, read against the zero there.
  2. **Alike.** Take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there.
- **Beside it, and no part of it (under review):** **Tick.** Carried along the road that a thing goes, its arrow turns with its own ticks.
- *How to read them:* an *arrow* is quantum theory's phase with its size. A *zero* is a turn and a size, one for each point, and a point may choose again at each moment. A *level* is one height, where carrying round any loop of links brings an arrow back as it was. That is the word's meaning here and not a
  claim. *Matches* means in angle and in size. For someone who stands still, the arrows of a running thing are staggered.
- *Before (Dec 29, 2026 to Jan 1, 2027), kept as it was:* "a thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it", and beside it "a tick turns the arrow". *Why it was reworded:* it did two jobs, that there are arrows and that they are alike. And it compared arrows at different places outright, where by
  axiom 2b no zero is shared. Let every point choose its zero anew, and *all alike* can fail, though nothing has happened. In the new words nothing changes then. On a level, read from zeros that fit, the new words are the old ones, so what was proved from those stands. All of this is in Lean. Page:
  [4.1.7.11](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_11__crowd-rule-link-by-link/README.md).
- *What rests on what:*
  1. *The ground floor, Arrow:* no adopted text gives a thing arrows.
     The nearest are axiom 2b, by which each point has a turn and a size of its own, and claim C161, which reads a cell's value now and before as one arrow. By core result 2.9 such values are complex. But those are a point's, and a point isn't a particle. How a path's arrow is made from clocks is open. So it is put in here.
  2. *On it, side by side:* *Alike* and *Tick*. Neither rests on the other. *Alike* names no tick and no turn, and *Tick* doesn't ask that arrows be alike.
  3. *On all three:* a thing runs only the roads on which count times length of a tick is kept, and with that come the two numbers below. This needs more besides: the arrows of all roads down the ramp add, the ramp is the same at every moment, and, for the numbers, how things fall. *Alike* is used on each of the two levels by itself.
- *Beside the proposal that an event's action turns the arrow:* that one is about any event, and *Tick* is about a clock's ticks. A tick's action is one mark (an adopted reading), so for whole ticks the proposal would give it if a tick is an event. That takes a second point (*what an event is*, section 1), and whether a tick has one is open. It wouldn't
  give the turn for a share of a tick, which is used here too, nor how big a turn is. They stay two.
- *What it would give:* let a thing go from one level down a ramp to a lower one, and let the arrows of all roads down the ramp add. The ramp is the same at every moment, so it can't add or lose a turn. Then what
  a clock counts at a level, times how long one of the thing's own ticks takes there, is the same above and below. So a thing speeds up where clocks run slower. With how fast things fall, which is measured, one
  count of ticks then gives both numbers of an acceptance test: how much faster a higher clock runs, and how far a neutron's two arrows come back out of line. For these roads it also gives that
  the thing takes the road on which it counts the most ticks.
- *What it would not give:* why things fall, or why clocks run slower lower down. It ties the two together, and one of them is still measured. Nor does it say where a thing is found, or settle roads other than
  level, ramp and level.
- *What it puts at risk, and what is open:*
  - *Settled on a level, for plain turns:* how an arrow at one place is compared with one at another, when no zero is shared (axiom 2b). It is carried along links, and neither the zeros chosen nor the way taken makes a difference.
  - Axiom 2a with 1a, finitely many points: half settled. The rule speaks of two places at a time, so it can be said on finitely many points. But two points of a net are at one moment for the runner only when its speed is a fraction that fits the net.
  - The rule still means one exact speed and no edge. A real thing's crowd is bounded, with a small spread of speeds: about one part in a thousand for a smooth crowd a hundred stripes wide (by hand, known). How near the results then hold isn't worked out.
  - The adopted reading that a particle passes from point to neighbour. How that goes with an arrow at each place isn't worked out.
  - Whose link. Round a magnet a charged thing's arrow comes back turned and a neutral one's doesn't (known). So a link's turn can depend on the thing. On a level, as meant here, it makes no difference.
  - *Alike* doesn't apply where something is left over round loops, as round a magnet for a charged thing, nor all the way round a spinning Earth, where one moment for those who ride along doesn't close on itself.
- *What would help earn it:* a reason why the arrows of a thing left alone come to be alike.
- *Known beside it:* this is the wave that de Broglie gave to a moving thing (1923 and 1924), and what follows here is known physics. Page 4.1.7.5 starts from a smooth crowd and page 3.4.2.3 from an even one, both put in there too.
- *Proved in Lean, with the rule as a hypothesis:* `MostTicksFromArrows.arrows_run_only_balanced_roads` and `MostTicksFromArrows.both_targets_met_if_things_run_as_crowds_of_arrows`. There *Alike* is
  `AllAlikeForWhoRunsAlong` and *Tick* is `TurnsWithTheTicks`, both as read from zeros that fit and each a hypothesis of its own. Along links they are `ArrowsAlongLinks.AlikeAlongLinks` and `ArrowsAlongLinks.TurnsWithTheTicksAlongLinks`, and
  `ArrowsAlongLinks.alike_along_links_if_and_only_if_alike_from_zeros_that_fit` ties the two. That neither rests on the other is seen by hand, from what each takes, and isn't a theorem. The second theorem also puts in that a
  neutron's arrow counts ticks as a clock does, which is disputed.
  Pages: [4.1.7.8](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_8__two-target-test/README.md), the test, and
  [4.1.7.8.2](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_8__two-target-test/4_1_7_8_2__most-ticks-from-arrows/README.md), the rule.
- *Level ground:* The level-ground test passes, resting on this rule. The slow clock comes out without it, and the electron's stripes need it. Page: [4.1.7.9](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_9__level-ground-test/README.md).
- *Spinning Earth:* The spinning-Earth test doesn't use *Alike*. Its neutron half rests on *Arrow* and *Tick*, along each road. Page: [4.1.7.10](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_10__spinning-earth-test/README.md).

**What would change in adopted text, if it were adopted:** two more named readings in section 1, *Arrow* and *Alike*. No axiom's words change.

## Withdrawn proposals, kept as history

Proposals that were under review and that the maintainer withdrew. Each is kept word for word as it stood (only links are updated), "under review" and all, with a line on why it went and what would bring it
back. None was ever an axiom, and nothing adopted rested on one. A result that rests on one is marked "withdrawn" on its page and in its doc comments, and is history too.

**Withdrawn Dec 29, 2026: no last event.** *Why:* no finite log can show it or break it, and nothing uses it. It clashed with points that come and go. *What would bring it back:* a result that needs it. *What rests on
it:* nothing. *As it stood,* sentence 3 of the clock proposal, proposed Dec 28, 2026, under review: **No last event:** every point has an event, and after each another.

**Withdrawn Dec 29, 2026: that the points stay.** *Why:* the maintainer doesn't hold it. It also asked for a grid that stands still, which picks out who moves over it, and axiom 2c says that no point can tell
it is moving. *What would bring it back:* a way for points to stay without a rest that all of them share. *What rests on it:* nothing. The page behind the proposal,
[4.1.7.7](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_7__a-particles-age/README.md), says what its results need in its place. The other half of the sentence was adopted the same day. The proposal on where and when asks for
points rebuilt from events, and that sits badly with points that last too.

*As it stood,* both parts, proposed Dec 28, 2026. Part 1 and the first half of part 2 were adopted on Dec 29, 2026 and stand in section 1. What is withdrawn is "and the points stay", and what hangs on it.

**Proposed: what a point is, and what a particle does. Proposed Dec 28, 2026; under review.** The axioms start from points and don't say whether a point is a particle. No
adopted text changes.

- **The proposal (under review)**, in two parts. Each can be taken or left by itself:
  1. **Point:** a point is a unit of the grid and not a particle.
  2. **Particle:** a particle passes from point to neighbour, and the points stay.
- *How to read them:* the *grid* is axiom 2a's points and their links, and nothing here fixes its shape. A particle is then a pattern on the points, as a wave in a stadium is
  one on the people, who stay in their seats. Neither part says what holds such a pattern together.
- *What it would give:* one meaning for a word. The hunt's pages on kept turns, waves and knots ([4.4.29](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/README.md)) read
  it so already. *Quantum side:* one particle that may be here or there is two points tied, and particles can come and go while the points stay. *Relativity side:* clocks that
  run slow near a mass (2.8) are clocks at places.
- *What it costs, and what is open:*
  - **A particle's own time** (by 1). For a particle that moves it isn't one point's time, since no point goes with it. Nor is it the counts of the points it passes, added up:
    where all points count at one rate and it is at one point at each update, that is the same at every speed, and in known physics the traveller ages less. On one line of
    space, the average of its turns back, weighed by the arrows' lengths, comes near the known slowing, nearer the less a turn weighs. That is known (the checkerboard), and the
    grid there and the weight of a turn are put in by hand.
  - **A moving frame** (by 2). Core result 2.6 has a moving clock run slow, for a frame in motion (C122). With points that stay, it is open what a frame in motion at a point
    is, and whether a particle has a frame of its own. If it has, 2.6 would give its time, and what is open is how a pattern carries a frame.
  - **A grid at rest** (by 2). 2c says that no point can tell it is moving, and a grid that stands still picks out who moves over it. One way out is that places share no rest
    ([4.4.33](../topics/4__gravity/4_4__time-study/4_4_33__paths-and-frames/README.md), in one line of space). That is about a history of events, and how a grid of points that
    stay could come to it is open.
  - **What holds a pattern together** (by 2). The rings and the knot tried on the clock net in three directions shrink away (C101, C103). In a smooth field a knot kept its size
    with a cost that was added (C110).
  - **New points** (by 1). Where space grows, new points are needed, and 2a doesn't speak of them.
- *Beside the clock proposal above:* its *Time* is a point's time, so with part 1 it isn't a particle's age. Its events are shared by points, so with part 2 a particle takes
  part only through the points on its path, unless that proposal's sentence 1 takes in paths. Its costs depend on the grid's shape, which this proposal leaves open.
- *Beside the proposal on where and when, above:* that one asks for points rebuilt from events, and this one takes points as what lasts. The two aren't squared.
- *Page:* [4.1.7.7](../topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_7__a-particles-age/README.md), by hand and by small checks, not in Lean. Nothing on it is adopted.

**What would change in adopted text, if it were adopted**

| Where | Now | Then |
|---|---|---|
| **2c** (by 2) | "a point's zero also covers its state of motion, so no point can tell it is moving (the relativity principle)" | "a point's zero also covers the state of motion of its frame, so nothing at a point can tell how its frame moves (the relativity principle)" |
| **The picture of axioms 2 and 3** (by 2) | "2c the same clocks with two points moving, which no point can tell" | The picture and its words show two frames in motion at points that stay. |
| **The log is made of events** (by 2) | "Those who take part are such points, or paths through them" | The words stay. A particle takes part by the paths. The clock proposal leaves open whether they stay. |
| **Each event has an action** (by 1) | "the action of a particle left alone goes with its own clock's time" | The words stay. What that clock is, if it isn't a point's, is the first cost above. |

Parts 1 and 2 would be new lines beside axiom 2a.

**Withdrawn Dec 28, 2026: proposed axiom 8, the tick's unit.** *Why:* it fits only the charged leptons it was built on. Both quark families and the neutrinos miss, and with the
quotient at two thirds and the phase at two ninths the muon misses by about one part in a hundred thousand. *What would bring it back:* a reason for the turn, one that wasn't
found by aiming at the leptons. *What rests on it:* rounds 49 to 51, 53, 54, 56, 59 to 64, 67 to 69 and 82 to 102 of 4.4.29.32.1.4, in whole or in part, as each heading says.
Rounds 47 and 48 led to the proposal and don't assume it. The number 8 isn't used again.

*As it stood:*

**Proposed axiom 8, the tick's unit: proposed Dec 20, 2026; under review since Dec 21, 2026.** Kept on a branch from
Dec 20 to Dec 21, 2026, then brought to main under review on the maintainer's decision. It was given a check it was
not aimed at in round 69 and failed it (*Tested* below); it stays under review until the maintainer adopts or withdraws it.

- **Proposed axiom 8, a tick turns as much as it walks (under review)**: in one tick the tip of each cell's own clock hand (its zero's turn,
  2b) walks a distance equal to the hand's length. *Reworded Dec 20, 2026,* on the maintainer's word, so that the axiom
  holds no number: the tick is many small meetings at the quarter-turn, each moving the tip across by a small share of
  the arm, the shares adding to one arm. The turn they close in on is one radian, which comes out of the rule as a
  constructive real (64 meetings already land inside cos 1's bracket, `OwnZeroTick.tangent_walk_lands_on_cos_one`,
  choice-free) instead of being put in. *Single-purpose:* it sets only how far a tick turns a hand; how that turn is
  shared and which hops take it are the results and readings below.
  *Before (Dec 20, 2026), kept as it was:* "one tick turns each cell's own clock hand (its zero's turn, 2b) by one
  radian, the turn whose arc equals the radius."
- *What it would give:* with round 49's ninths (a lemma plus two readings: the clock and shift share a tick's turn equally over the nine points
  of the nine-part numbers, `translation_kept_share_is_a_ninth`) and round 37's two orders of a meeting, the hop
  between generations turns by 2/9 of a radian: the charged leptons' Koide phase, 12.7324° against 12.7328 ± 0.0005°,
  and with Koide's 2/3 a tau mass of 1776.97 MeV against 1776.86 ± 0.12 (the 2/9 phase and this tau mass were
  noticed earlier in Koide's formula, Koide 1982 and Brannen 2006; the proposal would give them a reason)
  ([4.4.29.32.1.4, rounds 47 to 50](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md)).
- *What it puts at risk:* the rule itself is finite (small meetings whose shares add to one arm), but the turn it
  gives is reached as a limit, a constructive real, where every other axiom's values are counts or fractions. It was
  found while aiming at the leptons' phase; the rewording takes the number out of the axiom, and a walk of one arm is
  the one ratio that needs no number, but the choice of that ratio is still what hits the target, so if accepted it is
  a forced fit until a check it was not aimed at passes. The readings it needs stay readings: the generations as the
  slots of the nine-part numbers, one share per order of a meeting, and levels as square roots of masses.
- *Tested (round 69, Dec 21, 2026):* the proposal, frozen into one rule with no choice left (Koide's quotient exactly
  two thirds and a phase of exactly two ninths of a radian for every family of three), hits only the charged leptons it
  was built on. Both quark families miss (phases about 0.100 and 0.052 radians), and the neutrinos' ratio of
  splittings comes out 8.4 times too small, so the advance prediction it makes (the lightest neutrino mass and the sum)
  is already excluded by measured data
  ([round 69](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md#round-69-one-frozen-rule-scored-and-one-advance-prediction-dec-21-2026-rests-on-proposed-axiom-8-withdrawn)).
  *The leptons, tested more sharply:* the phase band that round 69's scorecard uses lets Koide's quotient float. With
  the quotient exactly two thirds and the phase exactly two ninths, as the rule has them, the three masses are fixed up
  to one scale, at 1 : 206.77032 : 3477.47. The measured muon-to-electron ratio is 206.768283 (CODATA 2018, known to
  about two parts in a hundred million), so the rule is off by about one part in a hundred thousand, hundreds of times
  the measurement's error; the tau, at 3477.47 against 3477.23 ± 0.23, is within its error. So the two numbers together
  miss even the family they were chosen for; each alone sits in its band.

**Withdrawn Dec 28, 2026: proposed wall inertia.** *What a wall is here:* the border between two neighbouring cells, where a cell can be a box made of many grid cells. It isn't the
operation's own wall at −1/k, which is light speed (2.6). *Why it was withdrawn:* it is one number for each wall, chosen by hand and derived from nothing yet. *What would bring it back:*
a reason for what holds a wall together (round 25's question). *What rests on it:* rounds 79 and 80, round 78's cell-shape result, and the tension of rounds 81, 84 and 91 to 94,
which is the same number read per area.

*As it stood:*

**Proposed wall inertia: proposed Dec 21, 2026; under review since Dec 21, 2026.** Not an axiom candidate for section 1
in its present form: a modelling piece proposed in [round 79 of 4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md#round-79-giving-walls-energy-dec-21-2026-rests-on-the-proposed-wall-inertia-withdrawn),
listed here so that every proposal under review is on one page.

- **Proposed wall inertia (under review):** a wall between cells has a mass of its own, so the push of the pull on its
  last link moves it. One number per wall, put in by hand. *What it would give:* the push on a wall and the balance of
  pushes follow from the pull (rounds 79 and 80, checked numerically, not in Lean). *What it puts at risk:* the number
  is chosen, not derived; it may come from round 72's reading of mass as a held level, if a wall's cell can hold a level,
  which is round 25's open question (what holds a wall together). Rounds 79 and 80, and round 78's cell-shape result
  through them, rest on it.

## 2. Core results of the physics

The rest of the story told in Part I's section 2, with the same marks: **Lean** (proved in Lean) or **checked** (checked
numerically only). Each heading keeps its number.

### 2.6 Speeds compose by the operation, and its wall is light speed (C10, C114, C122 · Lean)

Velocity addition is the operation (C10, `Relativity.velocity_addition_equal_composition_through_squared_light_shift`). The wall is light speed (a core result since Dec 4): read the lift as the Doppler factor squared, and speed is light exactly at the wall, below it only on the wall's near side; a moving clock stops there and nowhere before; the lean between time and space is hyperbolic, and on real values no lean keeps a circle (so axiom 6's circular turns need axiom 7's complex values). Two catches kept: the wall is light going one way only (the other way sits at infinity, which the operation never reaches either), and past the wall speeds pass light. The reading "lift = Doppler factor squared" was a choice of ruler until Dec 6, 2026; it is now a theorem, the speed ruler below, and only c's value stays a choice of units (4.4.20, H9). *Originally from* Minkowski (1908) and Bondi's k-calculus (1964). Lean: `LeaningHelix.Wall.light_iff_wall`, `below_light_iff`, `clock_stops_near_wall`, `lean_hyperbola`, `undo_flips`, `forced_hyperbola`. Page: [4.4.20.1](../topics/4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md).

The speed ruler (C122 · Lean; a core result since Dec 6, when axiom 2 was widened to cover motion). A frame's own zero covers its state of motion, so a change of frame is a step that can't tell the zero: it multiplies a frame's two-part (clock, ruler) reading by one value of the plane, a turn and a stretch (C119), and speed reads only the turn. Speed is ruler part over clock part; chaining gives (v + w + p·v·w)/(1 + q·v·w), Einstein's rule where the turn is hyperbolic (familiar as a Lorentz boost) and Galileo's where it is parabolic (a Galilean boost); the plane's walls are speeds every frame shares, and the old ruler v = c(s − 1)/(s + 1) is the ratio of the two walls' stretches; with no time direction (C27) in place of isotropy, a moving clock runs at r² = 1 − v²/c². One constant, c, is observed. Along one line only: boosts in different directions are not built (L3). *Originally from* Ignatowski (1910) and Lévy-Leblond (1976); the one-step route from own zero and no time direction in place of isotropy are ours. Lean: `SpeedRuler.frame_change_is_turn`, `speed_chain`, `einstein`, `galileo`, `ruler_is_operation`, `speed_from_lift`, `clock_rate`, `size_one_of_no_time_direction`, `interval_kept`. Page: [4.1.5](../topics/4__gravity/4_1_5__speed-ruler/README.md).

### 2.7 The self-writing log reads back and erases nothing (C28, C29 · Lean)

`GrownHelix.writes_mirror`, `WrittenEdge.write_reads_back`. Pages: [4.4.20](../topics/4__gravity/4_4__time-study/4_4_20__grown-helix/), 4.4.21.

- **The operation alone gives no arrow of time** (C27 · Lean): `GrownHelix.undo_comp`. Page: 4.4.20. A dial that pushes back gives none either (C35, in Limits).
- **Collapse fits the log only as bookkeeping** (C60 · checked). Page: 4.4.28.

### 2.8 Frames that sync: space stretches as much as clocks slow (γ = 1) (C69 · Lean for γ = 1; light and Mercury checked)

Sync of rates sees only differences, so it can't stretch space at first order; frame sync's fair cost forces ruler part = clock part (γ = 1) (`SyncStretch.shift_blind`, `frame_sync_gamma_one`, `cheapest_ratio`). So space stretches as much as clocks slow, from frame sync (a core result since Dec 1); with the lift's e^(−U), light bends 1.751″ at the Sun's edge and Mercury turns 42.98″ a century (checked numerically). The fair cost is general relativity's own defining assumption (the Fierz–Pauli and Deser route), so these are general relativity's numbers, expected rather than a separate success; the fixed spacetime budget per cell follows where nothing pushes on the rulers and fails inside stars. Page: [4.4.29.21](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md).

- **The price of energy at a place is its clock rate** (C70 · Lean for the shadow price, the redshift checked; a core result from Dec 1): one more unit of energy is worth 1 + Φ there, e^Φ with the lift, which is the measured gravitational redshift (Pound and Rebka, GPS); uses the unproven coupling of energy to clocks; the frame budget costs nothing in empty space and ρ + p = Ts + μn inside matter. In Lean, the shadow price of the supply budget is the clock-offset difference (one more unit raises the best cost by exactly the price); with frame sync's fair cost the frame budget's price is the push on the rulers, zero with none; only relative prices are real (`BudgetPrice.shadow_price_is_potential`, `frame_budget_price`, `frame_budget_free`, `numeraire`). Page: [4.4.29.25](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md).
- **Syncing removes every clock offset except turns held around a loop; free links make sync springs in series, K·s/(K + s)** (4.4.29.18 · Lean): `ClockSync.loop_invariant`, `link_syncs_away`, `series_springs`. Page: [4.4.29.18](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md).
- **A 1/r field's slope of the slope is tidal (trace zero; stretch 2, squeeze 1)** (4.4.29.18 · Lean): `ClockSync.tidal_trace`, `tidal_axis_along`, `tidal_axis_across`. Page: 4.4.29.18.
- **The sync pull: 1/r², like clock offsets attract in proportion to the product, a crowd adds up, tides at rung 2, PPN β = 1 from the lift (rate = exp(−U))** (4.4.29.18 · checked). Page: 4.4.29.18.
- **A 1/r² pull from the loose coil's width, if it has no spring of its own; a dragging pattern matching Lense–Thirring** (4.4.29.16 · checked). Page: [4.4.29.16](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_16__slack-and-springs/README.md).
- **Frame dragging from the dial's boost of a static pull (Lense–Thirring, Gravity Probe B)** (4.2.4 · checked, draft). Page: [4.2.4](../topics/4__gravity/4_2_4__gravity-from-theory/README.md).
- **The link turn (from local clocks, now an axiom) and the second coil (quaternion level)** (4.4.29.15 · Lean): `RopeFromLaw.link_covariant`, `ClockSync.relink_covariant`, `left_turn_shared`, `shared_turn_keeps_width`. Page: [4.4.29.15](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_15__rope-from-operation/README.md).
- **Kept turn counts; the cheapest state with its counts can't decay** (4.4.29.14 · Lean): `KeptTurns.total_append`, `cheapest_cannot_decay`. Page: 4.4.29.14.

### 2.9 Values are complex, and one complex dial is one time and three space directions (C82 · Lean, over the constructive reals and free of choice; C47 · checked; rests on turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b) and core results 2.13 to 2.15 (axiom 7 until Dec 18, 2026))

Values are complex: axioms 1 to 3 with turns as multiplications (C119, from 2b) and core results 2.13 to 2.15 rule out real, quaternion and octonion values (Dec 2). C119 and 2.13 to 2.15 come in as the setting of the Lean statements and in the page's argument, not as imported theorems; the same holds for threads (C98) below. In Lean over the constructive reals, free of choice (Dec 20, 2026; with fraction parts since Dec 7): a quarter turn shared by every value makes the complex numbers the values' scalars, for any ring of values (`ComplexFromConstructiveReals.complex_scalars_of_central_quarter_turn`); octonions don't group, no constructive real squares to −1, two quaternion cells share no central quarter turn and two complex cells do (`WhyComplex.rungs_picked`); and two complex cells hide nothing from local reads, 16 of 16 (`WhyComplex.local_reads_see_every_joint_value`). Still argued on the page, not derived: that each cell has a quarter turn with J·J = −1 (the clock axioms' reading, 3.1.8) and that neighbouring cells' quarter turns agree exactly (axiom 3b read as exact agreement, section 5). The complex numbers themselves are built from the constructive reals, choice-free, on page 9.2.5.4.54. One complex dial is exactly one time and three space directions (C47). Pages: 4.4.29.32, 4.5.5.1.

### 2.10 Two cells combine as the tensor product (C120 · Lean, from axiom 2b and core results 2.13 to 2.15, which were axioms 7a to 7c until Dec 18, 2026, any number of cells; earlier routes C108, C111)

*Since Dec 19, 2026:* the tensor product here is the pair block of 2.13's record, not the whole record, which also keeps
the side corners (2.15, step 2); that the pair block is the universal bilinear map is open.

A core result since Dec 3. For finite cells, the product is forced once the joint is built from a cell's entries and numbers by the operation itself (no log); no order between cells follows from local frames, the wall rules out the side-by-side joint, and sync picks the complex half. Partly derived until that reading is derived: it is axiom 7's own reading (it replaced "no tear at the wall", which is independent of the operation, on Dec 3), and it fails for infinite cells; the step from the reading to adding is in Lean for every finite cell. Since Dec 5 axiom 7 rests on four rules instead (every record a value with one zero, meetings that group and lose nothing; C120), which give the product, and the four-product record, in Lean, for any number of cells since Dec 8 (`ManyCells.multi_is_mix`). Since the Dec 15 split those rules are axioms 2b and 7a to 7c, so the product is partly derived: it follows from axioms 2b and 7a to 7c, two of which (7b, 7c) are flagged readings; the older reading above is no longer needed. Page: [3.3.3.3](../topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md). *On fractions (Dec 8):* its Lean holds over any ring, fractions included; the one step that used smoothness, Dec 3's "no tear at the wall" (round 4), is not needed now, and its witness map, which divides by |det|, a square root, isn't even a fraction map (√2 for det = 1 + i, `FractionCore.no_fraction_root2`).

- **Entanglement from turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b) and core results 2.13 to 2.15 (axiom 7 until Dec 18, 2026)** (C98 · checked; the algebra in Lean): any meeting beyond local turns leaves a thread that local turns can't open or close, and a reading that keeps its entry settles the far end and sends nothing; with C95 this replaces axiom 4 (retired Dec 2); the algebra is in Lean. The tensor product (from axiom 2b and core results 2.13 to 2.15, C120) is ordinary quantum theory's source of entanglement, so this is a tidy-up of the assumptions, not an explanation of entanglement. Page: 3.3.3.2.

### 2.11 A pull is a meeting with the neighbours (C121 · Lean; from axioms 2b, 2c and 3a, and the named reading *a hidden order*)

*In plain words:* two clocks far apart each take a step on a table they share, and one cell of it may hold a step that belongs to both. If the table comes out the same whichever clock stepped first, wherever that
shared step stands, the pull between a clock and its neighbours is straight: the clock's rest, and so much for each step of gap.

A core result since Dec 18, 2026; it was axiom 6 from Dec 15 to Dec 18. Until Dec 29, 2026 it rested on *ensemble additivity*.

**Setting.** *Values counted in steps:* a set X with an operation ∘ and a bijection s : X → ℤ such that
s(a ∘ b) = s(a) + s(b) for all a, b ∈ X (`StepCoords`). Its zero is e = s⁻¹(0) and the undo of a is
⊖a = s⁻¹(−s(a)). On every dial k, the multiples of a step g, a₀ = 0 and aₙ₊₁ = aₙ ∘ₖ g, are such a set, since
aₙ ∘ₖ aₘ = aₙ₊ₘ for all k, g, n, m (`dialMultiple_meet`); on dial 0 they are ng (`dialMultiple_zero`). A *step* is a
map N : X × X × X × X → X, a clock's next value from its value before, its value now, and what its two neighbours show now (it reads nothing else, axiom 3a): N(b, x, l, r). A *built value* t(d₁, d₂) is any
expression in d₁, d₂ made with ∘, ⊖ and e alone (`Built`).

**Statement.** For every set X of values counted in steps and every step N on it, if

- (axioms 2b and 2c, own zero and own motion) N(c ∘ ⊖v ∘ b, c ∘ x, c ∘ l, c ∘ r) = c ∘ v ∘ N(b, x, l, r) for all c, v, b, x, l, r ∈ X, and
- (a hidden order) on every table with a row for each of the four values read here and a column for each of the four read at a far clock, the step N used here and then there writes the same value as there
  and then here (`HidesItsOrder`),

then the clock goes on as it went and adds a pull, N(b, x, l, r) = x ∘ (x ∘ ⊖b) ∘ P(x, l, r), and there is a built value t such that, for all x, l, r ∈ X,

  **P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r).**

The other way round holds too: every such step has its own zero and motion and hides its order.

Lean: `FarStepAndRest.step_hides_order_if_and_only_if_tick_of_rest_and_gaps`, for every X at once, so for every dial k. For any finite number of neighbours, on whole numbers:
`KeptSquares.every_clock_hides_order_if_and_only_if_rest_and_gaps`. *Corollary:* a pull that favours neither neighbour is, on dial 0, P(x, l, r) = P(0, 0, 0) + n·((l − x) + (r − x)) with
n = P(0, 1, 0) − P(0, 0, 0) (`OwnZeroTick.mirror_equal_strength`, which asks that the pull sends no signal; that is the hidden order again,
`HiddenOrderGivesThePull.tick_hides_order_if_and_only_if_pull_has_no_signal`).

*What carries the weight:* the hidden order, on tables where two far clocks share a step. Where each clock keeps only its own readings, nobody can tell the order whatever the pull is, bent ones too. One shared step at a
time is enough, if the order stays hidden with it at each of three places in turn: left, right and now here, each against before there
(`OneTiedStep.pull_has_no_signal_when_order_hidden_with_one_tied_step`). With only two of the three, bent pulls pass (checked by numbers, not in Lean).
The statement above asks it of every table. The reading speaks of the two clocks' own parts with one step more in any one cell, and for a clock's tick the two are the same demand
(`OneTiedStep.tick_hides_order_if_and_only_if_hidden_with_one_tied_step`).

*Which numbers it speaks of:* single whole numbers, not averages. The pull is one rule for every whole number it meets, so what comes out holds for the times that clocks show, which is how axioms 3b and 3c use it.
A cell of the shared table is a whole number too, but it belongs to the two readings together and is not the time of either clock alone. Averages follow: taken by counts of steps, and landing on a step, the tick of
the average is the average of the ticks (`HiddenOrderAndAverages.tick_hides_order_if_and_only_if_tick_keeps_average`).

*It is a trade.* The older condition, *ensemble additivity*, says that a tick adds up member by member over many runs, whichever way a far cell was read, with the pull acting on each run's average. For a clock's tick the two
are one condition (C165), so nothing is had for free: what changes is that it speaks of single numbers. The older statement is still proved, as a fact about averages (`OwnZeroTick.pull_is_meeting_local_on`).

*Still open:* why two far clocks would share a step, and why each would tick on every page of what they share.

*The theorem under it:* whatever trades places with a far step that adds up weighted pages, at least two of the weights not nought, is a rest plus fixed shares
(`FarStepAndRest.trades_with_far_row_if_and_only_if_rest_and_shares`). Here the far step is a clock that coasts, with weights 2 and −1.

**Bounds kept.** They were found with no signalling, which for a pull that keeps its own zero is the hidden order of its tick again (C165), so each pull below that signals also shows its order. On dial k, with totals in the dial's values instead of its steps (X = ℤ with ∘ = ∘ₖ and s the
identity, which is values counted in steps only for k = 0), the meeting d₁ ∘ₖ d₂ = d₁ + d₂ + k·d₁·d₂ sends a signal
exactly when k ≠ 0 (`dialMeet_noSignal_iff`): its pair-pick term (axiom 1c) is the cross term (l − x)(r − x), which
passes every rule taken one at a time and signals (`crossPull_steered_signals`). A cubic pull and sine sync pass
every rule but no signalling (`cubic_pull_signals`). That readings count steps is read from round 6's evenly spaced
reading, and on dial k the values along a step are evenly spaced only when k·g² = 0
(`dialMultiple_evenly_spaced_iff`); that this reading must be used is not yet a theorem. *Originally from* nonlinear
updates signalling (Gisin 1990; Polchinski 1991 on the price of keeping the signals out) and steering (Schrödinger 1935; Hughston, Jozsa and Wootters 1993);
ours the derivation from own zero, own motion and a hidden order, in core Lean, free of choice. Corollaries that rest on it: a frame's
tick as a turn (C121, section 1). Pages:
[3.3.3.4.24](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_24__far-step-and-rest/README.md) for the proof from the hidden order, and
[4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md).

### 2.13 Records are values: a meeting is the operation (C146 · Lean; from axiom 1, with 2b picking the build)

A core result since Dec 18, 2026, from the question whether 7a could be a core result instead of an axiom; it was
axiom 7a from Dec 15 to Dec 18. Like 2.11 and 2.12, it adds no
second operation: a meeting is the operation itself, acting on two cells.

<p align="center"><img src="../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/figures/combine.png" width="100%" alt="Three panels: a meeting as a combined pick of 2 and 3 items on dial 2, giving 17; the empty cell leaving B alone with side picks and wiping it out with pairs alone; the seven corners of three cells, the same under either grouping"></p>

**Definition (a meeting).** Cells are finite collections (axiom 1a). On dial k, with κ a collection of k kinds, the
*meeting* of cells A and B is axiom 1's combined pick of their collections: one item of A alone or one of B alone (1b),
or one of each in one of k kinds (1c), `CategoryTheory.TheseK κ A B`, the type that counts the operation on page 7.1.5.
Its *record* is that collection. As an equation, A ∘ₖ B = A ⊔ B ⊔ (κ × A × B). As a picture: two piles of items, and
between them a grid of pairs with each square in k colours (left panel). This defines the word. The
assumption is the named reading of section 1, *meetings are combined picks*: that two cells interact by a meeting in
this sense. The ∘ₖ is the same one that 2.11's pull is built from, now read on the cells' collections.

**Statement, step by step.** Each step gives its equation and what it does to the picture.

1. **The record is a value on the same dial.** |A ∘ₖ B| = a + b + k·a·b = a ∘ₖ b
   (`SetsFromOperation.allTheseK_length`). *Picture:* count the left panel, 2 + 3 + 2·2·3 = 17 = 2 ∘₂ 3; the record
   is one more pile, so it can meet a third cell.
2. **One zero, the empty cell.** ∅ ∘ₖ B ≅ B and A ∘ₖ ∅ ≅ A, one to one (`OneJointZero.combine_empty_left`,
   `combine_empty_right`); on counts any z with z ∘ₖ b = b for every b is 0, since z = z ∘ₖ 0
   (`combine_zero_unique`). *Picture:* middle panel, the empty pile adds no items and no squares, and B comes back.
3. **Moving a cell's zero moves the record's, and brackets don't matter.** (A ∘ₖ B) ∘ₖ C ≅ A ∘ₖ (B ∘ₖ C) for every k
   (`combine_groups`), and on counts J(e, e) = e, J(c ∘ₖ a, b) = c ∘ₖ J(a, b), J(a, d ∘ₖ b) = d ∘ₖ J(a, b)
   (`combine_meets_record_rules`). *Picture:* right panel, three cells give seven corners of a cube (three alone, three
   pair edges in k kinds, one triple in k² kinds), the same corners whichever two meet first.
4. **Cells with parts: the record is the tensor of the lifted cells.** Give each item a part (two parts for a complex
   value, x = x₁ + x₂ i). The record's parts are each cell's parts alone and x_p·y_q for each pair in k kinds
   (`partedRecord`), and through the lift 1 + k·x, entry by entry, lift(record) = (1 + k·x) ⊗ (1 + k·y)
   (`lifted_record_is_tensor`); the empty cell and grouping carry over (`partedRecord_zero_left`,
   `partedRecord_groups`). *Picture:* the table below, the grey corner nothing picked, the orange and blue edges each
   cell alone, the four purple squares the pairs, which are axiom 7's four-product record (2.10).
5. **Same kind, not same set.** The record of two complex cells is a cell with more parts, not a complex number: the
   product x·y is one fixed mix of the four pair parts and loses pairs (`bilinear_factors`, `shared_loses`, round 3).
   *Picture:* the four purple squares fold to one number only by adding them with signs, and two different tables fold
   to the same number.

<p align="center"><img src="../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/figures/combine_parts.png" width="70%" alt="A 3 by 3 table: 1, k·y₁, k·y₂ across and 1, k·x₁, k·x₂ down; the corner is nothing picked, the top row B alone, the left column A alone, and the four inner squares the pairs k²·x_p·y_q"></p>

*In plain words:* if two cells meet by the operation, their record is just another cell: it has the operation's count,
the empty cell is its one zero, and three meetings group. For complex cells the record is a bigger cell of the same
kind, whose pair parts are the four products.

**Why this build (2b picks it).** Axiom 1 offers other ways to put two cells together, and each fails one zero
(axiom 2b read on records): pairs alone (1c without 1b) are wiped out by the empty cell, k·0·b = 0
(`pairs_only_empty_absorbs`, `pairs_only_no_zero`); keeping the two cells as a pair (a, b) keeps two zeros
(`pair_two_zeros`); and side picks alone are not a third reading, they are the combined pick with no kinds, dial 0
(`sides_only_is_dial_zero`). So among these builds the combined pick is the one with one zero.

**What stays a reading, not a theorem.** That nature's interactions are meetings in this sense is the theory's
one-operation reading, the same one axiom 1 makes for cells; this result proves what follows once it is made, and the
definition is no stronger than the old 7a, which already said "axiom 1 read on records". Signed and fraction parts:
the identities hold over any commutative semiring, and reading a negative count as removing a known part leans on the
undo (2.12). 7b's other job (a record turns the way its cells do) and 7c are not touched.

**Bounds kept.** The record of complex cells is not a complex number (step 5). With pairs alone there is no zero, and
the kept pair has two. *Originally from* the coproduct-plus-product construction on finite sets (the "these" or
inclusive-or type), the tensor product of free modules, and the lift 1 + k·x of the circle operation; ours: the
reading of a meeting as that construction with k kinds, and 7a's rules as consequences, in core Lean, free of choice
and of real numbers. Page: [4.4.29.32.1.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/README.md), round 13.

### 2.14 Meetings group and turn with their cells (C147 · Lean; from the meeting of 2.13)

A core result since Dec 18, 2026; it was axiom 7b from Dec 15 to Dec 18. The axiom review found
7b doing two jobs, brackets and turning (its item 3); both follow from the meeting that 2.13 defines.

<p align="center"><img src="../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/figures/turns.png" width="100%" alt="Three panels: A and its pair corner A·y₁; A turned by i, and the pair corner turned the same quarter turn; B turned by i, and a conjugating placement that records conj(iB), turned the other way"></p>

**Setting.** Meetings as in 2.13: the combined pick of two cells' collections, cells with parts allowed. A turn of a
two-part cell by u = a + b·i sends (x₁, x₂) to (a·x₁ − b·x₂, b·x₁ + a·x₂) (`turnParts`), over any commutative ring.

**Statement, step by step.** Each step gives its equation and what it does to the picture.

1. **Brackets don't matter.** (A ∘ₖ B) ∘ₖ C ≅ A ∘ₖ (B ∘ₖ C) for every k, and part by part for cells with parts
   (`OneJointZero.combine_groups`, `partedRecord_groups`). *Picture:* 2.13's cube, the same seven corners whichever two
   meet first.
2. **A record turns the way its cells do.** record(u·A, B) = (u ⊗ 1)·record(A, B): turning a cell turns every corner
   holding its parts by the same turn (`record_turns_with_cell`). *Picture:* middle panel, rotate A and its corners
   rotate with it, the same angle.
3. **The placement is the value itself.** In the record rules J(a, b) = ρ(a)·ρ(b) (`rules_split`), 7b's grouping is
   ρ∘ρ = ρ (`split_groups_iff`); the pick places each part as itself, ρ = id (`combine_meets_record_rules`), so it
   holds. *Picture:* placing a placed value changes nothing.

*In plain words:* a meeting picks items without changing them, so the order of meetings doesn't matter and turning a
cell turns its part of the record the same way.

**Bounds kept.** A placement that conjugates turns the record backwards, −i for a turn by i
(`conj_placement_turns_backwards`, `conj_not_idem`; right panel); the fifth power z⁵/|z|⁴ and the tripling placement
pass other rules and fail grouping (`fifth_passes_but_not_grouping`, `triple_not_idem`). None of them is a pick: each
changes the items it places. What stays a reading is 2.13's, that nature's interactions are meetings in this sense.
*Found on the way, not folded in:* the record keeps each cell (`partedRecord_keeps_left`, `partedRecord_keeps_right`),
which is 7c for the combined pick (now part of 2.15). *Originally from* the naturality of the tensor product under linear maps; ours: the
reading of 7b as a property of the pick, in core Lean, free of choice and of real numbers. Page:
[4.4.29.32.1.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/README.md), round 14.

### 2.15 Meetings lose nothing (C148 · Lean; from the meeting of 2.13)

A core result since Dec 18, 2026; it was axiom 7c from Dec 15 to Dec 18. Round 14 had found the
record keeps each cell; this result takes the rest of 7c from the meeting that 2.13 defines.

<p align="center"><img src="../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/figures/keeps.png" width="100%" alt="Three panels: the corners of the record for cells 1, 1 and for both flipped, where the pair corner reads 1 both times but the side corners read 1 and −1; the pick's placement, the line ρ(a) = a, against the size map |a|, which sends −1 and 1 to the same mark; the count a ∘₁ b as lines in a with slope 1 + b, flat at b = −1"></p>

**Setting.** Meetings as in 2.13: the combined pick of two cells' collections, cells with parts allowed, counts over any
commutative semiring.

**Statement, step by step.** Each step gives its equation and what it does to the picture.

1. **The record keeps both cells.** record(x, y) = record(x′, y′) gives x = x′ and y = y′
   (`OneJointZero.record_keeps_both`). *Picture:* the side corners are the cells as they are; read them off.
2. **It tells a pair from its flip.** For cells 1, 1 and −1, −1 the pair corner reads 1 both times, the side corner 1
   and −1 (`record_tells_flip`). *Picture:* left panel. The bare four-product record can't do this (`four_flip`); the
   pick's record can, because its side corners are not products.
   *Which object is the joint state.* The pick's record is the lifted product (1 ⊕ V) ⊗ (1 ⊕ W): its pair block is the
   tensor product V ⊗ W that 2.10 uses, where (−x)(−y) = xy as bilinearity needs, and its side corners are extra.
   Step 2 is about the full record; the physical joint state of 2.10 is the pair block, and reading it forgets the side
   corners. That this reading is the universal bilinear map, which would make 2.10 a theorem about this record, is
   open.
3. **The placement loses nothing.** In section G's rules losing nothing is ρ one to one, and with grouping it is one
   line, J(a, e) = a (`zero_meets_iff`). The pick's placement is the value itself (`combine_meets_record_rules`) and
   a ∘ₖ 0 = a, so both hold (`combine_loses_nothing`). *Picture:* middle panel, the line ρ(a) = a never sends two values
   to one mark.

*In plain words:* a meeting keeps both cells in its record, as they are, so different cells always leave different
records.

**Bounds kept.** The size map |a| groups and passes every other rule but sends −1 and 1 to the same mark
(`absr_passes_and_groups_but_loses`; middle panel, dashed); it changes the items it places, so it is not a pick. The
record's count, one number, can lose a cell: where k·b = −1 the lift 1 + k·b is 0 and a ∘ₖ b = b for every a
(`count_absorbs_at_minus_inverse`, `count_loses_at_absorbing`; right panel, the flat line). 7c is about the record, not
its count. What stays a reading is 2.13's. *Originally from* the injectivity of the coproduct's inclusions and the
absorbing element −1/k of (R, ∘ₖ); ours: the reading of 7c as a property of the pick, and the side corners as what tells
a pair from its flip, in core Lean, free of choice and of real numbers. Page:
[4.4.29.32.1.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/README.md), round 15.

### 2.16 A step on arrows whose order is hidden takes fixed shares (C152 · Lean; from the named readings *a hidden order*, *a far step that adds* and *any two pages can share a table*, the last two put in by hand)

A core result since Dec 29, 2026.

*In plain words:* far away, two pages of arrows are added up, so much of each. Here, a rule rewrites each page. If nobody can tell which came first, the rule takes fixed shares of what it reads and adds
them up. It has no rest.

**Statement.** Let a rule f turn a list of whole-number arrows into another list, page by page. Let the far step write a·u + b·v from two pages (u, v), with whole numbers a and b, neither nought, and a + b not one. Then the shared table comes out the same
whichever came first, on every two pages, exactly when

  **f(w) = Σᵢ f(eᵢ)·wᵢ,**

with eᵢ the unit arrows. If f also keeps the total of the squares, up to one scale, its columns stand at right angles and are equally long.

Lean: `FarStepAndRest.order_hidden_from_true_mix_if_and_only_if_shares` and `step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_from_true_mix_and_squares_kept`. For the sum and the difference, read by sizes: `order_hidden_if_and_only_if_shares`,
`step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_and_squares_kept` and, for the adding alone, `HiddenOrderForcesAdding.hidden_order_forces_adding`.

*What it stands on:*

- *A hidden order,* parts (b) and (c): the rule acts on each page by itself, and the table shows no first. What the table shows is each arrow with its sign. For the sum and the difference less is enough: there it still holds if only the size of each number can be read.
- *A far step that adds,* put in by hand. Half a clock's tick on the far path would supply it, where some of each part stays and some is passed on (`FarStepAndRest.shares_without_rest_when_trades_with_far_mirror`).
- *Any two pages can share a table,* put in by hand for pages longer than two whole numbers. Two far cells of arrows share one table by 2.10, and it may be tied. For two paths of two whole-number values each, one meeting can leave
  any tie (`SharedTimePath.every_tie_from_one_meeting`; 2.10's corollary on entanglement), so there the reading is proved. The ties are needed. On a table made of the two ends' own arrows alone, some bent steps hide their order too
  (`OneTiedStep.bent_step_hides_order_on_own_arrows`, [3.3.3.4.34](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_34__one-tied-step/README.md)).
- *Signed whole numbers:* the sign comes with the undo (2.12), and the proof covers arrows made of whole numbers. A complex arrow counts as two of them, one for each part. The shares are then shares of the parts: nothing here makes the rule treat a complex arrow as one number.

*What it speaks of:* arrows, neither averages nor the times that clocks show. *What it doesn't give:* that a step keeps the total of the squares, which stays an *if*; how a path's arrow is made from clocks; or a reason for
the joint product: 2.10's own table leans on records that add (C105), and this result doesn't close that.

*The theorem under it* is 2.11's too: whatever trades places with a far step that adds up weighted pages, at least two of the weights not nought, is a rest plus fixed shares, and the rest stays only where the weights total one
(`FarStepAndRest.trades_with_far_row_if_and_only_if_rest_and_shares`). A clock that coasts has weights 2 and −1, so a clock can keep a rest. A true mix doesn't total one, so arrows can't. That is why these are two results: the
pull needs own zero and own motion and no adding put in, and the arrows need the adding and a table for every two pages.

*Originally from* steps that don't add being able to signal (Gisin 1990; Simon, Bužek and Gisin 2001; Polchinski 1991 on the price of keeping the signals out) and the functional equation of Fischer and Muszély (1967); ours one
statement about two orders of two far steps, for any rule, in core Lean, free of choice. Pages: [3.3.3.4.5](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_5__hidden-order-forces-adding/README.md),
[3.3.3.4.24](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_24__far-step-and-rest/README.md).

### Physics corollaries of the math core results

Each reads a heading of Part I as physics, so it sits here and not under that heading.

Under 2.1:

- **Strains compose by the operation (stretch ratios multiply)** (4.4.29.16 · Lean): `Springs.stretches_compose`. Page: 4.4.29.16.
- **Feynman's path weight is the operation at k = i** (C61 · checked). Page: 4.4.28.

Under 2.3:

- **Number systems in physics** (C144 · a position: the algebra in Lean, the reading not proved; rests on turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b) and a frame's tick as a turn (C121, under 2.11)). The join's slices read as physics: the −1 slice as a cell's mass turn, the +1 slices as speed flips, their square-zero sum as a light ray. The wave rule G = a·s1 + b·s2 + c·s3 + m·mt done twice is a² + b² + c² − m² (Klein–Gordon with a mass gap), and in Lean its −m² is this heading's −1 slice: `LeaningHelix.Zigzag.space_wave` is proved from `NumberJobs.complex_in_join` in `Lean_4_4_20_1__MassReading.lean`, which imports 0.4.4.1, so the physics side depends on the math side, as physics work should (a rule since Dec 17). Its five physics supports, none needed by C115: turns as multiplications with a frame's tick as a turn (C119 and C121), the hand-written join of 4.4.20.1 (findings 15 to 19), velocity addition (C10), jet steps (C33) and the wall as light speed (C114). Standard terms: Dyson's threefold way (1962) for quantum theory over the real, complex or quaternion numbers; local tomography (Hardy and Wootters 2012) for the step that rules out real numbers (2.9). Name chosen Dec 17. Page: [4.4.20.1](../topics/4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md).
- **Penrose's spin-network chances, with the lift supplying the 2j+1 weights** (C44 · checked; the coefficients are the standard Racah ones). Page: 4.5.5.

## One job each: the physics axioms in the same audit

The rows of [Part I's audit](#one-job-each-what-holds-up-the-math-axioms-and-core-results) that are about physics axioms.

| Piece | Kind | One job? | What it could become, and what that would take |
|---|---|---|---|
| 3a locality | axiom | yes | Split out of axiom 3 Dec 18, 2026; the setting of 2.11 (axiom 6 until Dec 18) uses it: a step reads the clock and its neighbours only. |
| a hidden order | named reading | a chain of three | Adopted Dec 29, 2026. One demand on one table: (a) and (b) say what the table is, (c) makes the demand. Each part has its letter, and a result names the parts it uses. For clocks (a) and (b) need a reason; with one, (c) alone would be left to assume. |
| a far step that adds | named reading, put in by hand | yes | Adopted Dec 29, 2026. Says what one far step does. It could be earned from half a clock's tick, once it is settled how a path's arrow is made from clocks. |
| any two pages can share a table | named reading, put in by hand for longer pages | yes | Adopted Dec 29, 2026. Says which shared tables there can be. Proved for pages of two whole numbers each. For longer ones it could be earned from one meeting, which may make every table up to a common scale, with a reason why a rule treats a scaled table alike. |
| 3b agreement | axiom | yes | Since Dec 19, 2026: says only that neighbours pull (a strength that is not zero); the direction moved to 3c. |
| 3c a floor | axiom | yes | New Dec 19, 2026: the kept quantity has a least value (the leapfrog stability bound read as an axiom). Gives the pull's direction and bounds its strength: at most 1 per link on a line, 1/3 in three directions (rounds 16 and 19 of 4.4.29.32.1.4); bounds the sign of the field's own pair energy (4.4.29.18, third pass). Open: what picks the strength; whether massive matter is made of the field's pairs; deriving the floor itself. |
| what a point is | reading beside 2a | yes | Adopted Dec 29, 2026. Says what the word in 2a means. Points rebuilt from events, as the proposal on where and when asks, would put a reason in its place. |
| what a particle does | reading beside 2a | yes | Adopted Dec 29, 2026. For a pattern on points and links that don't change it follows from 3a with two conditions, named beside the reading, by hand; a proof in Lean, with the conditions as hypotheses, would make that case a result. Where links change it needs a rule for how they do. |
| what an event is | named reading | yes | Adopted Dec 29, 2026. Says what the word means in *the log is made of events*. Who takes part besides points, and whether a tick is an event, are open. |
| 2a points and neighbours | axiom | yes | Reworded Dec 17: "finitely many" repeated 1a and was taken out; the points are finite because they are a collection (1a). |

The second of the axiom rewordings made Dec 17, 2026:

2. **Axiom 2a without "finitely many".** *Each point is linked to some others, its neighbours.* Finiteness comes from
   1a, since the points are a collection.

## Limits of the physics

The same kind of row as [Part I's Limits](#limits-where-the-theory-stops): edges of the axioms themselves, about space, time and motion.

| What | Claim | Evidence | Page |
|---|---|---|---|
| **A dial chosen cell by cell is only units.** Dials meet by multiplying slopes (the lift forces it), so a value carried round any loop of dials comes back unchanged: a local k gives no curvature and changes no motion. A clock-rate dial (k = iκ) that moves with the sync pull is exactly axiom 5's two-entry write (now axiom 6's tick), and read as the price of energy it is the sized cells of C101, whose rings shrink | C107 | proved in Lean (the price reading's runs checked numerically) | [4.4.29.38](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_38__local-k/README.md) |
| A dial varying only by place can't give non-constant curvature in 3D or 4D (Schur's theorem) | C13 | checked numerically | see CLAIMS.md |
| No derivative rung composes by a power law under boosts | C31 | proved in Lean | see CLAIMS.md |
| A dial that pushes back gives time no direction | C35 | proved in Lean | see CLAIMS.md |

## 3. Merged into section 2

Until Dec 4, 2026 this section listed the core results checked only numerically. They now sit in section 2's story,
under the heading they lean on, each marked **checked**. The number stays so that links to it still land.

## 4. Unproven (added by hand), with how each might be derived

Every piece here is a **forced fit** wherever it is used: chosen to make a model match a target, not derived. Pages that
use one are flagged on the tree ([TREE.md](TREE.md), the forced-fit flag), each saying what was tuned, against what, and
where it broke; claims carry the same flag in the claims table's `forced-fit` column. In the hunt that is 4.4.29.4 to
4.4.29.14, 4.4.29.16 and 4.4.29.18; outside it, see `python3 tools/tree.py`'s count and the `fit` column of TREE.tsv.

- **The rope's two stiffnesses (8 and 1/4).** The operation gives one (4.4.29.15). *Might come from:* the dial k = i
  commutes with one coil and anticommutes with the other; or a coil spring's stretch from its wire's twist (4.4.29.16).
- **The width cost's shape (w² − 1)².** Standard Ginzburg–Landau choice. The only piece found that gives a particle
  core a width, and its knob sets it (radius 1.51/√λ; the axioms' own costs give none, 4.4.29.33.1, C86).
  The lift's own size |1 + k·a|² gives the shape near size 1 (the stretch cost (ln|m|²)², fair to multiplying
  slopes) but not the knob; read as the clock's rate it forbids one, since gravity would fade within half a particle's
  width (4.4.29.33.2, C87).
- **A loose coil with no spring of its own** (needed for a long-range 1/r² pull, 4.4.29.16). The held electron's
  loose coil has one (λ = 1/4), so its pull is screened. *Might come from:* a separate, massless mode of the rope
  (untested).
- **Three space dimensions: now from complex values** (Dec 2). The operation adds none (4.2.4, C46); complex values give
  1 + 3 (0.4.4 G3; C47), and complex values follow from the axioms with turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b) and core results 2.13 to 2.15 (axiom 7 until Dec 18, 2026) (C82).
- **A hidden order (behind 2.11 and 2.16), a far step that adds and any two pages can share a table (both behind 2.16),** three named readings of section 1, adopted Dec 29, 2026. *The first might come from:* the growing log, if the log fixes all that a
  pair shares. For clocks that asks for a number in each cell of the shared table; for arrows an entangled pair is already one record with two ends (2.10), on which acts that mix hide their order
  ([3.3.3.4.13](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_13__one-record-nothing-reaches/README.md), `SharedTimePath.Act.on_comm`). *The second might come from:* half a clock's tick
  (`FarStepAndRest.shares_without_rest_when_trades_with_far_mirror`), once it is settled how a path's arrow is made from clocks. *The third* is proved for pages of two whole numbers each
  (`SharedTimePath.every_tie_from_one_meeting`); for longer ones it *might come from* one meeting, up to a common scale.
- **Meetings are combined picks (behind 2.13 to 2.15), and where axioms 6, 7b and 7c stood** (history: axioms 6, 7b and 7c were the flagged readings a pull is a meeting, meetings group and meetings lose nothing, since the
  Dec 15 split, section 1; axiom 6's flag came off Dec 18, 2026, round 10 below, and 7b and 7c moved to core results 2.14 and 2.15 the same day). Before Dec 15, axioms 6 and 7 were "turns are multiplications by values" and "cells combine
  as a product" (added flagged, Dec 2, replacing "values are complex"); rounds 6 and 7 below derived both from
  the readings that are now axioms 2b, 2c, 6 and 7a to 7c, and the history follows. *Might come from:* axiom 7 from the log having neighbours, not places, so a pair's
  record is the joint record of its two cells (this was axiom 4's thread; since axiom 4 is now derived from axiom 7,
  C98, that route would be circular, and axiom 7 needs a reason of its own); axiom 6 from the lift, 1 + k(a∘b) = (1 + ka)(1 + kb),
  which already makes each step a multiplication. Neither was derived yet (Dec 3). Axiom 7's own reason, Dec 3: for finite cells
  it narrows to one reading, the joint is built from a cell's entries and numbers by the operation itself (3.3.3.3.1,
  C111); no tear at the wall, frames, charts, the append-only log and a log on one dial were tried and don't supply it.
  Axiom 6's, Dec 3: the same reading gives it once a turn uses the cell's value once (then a turn multiplies the slope
  by values on both sides, on any ring; 4.4.29.32.1.1, C112); the reading removes the split rung's quarter swap, but
  the cube v ∘ (v ∘ v) keeps the operation and is no step. Round 2 (Dec 3): "used once" follows if a turn is a clock's
  tick that comes home, on one dial, for values that never wrap (C112, Lean); the cube's ticks never come home.
  Round 3 (Dec 3): undoing is enough, any turn that a built change undoes is a multiplication (C112, Lean), and
  no time direction (C35) gives undoing; a clock alone doesn't give finite order (a step that isn't a whole fraction of
  a turn never comes home).
  Round 4 (Dec 4): the undoing itself isn't derived. C35 shows one two-way rule, not that every turn must undo;
  "loses no information" isn't enough on whole numbers (the cube keeps it, yet no built turn undoes it; C112, Lean),
  and on complex values it would be circular. Missing: every step can be run backward by a step the operation builds.
  Round 5 (Dec 4): "a turn and its undo are both smooth, the wall included" also forces a multiplication, with
  no wrap-round or complex values (C112, Lean on rationals): a power is flat at the wall, so its undo is infinitely
  steep there. It rests on the wall, a cousin of "no tear at the wall" (independent, C111), so it is a new reading, not
  a derivation; on built turns it says the same as undoing.
  Round 6 (Dec 4; adopted Dec 5): a turn that can't tell where a cell's zero sits is a
  multiplication, on any set (C119, Lean), so axiom 2's own zero, turn and size both, gives axiom 6 with neither
  reading above. Moves by turn alone let size-dependent turns through. What stays open is the tick part (section 1).
  Round 7 on the tick (Dec 5; adopted the same day): own zero on a frame's record and rest gives the
  no-pull tick as the dual turn; a pull that is a meeting is linear (C121, Lean). What stays open is why a pull is a
  meeting (now axiom 6); a cubic pull keeps every other rule tried.
  Round 8 on the tick (Dec 17; flag narrowed Dec 18, 2026): no signal outrunning the wall
  makes a pull a straight line, for every pair of collections at once (`OwnZeroTick.noSignal_iff`) and already through
  one shared record of two cells read in two far frames, {c, c} against {c + 1, c − 1} with the same mix
  (`steeredNoSignal_iff_noSignal`); the cubic pull signals. Known: Gisin 1990, Polchinski 1991 on the price of keeping the signals out, steering from
  Schrödinger 1935 and Hughston, Jozsa and Wootters 1993; ours: the core-Lean whole-number proofs. What stays open is
  why a pull is built from meetings with the neighbours
  ([4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md), rounds 5 to 7).
  Round 9 on the tick (Dec 18, 2026; taken off the flag): the three reading rules round 8 used
  (the update Φu after a far reading, the displacement as an expected value, each member pulled by its own reading)
  follow from totals adding over side picks, records adding up with a far reading touching only the far cell, and no
  signalling for the reading, through the parallelogram law (Jordan and von Neumann 1935); a quartic reading signals.
  Round 10 on the tick (Dec 18, 2026; flag off): own zero makes a pull read only
  the two neighbour differences, no signalling on that pair makes it a straight line in both and so a meeting
  (`OwnZeroTick.pull_is_meeting`), and that no signalling is built from one shared record of the two neighbours and a
  far cell (`pull_is_meeting_steered`). The cross term passes every rule taken one at a time and signals; steering
  each neighbour on its own lets it through. Known: Cauchy's and Jensen's equations on ℤ² (elementary), steering;
  ours: the core-Lean, choice-free proofs.
  Axiom 7, round 7 (Dec 5; adopted the same day): one zero per record, meetings that group and
  lose nothing, and every record a value in one set give the product and the four-product record (C120, Lean for two
  cells; any number of cells in Lean since Dec 8, `ManyCells.multi_is_mix`), replacing "built by the operation itself".
  "Lose nothing" means each placement keeps its value (corrected Dec 5: no adding record keeps the pair itself).
  What stays open is why meetings group and lose nothing (axioms 7b and 7c from Dec 15, core results 2.14 and 2.15 since Dec 18, 2026, from 2.13's meeting).
- **The sizes ħ and G.** The log's cell fixes only cell/tick = c (C53).
- **Newton's static pull** in 4.2.4's frame dragging. *Might come from:* the slack test's width field (4.4.29.16),
  or the sync pull of local clocks (4.4.29.18).
- **Axiom 4, long threads: retired Dec 2, 2026.** Now derived from axioms 6 and 7
  (C95, C98; section 1 and section 2.10).
- **The exponential clock and rulers: retired Dec 2, 2026.** Now in section 6.
- **Axiom 5, the log reads its last x entries: folded into axiom 6, Dec 4, 2026.** Now
  follows from axiom 6 covering a frame's tick and axiom 2's own clocks (C113; section 1). The rounds that led there:
  (added flagged, Dec 2; 6.2.9.3.1, C78). *Might come from:* the
  append-only log already keeps every past entry (C25), so reading more than the last one costs nothing new; what is
  missing is why an update should read the last two and not one, or three. A start: a frame's pair of last entries is
  its rate, and the clock axiom already makes the rate a physical thing (the price of energy is the clock rate, C70);
  if the sync pull acts on that price, a second entry is forced. Untested.
  Dec 3: no time direction (C35) does most of it. One entry can't hold a sync pull with no time direction, and two can
  only with no loss, μ = 1 (6.2.9.3.1.1, C113, Lean); what's left is why not three (read: fewest entries), and lossy
  runs (μ < 1) carry a time direction.
  Round 2 (Dec 3): three entries with no time direction exist but always carry a motion the pull doesn't set (stay put
  or flip; C113, Lean), so "fewest entries" comes down to "every motion of a frame is set by the pull".
  Round 3 (Dec 4): that reading is the same as "with no pull, a frame's clock runs steady" (its reading changes
  by the same amount each tick, any rate allowed). That alone forces the two-entry Verlet step with no loss, makes the
  pull the second difference, and gives three entries a motion no pull set (C113, Lean). It is a statement about axiom
  2's clock; whether axiom 2 already says it was left for the maintainer to decide.
  Round 4 (Dec 4): the operation alone doesn't force it. For any rule, every steady rate pins the two-entry
  step, but a three-entry rule built by the operation alone is fair to every zero, keeps steady runs and has no time
  direction, yet lets a free frame speed up (C113, Lean). What is left is "a frame reads two entries" (6.2.9.3.1.1).
  Round 5 (Dec 4): a tick is a turn by a two-part value (C115's rule) exactly when it reads two entries (Lean),
  so axiom 5 would follow from axiom 6 if a frame's tick counts as one of axiom 6's turns. The fold was made the
  same day.
- **A point is a unit of the grid and not a particle, and a particle passes from point to neighbour** (two readings beside axiom 2a, adopted Dec 29, 2026). Assumed; no result rests on them. *The first might come from:* points and
  their neighbours rebuilt from events alone, which the proposal on where and when asks for. *The second might come from:* axiom 3a, as it does already, with two conditions named in
  section 1, for a pattern on links that don't change. Where they change, a rule has to say how.
- **The log is made of events, and each event has an action** (two named readings of section 1, adopted Dec 28, 2026). Assumed; no result rests on them. *The first might come from:* something that can be had
  from events with parties and not from records kept one by one. The step that clocks share after they met and disagreed is a first small one
  ([3.3.3.4.35](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_35__log-of-events/README.md)). *The second might come from:* a rule that gives the amount of a shared event from
  the log itself; today it is known for a clock's tick only.
- **An event is shared by two or more points** (the named reading *what an event is* of section 1, adopted Dec 29, 2026). Assumed; no result rests on it. *It might come from:* a rule for updates in which a point changes only together
  with a neighbour.
- **Every mass slows its clock the same way.** Needed for the sync pull to attract every pair (4.4.29.18); opposite
  offsets repel. *Might come from:* a knot holding turns always lagging the sea (untested).
- **The Riemann hypothesis, treated as proved:** mathematics, so it moved to Part I ([Taken from outside](#taken-from-outside-used-by-no-core-result)) on Dec 25, 2026.

## 5. Open questions

- **Local turns: decided** (Dec 1): folded in as local clocks with no shared clock and a sync that tends to
  make them the same (section 1). An earlier working conjecture, a shared seed, is recorded in docs/INTUITIONS.md,
  not in the axioms.
- **The sync process's form:** a soft sync of rates or Kuramoto-style phase sync? 4.4.29.18: phase sync locks every
  clock to one rate, so no clock runs slow; rate sync gives time dilation. Not decided.
- **Space stretching with the clocks (γ = 1): decided** (Dec 1). The axioms as they stood left space flat
  (4.4.29.20, Lean). The added rule rate × length = 1 read as a patch, so axiom 2 was widened to frames instead, and
  the stretch now follows (section 2.8, C69). The patch is no longer needed for light or Mercury; its exact
  form past first order (no horizon, a shadow 4.6% wider) stays a forced fit, not in the axioms.
- **Frame sync past first order:** does the frames' own self-sync (Deser's completion, which is full general
  relativity) agree with the lift's e^(−U) clock at second order and beyond? General relativity's does to the order
  Mercury tests; whether a horizon forms is open. 4.4.29.23: with rulers composing like clocks the whole jet is the
  exponential metric, which parts from GR only where GR's budget (rate × length) leaks by U²/4; no horizon, shadow
  4.6% wider. Flagged Dec 1, then **answered Dec 2**: frame sync kept fair to relabelling at every order
  gives general relativity exactly in empty space (4.4.29.30, C80), clock e^(−U) through second order and a horizon; the
  exponential failed GW250114's ringing (C79) and was retired (section 6). Whether C80 joins the core results is
  pending the maintainer's review. **What C80 leans on** (4.4.29.31, C81, Dec 2): of Lovelock's conditions, the axioms give a metric with one
  time direction, locality, and fairness to turning each frame (no shared clock forces loop turns; a plain sync sum
  fails) and to renaming cells; smoothness and second order hold only far above the cell; four dimensions follows from complex
  values, derived (C82) from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15 (which rest on the named reading that meetings are
  combined picks, section 1). Fairness to sliding points in four dimensions was the hardest piece. On a finite grid (Dec 15) it holds exactly at
  first order on every grid (`SlideFairGrid.curvature_of_slide_eq_curvature`), cannot hold exactly past first order on
  a fixed curved grid (Bahr and Dittrich 2009, kept), and holds for whole-region loop-turn totals as the grid refines
  (Cheeger, Müller and Schrader 1984, proved for positive signature; spacetime signature still unproven here). Lovelock also leaves a cosmological
  constant free.
- **Does agreeing have momentum?** The axioms say frames tend to agree, not whether that agreement rings. Relaxing sync
  gives gravity's statics but carries no wave; the Hulse–Taylor decay and GW170817 need a ringing sync at light speed
  (4.4.29.23). **Decided, flagged** (Dec 2): added as axiom 5, the log reads its last x entries, with x = 2
  giving momentum (section 1); kept in section 4 as unproven until derived. Folded into axiom 6 Dec 4 (C113).
- **What puts the clock net at its critical point?** The net the axioms build is the 3D XY model, with one fixed
  point of its flow near temperature 2.23 (4.4.29.33, C84), where agreement spans many cells. It needs one cost per
  cell, which the axioms don't set. A lossless net doesn't drive itself there: it keeps its starting cost (4.4.29.34.2,
  C91), and the plain no-shared-zero start lands 1.7% below it on the cubic grid only; on random 3D nets it lands 12% below or
  48% above (4.4.29.34.2.1, C93), so that was the grid's. Untested: a net cooling through it. Free clock sizes
  (axiom 6 allows any value) don't widen particle cores near it (4.4.29.33.1, C86): the turns crowd the net instead.
- **Does sync settle to exact agreement?** Deriving complex values (C82) reads axiom 3's "tend to agree" as
  neighbouring quarter turns ending exactly equal. If they never quite settle, a small hidden joint record (as in real
  quantum mechanics) would remain. Untested.
- **What would a longer memory add (x = 3 or more)?** Untested. Reading three or more entries lets the update see
  how the rate itself is changing, which in the continuum means third and higher time derivatives. Known warnings:
  equations with higher time derivatives carry extra modes, often with negative energy (Ostrogradsky 1850; Woodard
  2015 reviews it), and multistep updates past two entries can grow spurious solutions (Dahlquist 1956). So larger x
  might give new physics, or might only bring instabilities. Possible tests: whether x = 3 unsticks the frozen particle
  grid of 6.2.9.3.1, and whether it keeps the 1:2:3 ringing of 4.4.29.23 stable.
- **Entanglement: derived from axioms 6 and 7** (added as flagged axiom 4, Dec 1; its no-sync part derived
  Dec 2, C95; the rest derived and axiom 4 retired the same day, C98). Entanglement now stands or falls with
  axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15. Axiom 7 is the tensor product, which is where entanglement comes from in ordinary quantum
  theory, so this sorts entanglement under axioms 6 and 7 rather than explaining it. Still open: deriving 6 and 7 themselves, and the assumption that a reading keeps its entry
  (motivated by the log erasing nothing, C25, but not proved from it) (3.3.3.2).
- **What sets a mass?** Nothing in the axioms yet (4.4.29.34, C89). A lone charge's cost grows as π·ln(box) without
  limit, a charge and its opposite cost 2π·ln(distance) for any distance, and the clock's turn waves are massless; the
  only wave gap and particle width come from the unproven size-holding knob. Something would have to set a scale
  between the cell and the box. The only knob-free numbers, squared turn counts, miss the lepton ratios by about 5%.
  The only such scale found in the axioms' own net is closeness to the critical point (4.4.29.34.1, C90): just above it
  clock waves get a mass that runs to zero there, but how close is a cost per cell the axioms don't set; the dial k and
  axiom 5's memory dial set none; and the charge-2 state there is two waves, not a lepton ratio.
  Nothing in the axioms sets how close: a lossless net keeps the cost it starts with (4.4.29.34.2, C91). Started with
  no shared zero (random turns at rest) the 3D net lands 1.7% below its critical point with no knob, but 2D lands far
  too hot and 4D on the agreeing side, and the width it gives is about 7 cells, not the powers of ten masses need.
  On random 3D nets the near-miss fails (4.4.29.34.2.1, C93): it was the cubic grid's.
- **Where quark colour comes from.** Nothing in the axioms yet. Three equal coils sharing one link turn give colour in
  thirds (4.4.29.11.4, C94, a forced fit): a quark can't be alone, one of each colour is neutral and pulls together,
  three of one colour repel, flux comes in thirds. But the binding has no string, the colours never change into one
  another (not SU(3)), and the three equal coils are chosen by hand, not derived; not added. Bent strands in full 3D give no string
  either (4.4.29.11.5, C97): the pull is the flat log per length summed along the pulled-out stretch.
- **What sets a body's pull?** Bodies move on their own clocks, so Misner's "nothing moves" objection to Yilmaz misses
  us, but two and three bodies match general relativity (EIH) only if each body's pull is weighted by its clock rate,
  m e^(−U), which reads as C70's energy price applied to sources (4.4.29.27). Not added; pending the maintainer's decision.
- Open claims, not folding questions: the append-only log (C25), Kerr from a shift (C26).

## 6. Ruled out (models tried on top of the axioms that failed)

Limits the axioms set by themselves are in [Limits](#limits-where-the-theory-stops), next to the core results.

- Coils on links alone can't hold a tangle; one stiffness gives the electron no size (4.4.29.15).
- Heavier particles as more turns in one place: masses would go as squared counts, and the muon/electron (206.77)
  and tau/muon (16.82) ratios miss the nearest squares by about 5% (C89).
- A plain spring net, with knots that draw in slack, doesn't pull a second knot (4.4.29.16; Eshelby 1956).
- A shared clock (every clock pulled toward one absolute rate) screens the sync pull to a short range (4.4.29.18).
- Clocks alone as gravity: a clock field leaves space flat, so light bends half as much as measured (4.4.29.18;
  Nordström's scalar gravity fails the same way).
- Slack and springs as the stretch: moving the net's points never curves space (4.4.29.20; Saint-Venant 1864, Lean).
- Rate sync as the stretch: only differences between clocks are real, so syncing rates stretches cells by U², not U
  (4.4.29.21, Lean).
- Entanglement from a shared start (common descent): stays at Bell's 2 (C71, Lean; 3.3.3).
- Long threads that sync or trade like short ones: they send messages faster than sync and change the field around a
  mass by up to 31%; any leftover message on a long thread is a message (C73; 3.3.3). A few such links in a random 3D
  net also make it a small world, not 3D: with 2% of links long, 95% of 8000 clocks are within six links (C93). Rarer
  or weaker syncing threads don't escape either: any share ends 3D at large scales and any strength outruns light
  (C95; 3.3.3.1).
- Sources built from bare masses: the double pulsar's orbit would turn 8.3% fast and an unequal pair would push
  itself, 13 times PSR B1913+16's spin-down (4.4.29.27).
- Negative energy as information waiting to be erased, read literally: in a log that erases nothing every low would be
  permanent, yet a low made by using a record refills as the record's write cost arrives (C76; 4.4.29.28). Classical
  frames can't go below the agreed state at all; lows need the quantum level (ħ, unproven).
- The exponential clock and rulers (rulers composing like clocks at every order, C74; Papapetrou and Yilmaz's metric).
  Flagged Dec 1, and kept flagged for a while because it fit so well (curvature falls right out of it); retired
  Dec 2. Why: spun, it rings about 15% low at GW250114's spin and fades about a third too fast at
  any mass and spin, so no refit rescues it; GW250114 needs the rulers' second-order term c ≥ 1/3 and it has 0 (C79;
  [4.4.29.29](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_29__spin-check/README.md)). Frame sync at every
  order gives c = 1/2 with nothing added, and the exponential is that frame plus gravity's energy counted twice (C80;
  [4.4.29.30](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md)). What passed is kept:
  the shadow, no echoes, Love number 0 ([4.4.29.26](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_26__the-throat/README.md)).
  Pages that rest on it (4.4.29.23's strong-field part, 4.4.29.26, 4.4.29.28's throat part, C77) stay as kept results
  about the patch.
- Quark colour as a frame's three rulers: SO(3) makes two quarks a neutral pair with fractional charge, never seen;
  colour needs a shared third of a turn on three complex slots (C83;
  [4.4.29.11.1](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_11__quark-colour/4_4_29_11_1__colour-rule-out/README.md)).
- Quark colour from the cell grid: straight strands run cheapest along an axis, where the row has two places, not three;
  the three-fold body diagonal costs over a thousand times its pin (C85;
  [4.4.29.11.2](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_11__quark-colour/4_4_29_11_2__colour-in-3d/README.md)).
- Quark binding from the two-coil crowd: a quark can't be alone and quark with antiquark is held, but three quarks'
  leftover turns add instead of cancelling and there is no string (C92;
  [4.4.29.11.3](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_11__quark-colour/4_4_29_11_3__binding-in-3d/README.md)).
- The empty exponential throat returning a black hole's record: the outflow's entropy only rises, since partners leave
  through the throat; a Page-like fall needs matter stopped at depth (C77; 4.4.29.28).

## 7. Two kinds of force (a way to sort, not a claim)

A working framing (Dec 1, 2026): gravity may be derived, a crowding or network effect of the whole net, so it may
need to be categorized apart from electromagnetism and the nuclear forces rather than unified with them. Sorting forces
this way makes it clear where the work stands; pressure and a rubber band's pull are the everyday examples. This
section sorts forces; it is not an axiom or a core result and proves nothing.

| | exchange forces | crowd forces |
|---|---|---|
| carried by | single threads between knots | the whole net at once |
| examples | electromagnetism, weak, strong | gravity |
| in the work so far | the rope's held turn as charge (4.4.29.15, .19, .22); a ladder of thread lengths setting each force's range was tested (3.3.3): a long thread has only two rungs, and range comes from sync leaking at each hop (Yukawa), not from thread length | frame and clock sync gives Newton's pull, light bending and Mercury (4.4.29.18, .21, .23) |
| everyday picture | a rope pulled between two people | pressure, or a rubber band's pull, which come from many parts at once |
| waves | the force's own carrier (photon, gluon, W and Z) | ripples of the whole net, like sound; they need a sync that rings (4.4.29.23) |

Known precedent: gravity as emergent or entropic, from the thermodynamics of the net or of horizons (Sakharov 1967;
Jacobson 1995; Verlinde 2011); ordinary elastic and pressure forces as crowd effects of many particles. What would
make the split more than a way to sort: a crowd force should have no single carrier tied to one thread, and should
weaken where the net is thin. Neither is tested.
