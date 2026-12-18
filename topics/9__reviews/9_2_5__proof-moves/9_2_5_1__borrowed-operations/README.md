# Borrowed operations: a draft catalogue of proof moves from functional, SQL and shader languages (Dec 10, 2026)

**Tree [9.2.5.1-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · round 1 of [9.2.5](../README.md) · draft catalogue · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

*Dec 10, 2026.* Brennan, on a call: "let's look at ... some of the functional languages and the SQL, and then also
the graphing languages, the shader languages, to ... compile a list of possible operations that might be useful in
proofs." About graphics: "We could at least look to those for inspiration as far as the set of operations that might
be useful." And the reason: "what I'm trying to do is ... use some of the applied mathematics work that's already been
done in the world, come back to pure mathematics and then apply it again."

**Disciplines (Dec 14, 2026).** The names are now checked against mathematics (with Mathlib), computer science
(programming languages, SQL), computer graphics (shaders, WebGL, Three.js), physics and other engineering fields such
as signal processing (Brennan, call: "I just wanted to include computer science"; "I can see physics being a big
one"). The rule is on [9.2.5](../README.md#which-moves-come-in-and-the-veneer-rule).

**The result.** Thirty operations from the three families, checked against the proof moves of
[9.2.5](../README.md). Fourteen are already here, as a move or a library theorem under another name: map is carry, a
join is compose, a shader's affine matrix is the lift. Thirteen are candidates that could shorten proofs. Three were first marked as
bringing no proof gain; Brennan kept them as candidates too (below). The six worth trying first are below the table. Two of them, GROUP BY and the cross product, are now tried
in Lean and work: GROUP BY expands a chain of any length by layers, and the cross product gives a swap across
dials that carries a shift.

**Dec 10: every candidate is built.** Brennan, on a call: "I just wanna keep 'em all because ... as long as it's
reversible, you can see where it comes from, it's the kind of move that can really help". So NULL, lazy streams and
swizzle, first marked "no", are candidates now, and all sixteen candidates are in Lean as moves
([`Lean_9_2_5_1__Candidates.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__Candidates.lean),
core Lean, no `sorry`): fuse, guard, clamp, pin, defer, bracket, halve, decline (NULL), unroll (lazy streams) and
swizzle, with GROUP BY and swap across from the earlier round and map, filter, fold, zip and scan as a thin veneer
over Lean's list functions. Each has a use count and an example in the generated table on [9.2.5](../README.md), and
`try_moves` tries every one. The rule for admitting a move is on 9.2.5.
Under the naming scheme, clamp, pin, bracket and probe are now **yield probabilistic sum stays in unit interval**, **yield wall fixed**, **yield composition monotone in both inputs** and **yield zero product property of chain** (renamed Dec 10, Brennan: "Rename all"; old names kept as aliases, see [9.2.5](../README.md#shortcuts-named-chains-of-moves-draft)).

**Names (Dec 10, evening).** Brennan's naming scheme is on [9.2.5](../README.md#shortcuts-named-chains-of-moves-draft):
`is_` for yes-or-no tests, `yield_` for moves that change no shape and hand back a proved fact, plain verbs for
moves that change the shape. Renames of the moves on this page wait for his yes.

**Dec 10, later: hull, push and bisect are built** (Brennan: "Both", with the showcase's three missing moves first).
See [Built: hull, push and bisect](#built-hull-push-and-bisect-dec-10) below.

![Thirty borrowed operations in three columns, coloured by whether they are already a move or a candidate](figures/borrowed.png)

*Each box is one operation, with the move or step it lines up with underneath. Green: already here. Orange: a
candidate. Grey was "no proof gain expected"; since Dec 10 none are grey. Drawn by [`figures.py`](figures.py); the tables below are the source.*

## The catalogue

"Shorter?" says whether the operation would make a proof shorter here: **have** (the move exists), **yes** (a
candidate that should shorten some proofs), **maybe** (needs something core Lean lacks, or depends on the problem), or
**no** (clearer or faster, not shorter).

### Functional languages

| Operation | What it does | Lines up with | Shorter? |
|---|---|---|---|
| map | apply one function to every item | **carry**: lift every element of a chain | have |
| fold / reduce | combine a list into one value from a start value | a **big composition** ∘ over a list, as Mathlib's `List.prod` is for × | yes: one theorem for n elements, not one per n |
| fold–map fusion | a fold after a map is one fold | carry for a whole list: lift of a big composition is the big product of lifts | yes: inclusion–exclusion for n events in one statement |
| scan | a running fold: every partial result | the running turn in the helix comparison ([2.2.5](../../../2__shapes/2_2_5__shape-dial-survey/README.md), B10) | yes: a certificate for every prefix at once |
| zipWith | combine two lists point by point | the ratio of two helices at each point; the mixed step (`no_twist` then, dropped as a move Dec 14, 2026) | maybe |
| iterate | apply a step n times | **climb**, **flatten** | have |
| fix | a value the step leaves alone | every line on dial k fixes −1/k, the wall (`lawMap_fixes_wall`, page 0.7); not yet named as a move | yes: absorb and solve could cite it instead of computing |
| proof as a value | a proof is data passed to the next function (Curry–Howard) | the certificate row of 9.2.5's SQL reading | have |
| type classes | one definition for every type with the right structure | one proof on a commutative semiring covers every number system ([0.4.4.1](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)) | have |
| lazy streams | infinite lists, computed on demand | infinite chains and limits | first marked no (needs limits); kept as the candidate **unroll**: a chain read item by item, any finite part in core Lean |

### SQL and relational algebra

| Operation | What it does | Lines up with | Shorter? |
|---|---|---|---|
| view | rewrite every row, nothing lost | **lift**, **turn** (dropped Dec 14, 2026: composition itself), **apply** | have |
| join | two rows in, one row out | **compose** | have |
| optimiser rewrites | equal queries: reassociate and reorder joins | **regroup**, **swap**, **collapse**, `constructive_ac` | have |
| recursive query | join a row with itself n times | **climb**, **flatten** | have |
| GROUP BY | split rows into groups by a key, then add up each group | the expansion by layers: a ∘ b ∘ c = a + b + c + k·(ab + bc + ca) + k²·abc, grouped by how many elements each product uses | yes: the open three-way expansion `dial_three` |
| window SUM | a running total in order | same as scan | yes |
| CHECK constraint | a rule every row must keep | a property closed under compose: off the wall (slope ≠ 0), slope > 0, a chance in [0, 1] | yes: one closure theorem in place of a check in each proof |
| interval rows | one row stands for a whole range of values | "for all p" as finitely many rows plus one symbolic step (the hybrid plan from the call) | maybe: needs exact interval arithmetic over fractions |
| UNION / EXCEPT | set union and difference | the cube and inclusion–exclusion ([0.1.2](../../../0__trunk/0_1_2__boolean-lattice/README.md)); dial −1 is the chance of a union | have |
| NULL | "no value" instead of a made-up one | the "no junk values" idea (Dec 9 call): `solve` could return nothing at the wall instead of a junk value | first marked no (clearer, not shorter); kept as the candidate **decline** |

### Shader languages (GLSL, HLSL)

| Operation | What it does | Lines up with | Shorter? |
|---|---|---|---|
| affine matrix | translate and scale as one matrix in homogeneous coordinates | **lift**: y = m·x + b is the 2×2 matrix [[m, b], [0, 1]] (page [0.7](../../../0__trunk/0_7__slope-intercept/README.md)) | have |
| matrix chaining | multiply model, view and projection into one matrix once | carry, then use the one baked line (`normalForm` for chains) | have |
| inverse | the matrix that undoes another | **shrink** | have |
| rotate | turn by an angle | **turn** on the complex dial | have |
| homogeneous coordinates | carry (x, w) and divide by w only at the end | keep a line's slope and intercept undivided; points at the wall become points at infinity instead of a case split | yes: `solve` and `shrink` need slope ≠ 0 today |
| cross product | the signed area of two vectors | swap across dials: the order gap a·b·(k₁ − k₂) (`order_gap_dials`) is the determinant of the rows (m₁ − 1, b₁) and (m₂ − 1, b₂) | yes: the open item on swap across dials |
| clamp / saturate | keep a value in a range | same as CHECK: a chance stays in [0, 1] under dial −1 | yes, with CHECK |
| slerp | interpolate along a rotation, at a constant rate | a fractional climb: slope to the power t along the helix | maybe: needs powers and logs (Mathlib) |
| dFdx / dFdy | derivatives across the screen | dual numbers (dial 0) and the jet solver ([7.2.9](../../../7__pure-math/7_2_9__jet-solver/README.md)) | have |
| swizzle | pick or reorder parts of a vector (v.yx) | read the parts of a multi-part number (quaternions, the four-part join) | first marked no (notation only); kept as the candidate **swizzle**: swap the parts, so (3, 4) becomes (4, 3), the mirror across the line y = x. It is not the conjugate, which gives (3, −4); on a complex number swizzle is i times the conjugate. Merged (Brennan, Dec 12, 2026) into **view as reflected**, the mirror move for any number of parts (`Lean_9_2_5_1__ViewAsMirror.lean`): swizzle is its setting nrm = (1, −1), c = 0 |

## Worth trying first

1. **GROUP BY layers.** Expand a chain on dial k by grouping its products by size: size 1 weighted 1, size 2 weighted
   k, size 3 weighted k². This is the three-way expansion `dial_three` that 9.2.5 left open, and for n elements it is
   the elementary symmetric functions weighted by powers of k.
2. **Big composition with fusion.** One definition of ∘ over a list and one theorem that the lift goes through it.
   Then every "n elements" statement (inclusion–exclusion for n events, n-step chains) is one proof, not one per n.
   This is Brennan's "one proof for the whole range" applied to the number of elements.
3. **Homogeneous coordinates.** Keep slope and intercept as a pair and divide once, at the end. The wall stops being
   a case split and becomes a point at infinity, which is how the picture on 9.2.5 already draws it.
4. **Scan for the comparison.** A running composite (or running turn) with one certificate covering every prefix,
   the check the helix comparison needs.
5. **Cross product for swap across dials.** The order gap is already proved; naming it as a determinant move gives
   proofs that mix dials a way to carry the gap instead of stopping.
6. **CHECK constraints and interval rows.** A closure theorem per property, and finitely many interval rows plus one
   symbolic step for "for all p".

Items 1 and 5 are tried below. The others aren't tried yet, so none of them is called a limit or a success.

## Tried in Lean: GROUP BY and the cross product

Brennan, Dec 10, 2026, on these two: "Try those two in Lean". Both work. The file is
[`Lean_9_2_5_1__GroupByCross.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__GroupByCross.lean),
core Lean, no `sorry`.

**GROUP BY.** `chain k l` is the big composition a₁ ∘ … ∘ aₙ (a fold), `esymm l j` is the sum of the products of
the j-element sub-lists, and `layers k l n` is e₁ + k·e₂ + … + k^(n−1)·eₙ.

- `yield_chain_equal_weighted_sum_of_elementary_symmetric_polynomials`: every chain, of any length, is its layers. One theorem in place of one per length.
- `stretch_chain`: the fusion step. The slope of a chain is the product of its slopes, 1 + k·(chain) = ∏(1 + k·aᵢ).
- `groupBy_three`: the three-way expansion (`dial_three`, page 0.2.2) as the case n = 3.

How it went: the proof goes one element at a time. Adding an element a to the front puts a into every layer, so
the layers of a :: l are a, plus the layers of l, plus k·a times the layers of l. That is exactly a ∘ (chain of l),
so the induction closes (`layers_cons`). The one snag was bookkeeping: a list of length n has no layer n + 1
(`esymm_of_lt`), which lets the count of layers grow by one at each step.

Shorter? For three elements, no: `dial_three` was already one line (`unfold circK; grind`), and `grind` gets
slow past about ten elements (the timing table on 9.2.5). The gain is reach: n elements in one statement, the
form inclusion–exclusion for n events needs.

**Cross product.** `arrow f` sends y = m·x + b to (m − 1, b); `cross` is the 2×2 determinant.

- `order_gap_cross`: for any two lines, the order gap is the cross product of their arrows.
- `arrow_lift`: a line on dial k has arrow a·(k, 1). Every line on one dial points the same way.
- `cross_dials`: across dials k₁ and k₂ the cross product is a·b·(k₁ − k₂), and on one dial it is 0
  (`cross_same_dial`), which is swap.
- `yield_commutator_equal_translation_by_cross_product`: the new move. f after g is g after f, then a shift by their cross product, on any dials.
  `swap_across_dials` is the case of two lifts.
- `comm_iff_cross`: two lines commute exactly when the cross product is 0.
- `comm_iff_same_dial` (over a field): two lines that move 0 commute exactly when they have the same dial,
  (m₁ − 1)/b₁ = (m₂ − 1)/b₂. C06 says this for lifts; this says it for every line, because every line that
  moves 0 lies on some dial (`on_dial`).

Shorter? `order_gap_dials` is the same length either way. The gain is the move: a proof that mixes dials can
now swap and carry the shift, where before it had to stop. The picture is geometric: each dial is a direction
(k, 1) in the plane of arrows, and the order gap is the area between two directions.

## Round 2: LINQ and C# records (survey, Dec 10, 2026)

Brennan, Dec 10, on a call: "let's look at some other things like that from different languages ... especially, like,
stuff that's been borrowed from functional languages and then ported into object-oriented languages. Like C# ...
there's records ... look at LINQ, I think for an for possible function candidates ... Because there's a lotta good
stuff there." LINQ is C#'s query library: functional list operations under SQL-like names. Records are C# data types
compared by value. A few cousins from Java streams, Kotlin and Python's itertools are added where LINQ has no name for
the same idea. Nothing here is built yet: the candidates wait for his pick. Where one duplicates something we have,
it is only noted.

**The picture.** Most of LINQ is already here under other names. What is new comes in three kinds: ways to cut a
chain into pieces and glue it back (SelectMany, Take and Skip, Partition), ways to ask a whole chain a yes-or-no
question by asking its elements (Any), and ways to rearrange or edit a chain without changing its value (OrderBy,
Reverse, a record's `with`).

### Already here

| LINQ or record feature | What it does | Ours |
|---|---|---|
| Select | apply a function to every item | `map` (veneer), and **carry** when the function is a lift |
| Where | keep the items that pass a test | `filter` (veneer); `filter_guard` |
| Aggregate | combine a list from a start value | `fold` (veneer), the same as `chain` |
| GroupBy | group items by a key | **GROUP BY** by layers (`yield_chain_equal_weighted_sum_of_elementary_symmetric_polynomials`) |
| Join | match rows from two lists | **compose** |
| Concat, Append, Prepend | glue lists together | `fold_append`: the chain of a glued list is the two chains composed |
| Zip | pair two lists point by point | `zip` (veneer); `zip_fold'` |
| Union, Intersect, Except | set union, intersection, difference | the cube and inclusion–exclusion ([0.1.2](../../../0__trunk/0_1_2__boolean-lattice/README.md)); dial −1 is the chance of a union |
| All | does every item pass a test | **guard** (`guard_fold`): a test that holds at 0 and survives the operation holds for the chain |
| Repeat, then Aggregate | combine n copies | **climb** |
| Max, MaxBy | the largest item | **yield bound by unimodal maximum** (was yield bound by peak) |
| Sum, Count | add up; count | `fold` on dial 0 (Count is the sum of ones) |
| FirstOrDefault, DefaultIfEmpty, `??` | give a stand-in value when there is none | replaced by **decline**, which returns "no value" instead of a made-up one (the no-junk-values idea) |
| record value equality | two records are equal when every field is | `Aff.ext'`: two lines are equal when slope and intercept are (page 0.7); also **yield_equal_numbers_by_equal_affine_maps** |
| deconstruction, `var (m, b) = f` | take a record apart into its fields | **stretch** and **read** |
| expression trees, deferred execution | a query kept as data and run later | the reflection behind `constructive_ac`; **defer** and **unroll** |
| immutability, init-only | a value never changes after it is made | every Lean value is immutable |

### Candidates, likeliest first

| Order | Feature | Proof use here | Likely gain |
|---|---|---|---|
| 1 | SelectMany (flatMap; Chunk and Java's flatMap are the same): **built as `unnest`** (below) | a chain of chains is one chain: compose each block, then compose the results, equals composing everything at once | yes: block-by-block arguments (inclusion–exclusion by groups of events) in one statement; a short induction on `fold_append` |
| 2 | Any (with the wall): **built as `probe`** (below) | the chain lands on the wall −1/k exactly when some element does, because its slope is the product of the slopes and a product is 0 only when a factor is | yes: one global statement in place of checking each element; needs no zero divisors (whole numbers, fractions) |
| 3 | Take and Skip; TakeWhile and SkipWhile: **built as `cut`** (below) | cut a chain at any point: chain = chain of the first part ∘ chain of the rest; TakeWhile cuts where a test first fails, such as the rising part of a one-peak list | yes: proofs that go "up to the peak, then after" (is unimodal, yield bound by peak) cut the chain once, globally |
| 4 | Partition (Java's partitioningBy, Kotlin's partition; in LINQ a GroupBy on true and false) | on one dial, a chain is the chain of the items that pass composed with the chain of those that fail | yes: separate positive and negative terms, or events and non-events, in one step |
| 5 | OrderBy and Reverse | on one dial, any reordering of a chain gives the same value (`constructive_ac` does this for a fixed number of items; this would do it for n). Across dials order matters, and undoing a chain is the reversed chain of undos (**shrink**) | maybe: needs Lean's list permutations, which core Lean has |
| 6 | a record's `with` expression | change one part of a line and keep the rest: a new intercept is the old line followed by a shift, the same shift **swap across** carries | maybe: names the step that moves a line along without turning it |
| 7 | zipWithNext and windowed (Kotlin) | pair each item with the next: the steps between neighbours, whose signs is unimodal reads | maybe: tidies the one-peak test |
| 8 | Distinct | drop repeats. The only values with a ∘ a = a are 0 and the wall, so repeats change a chain except at those two; on dial −1, events of chance 0 or 1 | maybe: small, mostly for the cube |
| 9 | Average | the mean of a list | maybe: needs division (fractions); ties to the hope that we see averages ("the aggregates") |
| 10 | null-conditional `?.` | pass "no value" along a chain of steps | small: one theorem saying **decline** carries through **apply**; a near-duplicate of decline |
| 11 | `let` in query syntax | name an intermediate result | notation only: Lean's `let` and `have` already do it |
| 12 | Cast, OfType | move a list to another number system | covered: `map_fold` with the cast as the map |

**Built: unnest (SelectMany).** Brennan, Dec 10, on a call, picking from this list: "I think select mini is good"
(SelectMany). It is the move **unnest**, named for SQL's `UNNEST`, which opens a nested column into rows: `unnest f l`
is `List.flatMap f l`, a thin veneer like map and fold. What makes it a move is `unnest_fold`: folding the unnested
list is folding each item's block and then folding the results, so a chain of chains is one chain, for any number of
blocks of any size (`unnest_blocks` is the same for a list of lists). It is a camera move: the value is kept, only the
grouping into blocks changes. Proved in core Lean from `fold_append` by one induction, in
[`Lean_9_2_5_1__Candidates.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__Candidates.lean)
(`Moves.Veneer`), with an example in the register, a use count and a place on `try_moves`' list, which closes an
unnest goal with it. 

**Built: probe (Any) and cut (Take, Skip, TakeWhile, SkipWhile).** Brennan, Dec 10, on the top three: "Yes. I'd like
to do all of those." **probe** asks a whole chain a yes-or-no question by asking its pieces: any test that a
composition passes exactly when one of its two pieces does, and that 0 fails, holds for a chain exactly when it holds
for some piece (`probe`, a query move). Being on the wall −1/k is such a test, since the slope of a chain is the
product of the slopes, so a chain lands on the wall exactly when some piece does (`probe_wall`; it needs values where a
product is 0 only when a factor is, such as whole numbers and fractions). **cut** splits a chain at any point and glues
it back: the chain is the chain of the first n pieces composed with the chain of the rest (`cut`), or cut where a test
first fails (`cut_while`), such as the rising side of a one-peak list (a camera move: the value is kept). Both are in
the same file, registered with examples and use counts, and `try_moves` closes cut goals with `cut`. Partition,
OrderBy and the rest wait for his pick.

Left out on purpose: SelectMany is monadic bind for lists, but here it is only "flatten after map", with no monad in
sight, as page 9.2.5 asks. Pattern matching (switch expressions) is the case split Brennan avoids; the one place it
belongs, picking the number system from the dial's sign, is already page
[0.4.4.1](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md).

## Round 3: the wider graphics toolbox, animation included (survey, Dec 10, 2026)

Brennan, Dec 10, on a call: "what's a useful operation that engineers have decided ... gets into a language"; "I do
like the camera stuff ... maybe there's some more in that arena". He first set animation aside ("all the animation
stuff, I don't feel like does"), then put it back: "I'm actually thinking animation absolutely belongs now", because
"a lotta times we were trying to prove things about flows". So animation is read here as proof moves: a tween is a
deformation over time, an easing curve is a change of the clock, a blend is a weighted average. Round 1 covered the
shader built-ins (GLSL, HLSL); this round is cameras, projections, geometry and animation, as engines and libraries
such as Three.js offer them. His pick (Dec 10, 18:10, "let's build all 4"): slide, zoom, morph and unwrap are built
(below); the rest wait.

**The picture.** A camera mostly does things we already have: moving, scaling and turning are lifts, the perspective
divide is setting the stretch aside, and a scene graph is a fold down a path. What is new is a handful of ways to see
a composition: as a slide toward the wall (lerp), as a change of zoom that swaps one dial for another, and, from
animation, as a deformation over time that never lets a zero cross the path, which is the step the helix comparisons
keep needing.

### Already here

| Graphics feature | What it does | Ours |
|---|---|---|
| perspective divide | divide by depth, so far things look smaller | **view as directions by removing positive scale factors** (perspective to orthographic) and **defer** (divide once, at the end) |
| normalize | scale a vector to length 1 | **view as directions by removing positive scale factors** |
| dot product | how far two vectors point the same way | the real part of z times the conjugate of w (**split** and the conjugate, not **swizzle**) |
| quaternions | turns in 3-D | the number systems and the four-part join ([0.4.4.1](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)) |
| scene graph (Three.js parent and child objects) | an object's place is its parent's place, then its own move | a **fold** of lifts down the path from the root |
| translate, rotate, scale (TRS) | take a transform apart into simple pieces | **read** (the shift) and **stretch** (the scale) |
| viewport transform | map the picture onto the screen | a **lift** |
| unproject, picking | undo the camera to find what was clicked | **shrink** |
| ray meets plane | where a line reaches a value | **solve** |
| slerp | turn at a steady rate | already a "maybe" in round 1: a fractional climb on the helix |

### Candidates, likeliest first

Brennan, Dec 10, on the call: "I definitely wanna look at Three.js as a very fertile ground for us to look find
ideas." So the list walks the Three.js documentation by section (Geometries, Cameras, Math, Curves, Animation, the
Object3D scene graph) and gives each candidate its Three.js name beside our proposed verb. The verbs are proposals,
to be settled when one is built: slide, mirror and wind are already Lean names on other pages (0.3.3, 4.1.5, 2.1.1),
so those three would need another verb or a namespace, checked against docs/NAMING-COLLISIONS.md.

| Order | Our verb (proposed) | Three.js name | Proof use here | Likely gain |
|---|---|---|---|---|
| 1 | **slide** (built) | `MathUtils.lerp`, `Vector3.lerp` | every composition is a slide toward the wall: a ∘ b = mix(b, −1/k, −k·a), b moved the fraction −k·a of the way to −1/k (k ≠ 0, over the fractions) | yes: names the picture behind **pin** (each line scales about the wall); an exact one-line fact |
| 2 | **zoom** (built) | `PerspectiveCamera.zoom`, `Object3D.scale` | scaling everything by s turns dial k into dial k/s: s·(a ∘ₖ b) = (s·a) ∘ₖ/ₛ (s·b). Already a library theorem, `dial_rescale` (pages 5.5.2 and 5.2.4), not yet a move | yes: a proof on dial 1 covers every nonzero dial, one proof for the whole range of dials |
| 3 | **morph** (built, finite form) | `KeyframeTrack` with an `Interpolant`; `AnimationAction.crossFadeTo` | move one path into another over time, checking that no zero ever crosses the path; then both turn the same number of times (the homotopy step of the argument principle, here in steps) | yes, the biggest prize: it is the step the Lee–Yang race and the helix comparison keep reaching for. Needs a step-by-step turn count in core Lean; the smooth form needs Mathlib |
| 4 | **unwrap** (built) | `MathUtils.euclideanModulo` (wraps), `Cylindrical` | the angle wrapped onto the circle versus unwrapped along the helix: counting turns is reading the unwrapped angle, which is the helix lift | yes: names the picture of Brennan's default proof model (track the turning along the helix) as one move |
| 5 | retime | `Curve.getUtoTmapping`, `AnimationAction.timeScale`, `MathUtils.smoothstep` | a change of clock: running the same path at another speed keeps where it starts, where it ends and how often it turns | maybe-yes: lets a proof pick the clock that suits it, such as time read along the helix |
| 6 | mirror | `Vector3.reflect` | the element −2/k is the mirror at the wall: (−2/k) ∘ x = −2/k − x, and doing it twice gives 0 | maybe: names the flip that sign arguments use |
| 7 | blend | `AnimationMixer` weights, `Mesh.morphTargetInfluences` | a weighted average of lines on one dial, with weights adding to 1, is the line of the weighted average | maybe: averages of moves, which ties to the hope that we see averages ("the aggregates") |
| 8 | wind | `TorusKnotGeometry(p, q)` | a path that winds p times one way and q times the other: two turn counts at once | maybe: a lead for counting windings on a torus or in two variables |
| 9 | sweep | `TubeGeometry` along a `Curve` | draw a tube along a path with its turning frame: the helix lift drawn as a solid | maybe: a picture and a way to draw proofs more than a step |
| 10 | recentre | `Object3D.lookAt`, `Object3D.worldToLocal` | shift so the wall sits at 0; every lift on the dial becomes a plain scale by its slope | maybe: overlaps **pin** and setting the stretch aside |
| 11 | spin | `LatheGeometry` | turn a profile about an axis: a fact about the profile holds all the way round, since turning keeps sizes | maybe |
| 12 | flow | `AnimationAction` run continuously; the climb at a fractional step | the climb run for a fraction of a step: the slope raised to a power t | maybe: needs powers and logs (Mathlib), beside slerp |
| 13 | project | `PerspectiveCamera.projectionMatrix`, `Frustum` | the maps x ↦ (a·x + b)/(c·x + d), of which our lines are the case c = 0; the wall goes to infinity | maybe: a bigger family than the operation, so a borrowed tool, not a move of ours |
| 14 | weigh | `Triangle.getBarycoord` | a point as weights that add to 1 | maybe: the same averages as blending |
| 15 | curve | `CubicBezierCurve`, `QuadraticBezierCurve` (de Casteljau) | a curve built from repeated lerps; its weights (Bernstein) sit beside the layers of GROUP BY | maybe: a lead to look at, not a known gain |

Also already here, from the Three.js sections: `OrthographicCamera` is setting the stretch aside (perspective to
orthographic); `Matrix4.multiply` is compose and `Matrix4.invert` is **shrink**; `Spherical` is the polar form;
`MathUtils.clamp` is **clamp**; `MathUtils.mapLinear` is a lift through two points and `MathUtils.inverseLerp` is
**solve**; `Ray.intersectPlane` is **solve**; `Object3D.matrixWorld` is a **fold** down the scene graph; and the
containment tests of `Box3`, `Sphere` and `Frustum` (ruling a region out with a simple shape) are what **bracket**
does on an interval.

Left out: most of the geometries (`BoxGeometry`, `CapsuleGeometry`, `CircleGeometry`, `ConeGeometry`,
`CylinderGeometry`, the polyhedra, `PlaneGeometry`, `ExtrudeGeometry`, `EdgesGeometry`, `WireframeGeometry`), which are
shapes to draw with no proof step found yet; splines (`CatmullRomCurve3`, `SplineCurve`), `DiscreteInterpolant` and
clipping, which work piece by piece by design and so go against the rule of one global proof; `Euler` angles, whose
gimbal lock is why turns go through quaternions; `Color`, the cube, array and stereo cameras, and inverse kinematics
(**solve** run many times). `SphericalHarmonics3` (an expansion in harmonics) may be worth a look later.

### Built: slide, zoom, unwrap and morph (Dec 10)

Brennan, Dec 10, 18:10: "Yeah, let's build all 4", and on Morph: "I wanna build Morph, but I also wanna know what it
is exactly"; then "I can see it being useful to have versions of Morph that are more continuous, and a version of
Morph that's more finite." All four are in `Lean_9_2_5_1__Animate.lean`, registered on page 9.2.5 with an example
each, and on the try list (try_moves closes a slide goal and an unwrap goal by the new moves).

- **slide** (`slide_by_stretch`, any commutative semiring): a ∘ b = b + a·(1 + k·b), b moved by a and scaled by b's
  stretch. Its lerp form (`slide_to_wall`, any field, k ≠ 0): a ∘ b = b + (−k·a)·(−1/k − b), b slid toward the wall
  −1/k, the fraction −k·a of the way.
- **zoom**, now **view as scaled** (`view_as_scaled`; renamed on Brennan's review, Dec 12, 2026): if k′·s = k, then s·(a ∘ₖ b) = (s·a) ∘ₖ′ (s·b). The same fact as `dial_rescale` (5.5.2) and
  `zoom_num` (2.2.8), restated as a move so the proof language can reach it.
- **unwrap** (`unwrap`, `unwrap_walk`, whole numbers): read a climb only on a circle of p steps (a mod p) and take the
  short way round (`shortStep`); if the true step is short (less than half a turn), that gives back the true step.
  Along a walk of short steps, the wrapped readings give back exactly how far it climbed. This is the helix lift in
  steps: the circle is what you see, the helix is what you count.
- **morph** (`morph`, `equal_winding_numbers_across_frames`, built on unwrap): the finite form, below.

![morph: a loop blended into another, never crossing zero, keeps its turn count](figures/morph.png)

*Top: the continuous form, the blend at t = 0, 1/3, 2/3, 1; zero (red cross) is never crossed and the loop goes
round once at every t. Bottom: the finite form, the same blend as 4 keyframes of 24 points with the leashes drawn;
`morph_figure.py` checks the quarter-turn conditions for these points on a circle of 64 steps
(`morph_figure_output.txt`: they hold, and every frame turns once).*

**What morph is, exactly.** It returns one fact: the shape turns round zero the same number of times at the end as
at the start. It is not slices or samples at chosen times, and there is no period to pick.

| | finite form (built, Lean) | continuous form (on this page, not in Lean) |
|---|---|---|
| inputs | two closed shapes P and Q, each n points, each point read as its angle on a circle of p steps (or a chain of keyframes F 0, …, F N) | a blend H(t, s) of closed curves, t (the blend) and s (along the curve) running over [0, 1] |
| hypothesis | every step from a point to the next, in P and in Q, and every leash from P i to Q i, is less than a quarter turn | H(t, s) ≠ 0 for every t and s: the blend never touches zero |
| conclusion | `turnSum p n Q = turnSum p n P`, and the turn sum is p times a whole number (`turnSum_whole`) | the turn count at t = 0 equals the turn count at t = 1 |
| numbers | whole numbers (fractions after scaling) | real numbers |

The quarter-turn leash is the finite way of saying "stays off zero": a straight blend between two points less than a
quarter turn apart, seen from zero, never passes through zero. The proof is one line of bookkeeping per point: Q's
step equals P's step plus the change in the leash (`leash_step`, because four short steps add up to less than a full
turn), and the changes in the leash cancel round a closed shape. So it is one global argument, not a case split.

The continuous form is the finite form plus fine sampling: a blend that stays off zero stays at least some distance
m from it, and a continuous blend on the square can be sampled finely enough that every step and every leash turns
less than a quarter turn; the finite form then applies. That sampling step needs real numbers and compactness (core
Lean has neither), so the continuous form is stated here, not proved; it is the known homotopy invariance of the
winding number. What is not built in core Lean: reading a point of the plane as its angle on the p-step circle; the
theorem takes the readings as given.

**Which one the Lee–Yang corner work would use.** Inside one value of p, counting how often the bent path turns is
the finite form's job: sample the path at fraction points, check each step is short, and add the short steps
(unwrap), all in exact arithmetic. Covering the whole range of p as one argument is the continuous form's job: a
blend in p that never touches zero. Doing it with the finite form across many sampled values of p would be the
piece-by-piece kind of proof Brennan has ruled out, so for the range the corner work needs the continuous form, and
the finite form is the check at each fraction.

**Levels, the Three.js way.** Three.js is a simpler layer over WebGL: a `Mesh` or a `PerspectiveCamera` is built from
WebGL's buffers and matrices. Page 9.2.5 now gives every move a level read off what it is built on, level 0 being the
moves built on the operation alone; that is the same layering, with our level-0 moves in WebGL's place.

### Built: hull, push and bisect (Dec 10)

Hull is now **yield bound by hull** and bisect **yield crossing** (renamed Dec 10, Brennan: "Rename all"; old names kept as aliases, see [9.2.5](../README.md#shortcuts-named-chains-of-moves-draft)); push keeps its verb, since it changes a shape. In the review of Dec 13, 2026, hull became a named setting of **yield weighted average on same side of line** ("Merge them"), and yield crossing became **yield zero crossing witness**, rebuilt on yield minimum witness ("Keep it, renamed").

Brennan, Dec 10, on the next moves: "Both" (the showcase's three missing moves first, then these three). All three
are in [`Lean_9_2_5_1__Curves.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__Curves.lean)
(core Lean, no `sorry`), registered with a use count, a level and a checked example on [9.2.5](../README.md), and on
`try_moves`.

![Left: a Bézier curve inside its control points' band, above a floor. Middle: the turns of a 12-point loop and of
the same loop pushed through z², one turn and two. Right: x³ − 2 sampled at eighths, with the interval after each
halving shrinking onto the crossing](figures/curves.png)

*Left, **hull**: the three control points sit above the floor M = 1, so the whole curve does (lowest point 1.71).
Middle, **push**: the loop's unwrapped angle climbs one turn; pushed through z ↦ z² it climbs two. Right,
**bisect**: four halvings of [0, 2] land on 1.25 < ∛2 < 1.375. Drawn by [`curves_figure.py`](curves_figure.py)
([output](curves_figure_output.txt)); each panel's numbers are also an example Lean checks.*

| Move | Kind | What it says | Lean | Level |
|---|---|---|---|---|
| **yield bound by hull** (was hull; since Dec 13 a setting of yield weighted average on same side of line) | query | weights at least zero and values in a band give a weighted average in the band; a quadratic Bézier curve on 0 ≤ t ≤ 1 stays between its control values' floor and ceiling | `yield_bound_by_hull`, `yield_bound_by_hull_below`, `yield_bound_by_hull_bezier_below`, `yield_bound_by_hull_bezier`; `bez2_lerp` (de Casteljau: the curve is a lerp of two lerps, each lerp y = mx + b in its start point with slope 1 − t) | 0 |
| **push** | camera | multiplying every angle of a loop by m multiplies its turn count by m, as long as each pushed step stays under a quarter turn: the loop pushed through z ↦ zᵐ | `push`, `push_step` | 2 (built on unwrap and morph's turn sum) |
| **yield zero crossing witness** (was yield crossing, was bisect) | query | a sampled curve at or below zero at one end and above at the other changes sign between two neighbours, found as the first sample above zero (yield minimum witness); halving finds one too | `yield_zero_crossing_witness`, `yield_zero_crossing_witness_by_halving`, `crossAt`, `crossAt_spec` | 1 (built on yield minimum witness) |

Push is already used once: in the showcase's fundamental theorem of algebra, the hypothesis "the huge circle's image
turns n times" becomes "the huge circle's image is a short leash from the circle pushed through zⁿ", and push and
morph give the count (`fta_huge`, page [9.2.5.2](../9_2_5_2__showcase/README.md)). That is the picture's real claim
(the top term wins), stated as a leash.

Hull's link to the operation is through slope-intercept form only: de Casteljau's step is the affine map
y = (1 − t)·x + t·b. Push's link is the climb: climbing m times raises the stretch to the m-th power, which multiplies
its angle by m. Bisect is a borrowed step with no special link; it is here because Lee–Yang and the winding proofs
need to locate a crossing once morph has said one exists.

## Round 4: splines, the Three.js curves (survey, Dec 10, 2026)

Brennan, Dec 10, 18:11: "Let's look at Spline now." Round 3 left splines out because the usual ones are built
piece by piece. Read again for proof moves, the Bézier family has one property that is the opposite of piecewise:
**a Bézier curve never leaves the hull of its control points** (its weights, the Bernstein polynomials, are never
negative and add to 1). So checking a handful of control points bounds the whole curve at once. That is the picture
he described on the call: "there are these 2 lines and if the intersection ... is lower than a certain place then
you're good." A quadratic Bézier's control polygon is exactly two lines meeting at the middle control point; the curve
stays inside that triangle, so if both ends and the meeting point are above a level, the whole curve is.

The list walks Three.js's `Curve` family (`Curve`, `CurvePath`, `LineCurve`, `QuadraticBezierCurve(3)`,
`CubicBezierCurve(3)`, `SplineCurve`, `CatmullRomCurve3`, `EllipseCurve`, `ArcCurve`, and the `Interpolations`
helpers). Nothing is built: the candidates wait for his pick.

| Order | Our verb (proposed) | Three.js name | Proof use here | Likely gain |
|---|---|---|---|---|
| 1 | hull (built) | the Bézier curves' control points (`QuadraticBezierCurve`, `CubicBezierCurve`); OpenSCAD's `hull()` | a curve written with control points stays in their hull: to show it never dips below a line, check the control points only. For a polynomial on an interval, all Bernstein coefficients positive proves it positive on the whole interval | yes, a strong one: one finite check gives a bound for the whole range, a global proof; the bound move his "two lines" picture asks for |
| 2 | elevate | degree elevation (not a Three.js call; the textbook companion of the Bézier curves) | write the same curve with one more control point; the hull shrinks toward the curve | yes, paired with hull: a bound that fails at first can be sharpened without cutting the range |
| 3 | steer | `Curve.getTangent` (for a Bézier, the hodograph) | a Bézier curve's slope is the Bézier curve of the differences of its control points, so all differences positive proves the curve only rises (no turning back) | yes: one-peak and no-twist arguments from a finite check |
| 4 | trace | `Interpolations.QuadraticBezier`, `CubicBezier` (de Casteljau) | a point of the curve is lerps of lerps of the control points: repeated **slide** | maybe-yes: makes curves a level above slide; the bridge from the operation to the curve moves |
| 5 | subdivide | de Casteljau's split (behind `Curve.getPoints`) | a Bézier curve at any t is two Bézier curves glued; **cut** for curves | maybe: refining a hull bound by cutting is piece by piece, which the global rule warns against; keep it as a last resort, after elevate |
| 6 | glue | `CurvePath` (curves end to end) | turn counts and climbs add across glued pieces, as `unwrap_walk` already shows for steps | maybe: mostly already here (stepSum telescoping); naming it helps read long paths |
| 7 | weight | rational Bézier and NURBS (the `NURBSCurve` example add-on) | weights on the control points: a Bézier curve in homogeneous coordinates, divided once at the end, which is **defer**; draws circles exactly | maybe: ties curves to defer and to project |

Already here: `LineCurve` is a lift (a lerp, now **slide**); `EllipseCurve` and `ArcCurve` are the polar form and the
helix reading; `Curve.getUtoTmapping` and `getLength` are round 3's **retime**.

Left out: `SplineCurve` and `CatmullRomCurve3`. They pass through their points by gluing local cubic pieces, and they
overshoot, so they have no hull property: every proof about them goes piece by piece.

**Could hull serve the Lee–Yang dot tests?** Possibly, with a condition. Hull bounds a quantity that is a polynomial
(or is bounded by one) in the variable that runs along the range. Along one bent path at a fixed p, if the tested
quantity can be written that way in the path's variable, positive control points would prove the test for the whole
path at once. In p itself the Lee–Yang quantities have p as an exponent, so they are not polynomials in p and hull
does not apply directly. This is a lead to test, not a finding.

## Round 5: alternatives to Three.js (survey, Dec 10, 2026)

Brennan, Dec 10, 18:11: "I kinda wanna look at the alternatives of Three.js to see if there's anything out there that
might also be useful." Read: Manim (math animation), D3 (scales, interpolators, map projections), GeoGebra and Desmos
(constructions, sliders), Blender (modifiers, shape keys, geometry nodes), Godot and Unity (tweens, curves, angle
helpers), OpenSCAD (constructive solid geometry), and Babylon.js and PlayCanvas. Only operations new to this page are
listed, likeliest first. Push and bisect (1 and 2) and hull are built (next section); the rest are not.

| Order | Our verb (proposed) | Source name | Proof use here | Likely gain |
|---|---|---|---|---|
| 1 | push (built) | Manim `ApplyComplexFunction` | send a whole loop through a map and count how often the image turns round zero: that counts the zeros inside the loop (the argument principle) | yes: the step the winding proof of the fundamental theorem of algebra needs, beside morph |
| 2 | bisect (built) | D3 `bisector`; the intermediate value theorem | a value below zero at one end and above at the other has a crossing between; in whole steps, some neighbouring pair changes sign | yes: morph keeps a count, bisect finds the crossing; one global existence step |
| 3 | hull | OpenSCAD `hull()` | the same as round 4's hull | (round 4, 1) |
| 4 | pad | OpenSCAD `offset(r)` | grow a shape by r: if every point stays at least r from zero, any change shorter than r is safe. The distance form of morph's leash (Rouché's \|Q − P\| < \|P\|) | maybe-yes: a second way to state morph's hypothesis, by size instead of by angle |
| 5 | minkowski | OpenSCAD `minkowski()` | add two shapes point by point: **bracket** in two dimensions (ranges of complex values compose to ranges) | maybe: bounds in the plane, where bracket only does intervals |
| 6 | pingpong | Godot and Unity `pingpong`, Blender's ping-pong | fold a climb back and forth into a range: repeated **mirror** | maybe |
| 7 | stereographic | D3 `geoStereographic` | flatten the sphere onto the plane through one point: the wall goes to infinity | maybe: a lead toward the number systems' levels and project |
| 8 | follow | Manim `ValueTracker` and updaters; GeoGebra sliders | a family of shapes driven by one parameter; facts proved for the parameter carry to every shape | maybe: how a proof over a range of p would read |

Already here, under other names: Godot's `lerp_angle`, Babylon's `Scalar.DeltaAngle` and Unity's `Mathf.DeltaAngle`
are **unwrap**'s short way round (`shortStep`); Manim's `Transform` and `Homotopy` are **morph**; D3's
`interpolateNumber` is **slide** and `scaleLinear` a **lift**; `scaleLog` is the helix reading; Blender's shape keys
are round 3's **blend**, its modifier stack a **fold**, Accumulate Field a **scan**, the Array modifier a **climb**;
Blender's Twist deform, Screw modifier and OpenSCAD's `linear_extrude(twist = …)` are the helix itself (turning that
grows with height); `rotate_extrude` is **spin**; tweens and rate functions are **retime**; GeoGebra's dilate from a
point is **zoom** about the wall, and its reflect is **mirror**; Locus is **sweep**.

Left out: the boolean operations of solid geometry (union, intersection, difference: set operations with no proof
step found yet); D3's contours (marching squares) and Blender's subdivision surfaces, which work cell by cell by design;
Babylon.js and PlayCanvas, whose curve and camera tools match Three.js's.

## Round 6: slicing and gluing, the sheaf pattern (Dec 16, 2026)

Brennan, on a call (relayed from his main chat): "decompose into higher dimensions into lower dimensions into simpler
ways of displaying things"; a 3D shape as 2D slices, 4D as a grid of slices; and in polar terms, fixing the radius
gives a circle and fixing the angle gives a ray. Then "put it back together": "slice it apart make some
transformation and then put it all back together". He liked building it on the sheaf pattern ("I like it"; "it'll be
more accessible to everyone"; "I'm not trying to like come up with something that no one's ever thought of before").
This is a standard idea, credited below, not a new one.

**The pattern.** Cover the space with pieces, restrict a function to each piece, act on each piece, and glue the
pieces back where their overlaps agree. The slicing kind is a parameter: slicing is *fixing the value of a function*
(the key), so the radius key gives circles, the direction key gives rays, and a pair of keys gives a grid. Lean:
[`Lean_9_2_5_1__LevelSets.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__LevelSets.lean),
core Lean 4, standard axioms only.

| Name | Kind | What it does, in plain words |
|---|---|---|
| `Piece` (fields `patch`, `localSection`) | field | One piece: where it lives (a yes-or-no test per point) and what it says there. |
| cover by level sets | candidate (query) | Given a key and a list of values, one patch per value: the points where the key takes that value. |
| restrict to cover | candidate (camera) | Cuts a function into one piece per patch. |
| is agreeing on overlaps | candidate (query) | Tests, on a list of points, that any two pieces give the same value wherever both apply. |
| glue pieces | candidate (camera) | Puts pieces back into one function: at each point, the first piece whose patch holds it. Proof: `yield_glued_restriction_equal_original` (cut then glue gives back the original on every covered point). |
| yield glued pieces agree with every piece | candidate (query) | If the pieces agree on overlaps, the glued function matches each piece on its patch. |
| yield chain of whole equal chain of level set chains | candidate (query) | The big composition of a list on dial k equals the composition of each slice's composition, for distinct levels that cover the keys. |

**What was already there.** Fubini for areas (`yield equal iterated areas by swapping order`), splitting an area at a
point, GROUP BY by layer (section above), and list flattening (`unnest`, dropped Dec 12 as a copy of
`List.flatMap`). Not there: slicing by fixing a function's value, and gluing.

**Answers to the questions asked.**

- *Is the middle step a new move?* No. Acting on each piece is Lean's `List.map` over the pieces (or the act
  inside each local section); map was dropped as a copy on Dec 12, so it stays a plain Lean function.
- *Is the whole chain a shortcut?* Not yet. It is split-apply-combine (Wickham 2011), map-reduce, SQL's
  `GROUP BY` with an aggregate; it becomes a shortcut once a real proof uses the chain.
- *One slice alone* is `List.filter`, SQL's `WHERE`: no new move.
- *The grid display* of a 4D shape is a cover by a pair of keys; drawing it is a picture, not a proof step, so no
  move (Tufte's small multiples).
- *Polar* works: the key x² + y² gives the circles and the direction key gives the rays (examples in the Lean file
  on a 5 × 5 grid of whole-number points: circle counts 1, 4, 4, 4, 8, 4; the ray through (1, 1) holds (1, 1) and
  (2, 2)).
- *Fourier analysis* also decomposes and resynthesises, but into a sum of parts, not a partition of the space; its
  signal-processing cousin overlap-add is closer to gluing. Not built here.

**Standard names.** Level set, fiber, preimage (mathematics); foliation and cross-section (geometry);
`WHERE`, `GROUP BY`, `UNION` (SQL); split-apply-combine and map-reduce (computing); small multiples (graphics);
restriction, gluing, sheaf (Leray 1946, Cartan, Grothendieck); Cavalieri's principle and Fubini's theorem for
totals by slices; conjugation (cut, act, put back) for the act-in-the-middle shape.

## Assumptions

- Most of this is a catalogue, not a result: every "yes" is a judgement about which proofs would get shorter,
  to be tested by writing them. GROUP BY and the cross product are proved in Lean (section above);
  `comm_iff_same_dial` and `on_dial` need a field, the rest work on any commutative semiring or ring.
- The links to existing moves and theorems are to Lean names on page 9.2.5 and page 0.7, which are proved.
- The expansion formula in item 1 is checked for three elements in Lean (`dial_three`); the n-element form follows
  from 1 + k·(a ∘ b ∘ …) = (1 + k·a)(1 + k·b)… and is now in Lean (`yield_chain_equal_weighted_sum_of_elementary_symmetric_polynomials`).
- Round 2 (LINQ, records) is a survey: the gains are judgements; SelectMany (`unnest`), Any (`probe`) and Take, Skip and TakeWhile (`cut`) are built and proved over any commutative semiring, `probe_wall` with no zero divisors and 1 ≠ 0. Items 2, 4 and 5 hold on one dial over values with no zero divisors (2) or commuting values (4, 5); across dials order matters.
- Round 3 (graphics beyond the shaders, animation included) is a survey; slide, zoom, unwrap and morph are built (slide over any commutative semiring and, in lerp form, any field with k ≠ 0; zoom over any commutative semiring with k′·s = k; unwrap and morph over the whole numbers, with morph's hypotheses the quarter-turn conditions and the points given as readings on a p-step circle, not as points of the plane). Morph's continuous form is stated, not proved: it needs real numbers and the sampling step. The morph picture is checked numerically for its own points only. The Three.js names are from its documented API as known, not re-read line by line for this page. The identities in items 1, 2, 6 and 7 are one-line algebra over the fractions with k ≠ 0 (item 2 is proved, `dial_rescale`); item 3's turn count is the argument principle, known, and in core Lean it would be a discrete version.
- Rounds 4 and 5 (splines; alternatives to Three.js) are surveys, and the gains are judgements, except hull, push and bisect, which are built: hull over the fractions (any weights at least zero; the Bézier form for the quadratic curve only), push over the whole numbers with angles read on a p-step circle and the quarter-turn condition on every pushed step as a hypothesis, bisect for samples at whole-number steps (the continuous intermediate value theorem is not proved; it needs real numbers). Degree elevation is a standard Bézier fact, not proved here. The names are from the libraries' documented APIs as known, not re-read line by line.
- Round 6 (the sheaf pattern): the covers are finite lists of patches given as yes-or-no tests, not open sets of a
  topology; gluing takes the first piece that holds a point, so it is well defined without assuming agreement, and
  agreement is a hypothesis only of `yield_glued_pieces_agree_with_every_piece`. The totals fact needs the levels
  distinct and covering every key; it uses classical logic (`Classical.choice`) through list lemmas.
- The three families were read from what they are known for (standard library functions, SQL clauses, shader
  built-ins); no one language's documentation was quoted.

## Known vs new

- **Known.** Every operation here is standard in its field: map, fold, fusion and scan in functional programming
  (Bird and Meertens' calculus of lists); views, joins, aggregates and the optimiser's rewrite rules in relational
  algebra (Codd 1970); homogeneous coordinates, matrix chaining and slerp in computer graphics. The expansion by
  layers is the elementary symmetric functions. That 1-D affine maps are 2×2 matrices is textbook.
- **Known (round 2).** LINQ's standard query operators (Meijer, Beckman and Bierman 2006; .NET 3.5, 2007) and C#'s records (C# 9, 2020) are the functional list operations and value types under C# names. The facts behind the candidates are standard: a fold over a flattened list is the fold of folds; a product is zero only when a factor is (an integral domain); a commutative fold ignores order and splits over any partition; the idempotents of a ∘ a = a are 0 and −1/k.
- **Known (round 3).** Lerp, look-at, perspective projection, scene graphs, easing and blending are standard graphics (any textbook, and libraries such as Three.js). Homotopy invariance of the winding number and its reparametrization invariance are standard complex analysis. Reading a ∘ b as a lerp toward the wall is the affine map written about its fixed point, which is known; naming it as a move is ours. The finite morph is the discrete dog-on-a-leash lemma (Poincaré–Bohl, a case of Rouché's theorem), the step behind certified winding-number computations; unwrapping a phase from readings with short steps is standard (phase unwrapping, numpy's `unwrap`).
- **Known (rounds 4 and 5).** The convex hull property, degree elevation, the hodograph and de Casteljau's algorithm are standard (Farin, Curves and Surfaces for CAGD); positivity by Bernstein coefficients is a known certificate in verified computation. The argument principle, the intermediate value theorem, Rouché's theorem, Minkowski sums and stereographic projection are textbook. That a quadratic Bézier's control polygon is "two lines" bounding the curve is known; Brennan's call picture is that fact.
- **Known (built from rounds 4 and 5).** Hull is the convex hull property of Bernstein weights; push is the winding number of zᵐ∘γ being m times that of γ, in a discrete form; bisect is the discrete intermediate value theorem and binary search. Proving them in core Lean and naming them as moves is ours.
- **Known (round 6).** Restriction and gluing are the sheaf axioms (Leray 1946; Cartan; Grothendieck), on finite
  covers here; level sets and fibers are textbook; totals by slices are Cavalieri's principle and Fubini's theorem,
  and in finite form Mathlib's `Finset.sum_fiberwise`. Split-apply-combine is Wickham (2011). Stating the totals fact
  for the big composition on any dial k (sums at k = 0, products after the lift) is a reframing.
- **Reframing.** Lining each of them up with a move of the operation, and asking which would shorten proofs here.
- **Tried in Lean, also known.** ∏(1 + k·aᵢ) = Σ kʲ·eⱼ is the generating function of the elementary symmetric
  functions. That the commutator of two maps y = m·x + b is a shift by (m₁ − 1)·b₂ − (m₂ − 1)·b₁, and that two
  such maps commute exactly when they share a fixed point, is standard for the affine group of the line.
- **New.** Nothing in the mathematics. Naming them as proof moves (GROUP BY by layer, swap across with a shift)
  is our framing.
