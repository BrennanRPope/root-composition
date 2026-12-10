# Borrowed operations: a draft catalogue of proof moves from functional, SQL and shader languages (Dec 10, 2026)

**Tree [9.2.5.1-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · round 1 of [9.2.5](../README.md) · draft catalogue · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

*Dec 10, 2026.* Brennan, on a call: "let's look at ... some of the functional languages and the SQL, and then also
the graphing languages, the shader languages, to ... compile a list of possible operations that might be useful in
proofs." About graphics: "We could at least look to those for inspiration as far as the set of operations that might
be useful." And the reason: "what I'm trying to do is ... use some of the applied mathematics work that's already been
done in the world, come back to pure mathematics and then apply it again."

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
| zipWith | combine two lists point by point | the ratio of two helices at each point; the mixed step in `no_twist` | maybe |
| iterate | apply a step n times | **climb**, **flatten** | have |
| fix | a value the step leaves alone | every line on dial k fixes −1/k, the wall (`lawMap_fixes_wall`, page 0.7); not yet named as a move | yes: absorb and solve could cite it instead of computing |
| proof as a value | a proof is data passed to the next function (Curry–Howard) | the certificate row of 9.2.5's SQL reading | have |
| type classes | one definition for every type with the right structure | one proof on a commutative semiring covers every number system ([0.4.4.1](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)) | have |
| lazy streams | infinite lists, computed on demand | infinite chains and limits | first marked no (needs limits); kept as the candidate **unroll**: a chain read item by item, any finite part in core Lean |

### SQL and relational algebra

| Operation | What it does | Lines up with | Shorter? |
|---|---|---|---|
| view | rewrite every row, nothing lost | **lift**, **turn**, **apply** | have |
| join | two rows in, one row out | **compose** | have |
| optimiser rewrites | equal queries: reassociate and reorder joins | **regroup**, **swap**, **collapse**, `circ_ac` | have |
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
| swizzle | pick or reorder parts of a vector (v.yx) | read the parts of a multi-part number (quaternions, the four-part join) | first marked no (notation only); kept as the candidate **swizzle**: swap the parts, the conjugate |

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

- `chain_groupBy`: every chain, of any length, is its layers. One theorem in place of one per length.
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
- `swap_across`: the new move. f after g is g after f, then a shift by their cross product, on any dials.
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
| GroupBy | group items by a key | **GROUP BY** by layers (`chain_groupBy`) |
| Join | match rows from two lists | **compose** |
| Concat, Append, Prepend | glue lists together | `fold_append`: the chain of a glued list is the two chains composed |
| Zip | pair two lists point by point | `zip` (veneer); `zip_fold'` |
| Union, Intersect, Except | set union, intersection, difference | the cube and inclusion–exclusion ([0.1.2](../../../0__trunk/0_1_2__boolean-lattice/README.md)); dial −1 is the chance of a union |
| All | does every item pass a test | **guard** (`guard_fold`): a test that holds at 0 and survives the operation holds for the chain |
| Repeat, then Aggregate | combine n copies | **climb** |
| Max, MaxBy | the largest item | **bound by peak** |
| Sum, Count | add up; count | `fold` on dial 0 (Count is the sum of ones) |
| FirstOrDefault, DefaultIfEmpty, `??` | give a stand-in value when there is none | replaced by **decline**, which returns "no value" instead of a made-up one (the no-junk-values idea) |
| record value equality | two records are equal when every field is | `Aff.ext'`: two lines are equal when slope and intercept are (page 0.7); also **by_lift** |
| deconstruction, `var (m, b) = f` | take a record apart into its fields | **stretch** and **read** |
| expression trees, deferred execution | a query kept as data and run later | the reflection behind `circ_ac`; **defer** and **unroll** |
| immutability, init-only | a value never changes after it is made | every Lean value is immutable |

### Candidates, likeliest first

| Order | Feature | Proof use here | Likely gain |
|---|---|---|---|
| 1 | SelectMany (flatMap; Chunk and Java's flatMap are the same): **built as `unnest`** (below) | a chain of chains is one chain: compose each block, then compose the results, equals composing everything at once | yes: block-by-block arguments (inclusion–exclusion by groups of events) in one statement; a short induction on `fold_append` |
| 2 | Any (with the wall): **built as `probe`** (below) | the chain lands on the wall −1/k exactly when some element does, because its slope is the product of the slopes and a product is 0 only when a factor is | yes: one global statement in place of checking each element; needs no zero divisors (whole numbers, fractions) |
| 3 | Take and Skip; TakeWhile and SkipWhile: **built as `cut`** (below) | cut a chain at any point: chain = chain of the first part ∘ chain of the rest; TakeWhile cuts where a test first fails, such as the rising part of a one-peak list | yes: proofs that go "up to the peak, then after" (is unimodal, bound by peak) cut the chain once, globally |
| 4 | Partition (Java's partitioningBy, Kotlin's partition; in LINQ a GroupBy on true and false) | on one dial, a chain is the chain of the items that pass composed with the chain of those that fail | yes: separate positive and negative terms, or events and non-events, in one step |
| 5 | OrderBy and Reverse | on one dial, any reordering of a chain gives the same value (`circ_ac` does this for a fixed number of items; this would do it for n). Across dials order matters, and undoing a chain is the reversed chain of undos (**shrink**) | maybe: needs Lean's list permutations, which core Lean has |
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
such as Three.js offer them. Nothing is built: the candidates wait for his pick.

**The picture.** A camera mostly does things we already have: moving, scaling and turning are lifts, the perspective
divide is setting the stretch aside, and a scene graph is a fold down a path. What is new is a handful of ways to see
a composition: as a slide toward the wall (lerp), as a change of zoom that swaps one dial for another, and, from
animation, as a deformation over time that never lets a zero cross the path, which is the step the helix comparisons
keep needing.

### Already here

| Graphics feature | What it does | Ours |
|---|---|---|
| perspective divide | divide by depth, so far things look smaller | **set the stretch aside** (perspective to orthographic) and **defer** (divide once, at the end) |
| normalize | scale a vector to length 1 | **set the stretch aside** |
| dot product | how far two vectors point the same way | the real part of z times the conjugate of w (**split**, **swizzle**) |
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
| 1 | slide | `MathUtils.lerp`, `Vector3.lerp` | every composition is a slide toward the wall: a ∘ b = mix(b, −1/k, −k·a), b moved the fraction −k·a of the way to −1/k (k ≠ 0, over the fractions) | yes: names the picture behind **pin** (each line scales about the wall); an exact one-line fact |
| 2 | zoom | `PerspectiveCamera.zoom`, `Object3D.scale` | scaling everything by s turns dial k into dial k/s: s·(a ∘ₖ b) = (s·a) ∘ₖ/ₛ (s·b). Already a library theorem, `dial_rescale` (pages 5.5.2 and 5.2.4), not yet a move | yes: a proof on dial 1 covers every nonzero dial, one proof for the whole range of dials |
| 3 | morph | `KeyframeTrack` with an `Interpolant`; `AnimationAction.crossFadeTo` | move one path into another over time, checking that no zero ever crosses the path; then both turn the same number of times (the homotopy step of the argument principle, here in steps) | yes, the biggest prize: it is the step the Lee–Yang race and the helix comparison keep reaching for. Needs a step-by-step turn count in core Lean; the smooth form needs Mathlib |
| 4 | unwrap | `MathUtils.euclideanModulo` (wraps), `Cylindrical` | the angle wrapped onto the circle versus unwrapped along the helix: counting turns is reading the unwrapped angle, which is the helix lift | yes: names the picture of Brennan's default proof model (track the turning along the helix) as one move |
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

**Levels, the Three.js way.** Three.js is a simpler layer over WebGL: a `Mesh` or a `PerspectiveCamera` is built from
WebGL's buffers and matrices. Page 9.2.5 now gives every move a level read off what it is built on, level 0 being the
moves built on the operation alone; that is the same layering, with our level-0 moves in WebGL's place.

## Assumptions

- Most of this is a catalogue, not a result: every "yes" is a judgement about which proofs would get shorter,
  to be tested by writing them. GROUP BY and the cross product are proved in Lean (section above);
  `comm_iff_same_dial` and `on_dial` need a field, the rest work on any commutative semiring or ring.
- The links to existing moves and theorems are to Lean names on page 9.2.5 and page 0.7, which are proved.
- The expansion formula in item 1 is checked for three elements in Lean (`dial_three`); the n-element form follows
  from 1 + k·(a ∘ b ∘ …) = (1 + k·a)(1 + k·b)… and is now in Lean (`chain_groupBy`).
- Round 2 (LINQ, records) is a survey: the gains are judgements; SelectMany (`unnest`), Any (`probe`) and Take, Skip and TakeWhile (`cut`) are built and proved over any commutative semiring, `probe_wall` with no zero divisors and 1 ≠ 0. Items 2, 4 and 5 hold on one dial over values with no zero divisors (2) or commuting values (4, 5); across dials order matters.
- Round 3 (graphics beyond the shaders, animation included) is a survey; none of it is built. The Three.js names are from its documented API as known, not re-read line by line for this page. The identities in items 1, 2, 6 and 7 are one-line algebra over the fractions with k ≠ 0 (item 2 is proved, `dial_rescale`); item 3's turn count is the argument principle, known, and in core Lean it would be a discrete version.
- The three families were read from what they are known for (standard library functions, SQL clauses, shader
  built-ins); no one language's documentation was quoted.

## Known vs new

- **Known.** Every operation here is standard in its field: map, fold, fusion and scan in functional programming
  (Bird and Meertens' calculus of lists); views, joins, aggregates and the optimiser's rewrite rules in relational
  algebra (Codd 1970); homogeneous coordinates, matrix chaining and slerp in computer graphics. The expansion by
  layers is the elementary symmetric functions. That 1-D affine maps are 2×2 matrices is textbook.
- **Known (round 2).** LINQ's standard query operators (Meijer, Beckman and Bierman 2006; .NET 3.5, 2007) and C#'s records (C# 9, 2020) are the functional list operations and value types under C# names. The facts behind the candidates are standard: a fold over a flattened list is the fold of folds; a product is zero only when a factor is (an integral domain); a commutative fold ignores order and splits over any partition; the idempotents of a ∘ a = a are 0 and −1/k.
- **Known (round 3).** Lerp, look-at, perspective projection, scene graphs, easing and blending are standard graphics (any textbook, and libraries such as Three.js). Homotopy invariance of the winding number and its reparametrization invariance are standard complex analysis. Reading a ∘ b as a lerp toward the wall is the affine map written about its fixed point, which is known; naming it as a move is ours.
- **Reframing.** Lining each of them up with a move of the operation, and asking which would shorten proofs here.
- **Tried in Lean, also known.** ∏(1 + k·aᵢ) = Σ kʲ·eⱼ is the generating function of the elementary symmetric
  functions. That the commutator of two maps y = m·x + b is a shift by (m₁ − 1)·b₂ − (m₂ − 1)·b₁, and that two
  such maps commute exactly when they share a fixed point, is standard for the affine group of the line.
- **New.** Nothing in the mathematics. Naming them as proof moves (GROUP BY by layer, swap across with a shift)
  is our framing.
