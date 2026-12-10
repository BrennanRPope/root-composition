# Borrowed operations: a draft catalogue of proof moves from functional, SQL and shader languages (Dec 10, 2026)

**Tree [9.2.5.1-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · round 1 of [9.2.5](../README.md) · draft catalogue · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

*Dec 10, 2026.* Brennan, on a call: "let's look at ... some of the functional languages and the SQL, and then also
the graphing languages, the shader languages, to ... compile a list of possible operations that might be useful in
proofs." About graphics: "We could at least look to those for inspiration as far as the set of operations that might
be useful." And the reason: "what I'm trying to do is ... use some of the applied mathematics work that's already been
done in the world, come back to pure mathematics and then apply it again."

**The result.** Thirty operations from the three families, checked against the proof moves of
[9.2.5](../README.md). Fourteen are already here, as a move or a library theorem under another name: map is carry, a
join is compose, a shader's affine matrix is the lift. Thirteen are candidates that could shorten proofs. Three bring no
proof gain. The six worth trying first are below the table; two of them land on open items of 9.2.5 (the three-way
expansion and swap across dials).

![Thirty borrowed operations in three columns, coloured by whether they are already a move, a candidate, or no gain](figures/borrowed.png)

*Each box is one operation, with the move or step it lines up with underneath. Green: already here. Orange: a
candidate. Grey: no proof gain expected. Drawn by [`figures.py`](figures.py); the tables below are the source.*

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
| lazy streams | infinite lists, computed on demand | infinite chains and limits | no: needs real numbers and limits, which core Lean lacks |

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
| NULL | "no value" instead of a made-up one | the "no junk values" idea (Dec 9 call): `solve` could return nothing at the wall instead of a junk value | no: clearer, not shorter |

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
| swizzle | pick or reorder parts of a vector (v.yx) | read the parts of a multi-part number (quaternions, the four-part join) | no: notation only |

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

None of these is tried yet, so none is called a limit or a success.

## Assumptions

- This is a catalogue, not a result: nothing on this page is proved here, and every "yes" is a judgement about
  which proofs would get shorter, to be tested by writing them.
- The links to existing moves and theorems are to Lean names on page 9.2.5 and page 0.7, which are proved.
- The expansion formula in item 1 is checked for three elements in Lean (`dial_three`); the n-element form follows
  from 1 + k·(a ∘ b ∘ …) = (1 + k·a)(1 + k·b)… and is not yet in Lean.
- The three families were read from what they are known for (standard library functions, SQL clauses, shader
  built-ins); no one language's documentation was quoted.

## Known vs new

- **Known.** Every operation here is standard in its field: map, fold, fusion and scan in functional programming
  (Bird and Meertens' calculus of lists); views, joins, aggregates and the optimiser's rewrite rules in relational
  algebra (Codd 1970); homogeneous coordinates, matrix chaining and slerp in computer graphics. The expansion by
  layers is the elementary symmetric functions. That 1-D affine maps are 2×2 matrices is textbook.
- **Reframing.** Lining each of them up with a move of the operation, and asking which would shorten proofs here.
- **New.** Nothing yet.
