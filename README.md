# Root Composition

***A map of maps***

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24539304.svg)](https://doi.org/10.5281/zenodo.24539304)
[![CI](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml/badge.svg)](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml)
[![Lean kernel axioms: standard only](https://img.shields.io/badge/Lean%20kernel%20axioms-standard%20only-blue)](ASSUMPTIONS.md)
[![sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen)](ASSUMPTIONS.md)
[![Reality Check](https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2FBrennanRPope%2Froot-composition%2Freality-check-results%2Fbadge.json)](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md)

![The generalized polar picture, read on log rulers: compose adds arrows of turn amount and log size, undo is the arrow back, aggregate is a walk of turns and decompose leaves a step out; on the right, four curves read the same log ruler back as a value in the complex, split, dual and own-rule slices](topics/0__trunk/0_1_9__aggregate/generalized-polar.png)

**The core picture.** Write a number as a size times a pure turn, at every dial, one size and one turn per axis: **generalized polar coordinates**, polar coordinates where the dial sets the size (ordinary polar coordinates are the complex plane's). Sizes and turns reach every number but 0 in the complex plane, and in the split and dual planes the part that holds 1: a quarter of the split plane, half of the dual. Then read both parts on log rulers: the log of the size, and the turn's amount τ. The logarithm is this second step, not the coordinates themselves, and it is what turns multiplying into adding: on those rulers every operation the theory is built from is adding arrows. Composing two elements chains their turns, so the turns' amounts on the log ruler add, and multiplies their sizes, so the logs of the sizes add too; the undo is the arrow back to log ruler 0, the value 0; an aggregate is a walk, one turn per element; and decomposing leaves one step of the walk out. Away from the wall, where a size is 0 (met below), nothing is lost: every arrow can be walked back.

A turn is multiplication by a size-one value of the dial's plane, and it is the same operation at every dial. The dial only sets its kind, by the sign of Δ = k² − 4d: an **elliptic turn** when Δ < 0 (familiar as a rotation), a **parabolic turn** when Δ = 0 (a shear) and a **hyperbolic turn** when Δ > 0 (a squeeze, or a boost when the chain composes changes of frame). Each setting is one slice of this picture: the same size-times-turn coordinates, where the dial's size-one values form a circle or sphere (elliptic turns), a hyperbola (hyperbolic turns) or a pair of lines (parabolic turns). The slice only decides how a turn's amount on the log ruler τ is read back as a value (right panel): through tan in the complex plane, where τ is an angle; through tanh in the split plane, where it is a rapidity; as τ itself in the dual plane, where it is a slope; and on the project's own rule a ∘ₖ b = a + b + k·ab, as (e^(k·τ) − 1)/k, where τ = log(1 + k·a)/k, the log of the lift scaled by the dial (drawn at k = 1). The same two amounts α and β give each slice its own a, b and a ∘ b, and the equations agree with the pictures:

![The same compose drawn in four planes: complex (elliptic turns on circles), split (hyperbolic turns on hyperbolas), dual (parabolic turns along the line re = 1) and the project's own rule a + b + ab, each with its equation, and the quaternions, where the two orders differ](topics/0__trunk/0_1_9__aggregate/slices.png)

In each slice an element x is the point (1, x), composing multiplies the points, and the answer is the slope of the new ray, where it crosses the line re = 1; the grey curves are the points of equal size, circles in the complex plane and hyperbolas in the split plane and on the own rule. On the own rule the product stays on the line re = 1, and what multiplies is the stretch 1 + k·a, the side of the grid of picks in [axiom 1](docs/AXIOMS.md). The four slices are the planes (k, d) of one family, (a + b + k·ab)/(1 − d·ab). Sorting them into complex, dual and split by the sign of the discriminant k² − 4d is the classical Cayley–Klein classification of planes (Yaglom, *A Simple Non-Euclidean Geometry*; generalized complex numbers, Harkin and Harkin 2004). The own rule has d = 0 and k² − 4d > 0, so it is the split plane in a skew basis, not a further number system. The last panel is the quaternions, where an element is 1 + u with u a vector: composing gives (u + v + u × v)/(1 − u·v), the Rodrigues (Gibbs) vector rule for composing rotations, the complex rule along one axis, but with α about one axis and β about another, the cross term u × v makes a ∘ b and b ∘ a differ, so order matters and the turns' amounts no longer simply add.

![The same compose in Cartesian coordinates: a square grid and its image under composing with a, an elliptic turn and stretch in the complex plane, a hyperbolic turn and stretch in the split plane, a parabolic turn in the dual plane, and a skew stretch on the own rule](topics/0__trunk/0_1_9__aggregate/grids.png)

The same row in Cartesian coordinates. Composing with a multiplies every point of the plane by (1, a), so it is one linear map, and a square grid goes to a grid of parallelograms. The slice decides the map's shape: an elliptic turn and stretch in the complex plane, a hyperbolic turn and stretch along the light lines in the split plane, a parabolic turn in the dual plane, and on the own rule a skew stretch: one wall line is held and the other is stretched by 1 + k·a, a hyperbolic turn and a stretch seen in a skew basis. In every slice a step is a turn and a stretch; the stretch is the size part, not a fourth kind. The shaded square and the arrow b are carried through it to a ∘ b. Polar coordinates show why the operation is simple; Cartesian coordinates show what it does to the plane.

- **Compose:** a ∘ b; add the arrows: amounts on the log ruler add, sizes multiply.
- **Undo:** −a/(1 + k·a); the arrow back to log ruler 0, so the product is the value 0.
- **Aggregate:** fold ∘ over x₁ … xₙ; a walk, one turn per element, with the value read once at the end.
- **Decompose:** fill one branch with 0; the same walk with that step left out, since 0 is the point (1, 0), which does not turn.

The [aggregate page, 0.1.9](topics/0__trunk/0_1_9__aggregate/README.md#each-operation-beside-its-picture) sets each equation beside its shape, with the norm and with the operations still waiting for their picture; [polar coordinates, 2.3.1](topics/2__shapes/2_3_1__polar-coordinates/README.md) shows how the same coordinates switch between shapes. The figures are drawn by page 0.1.9's `figures.py`.

---

**What this project is for.** Root Composition studies one operation, a ∘ₖ b = a + b + k·ab, as a common language for the places in mathematics and physics where things compose. The operation is classical: it is ring theory's circle operation and the multiplicative formal group law, and through 1 + k(a ∘ₖ b) = (1 + ka)(1 + kb) it is ordinary multiplication in shifted coordinates, the multiplying of points in the picture above. The project asks how far that one rule reaches: which known results it rebuilds, which classifications it organises, and where it stops.

**How it is built.** It starts from counting. The operation is what you get by counting picks from two finite collections, and everything else is built up from whole numbers and fractions, with no real-number type in Root Composition Language and no use of the axiom of choice anywhere in the core library. Every theorem is checked by computer in Lean 4, and where a page leans on a result it does not prove, the page names it.

**What it offers.** A way of seeing mathematics through one operation, plus a language for writing proofs the way a programmer thinks.
- **A lens:** results organised around the operation, with each step read as a turn plus a stretch, the picture above (a point moving along a helix, when the steps are many). The operation itself is known mathematics; what is added is the organisation around it.
- **Root Composition Language,** written inside Lean, in two parts ([the three names](topics/9__reviews/9_2_5__proof-moves/README.md#the-three-names)). The *expression language* is what you build: the operation, its undo, cutting a thing into pieces and putting it back together, and the numbers and curves made from them. The *proof language* is what you show: a curated vocabulary of named Lean lemmas ("proof moves") that starts from the operation's own steps, so that a proof reads as a chain of named moves, like database queries (SQL, LINQ) and graphics operations: `is_` for yes-or-no tests, `yield_` for steps that hand back a proved fact, plain verbs for steps that change a shape ([proof moves, 9.2.5](topics/9__reviews/9_2_5__proof-moves/)).
- **A test bed:** known theorems rewritten in the proof language beside their usual proofs ([showcase, 9.2.5.2](topics/9__reviews/9_2_5__proof-moves/9_2_5_2__showcase/)), one proof kept per fact ([proof index](docs/PROOF-INDEX.md)), and one open problem where the moves are being tried.

**What is not claimed.** The physics pages show where the operation fits, starting from plain rules about finite points that each keep their own clock and rulers. Every piece added by hand or tuned so that known physics comes out is labelled. They are not a derivation of physics from first principles, and they do not unify quantum mechanics and gravity.

**Where to go next.** [The axioms and core results](docs/AXIOMS.md) · [Key results](docs/CLAIMS.md) (each with its evidence and novelty label) · [How to check everything](docs/SETUP.md) · [For mathematicians](docs/FOR-MATHEMATICIANS.md) · [Open problems](docs/OPEN-TASKS.md), kept apart from results · How to cite: the DOI badge above.

> *This work is about changing perspective in a way that is repeatable, consistent and deterministic.*

## Contents

- [The guiding principle: an idea, not a catalog](#the-guiding-principle-an-idea-not-a-catalog)
- [It starts with y = mx + b](#it-starts-with-y--mx--b)
- [Why the name](#why-the-name)
- [From counting to a theory: the axioms](#from-counting-to-a-theory-the-axioms)
- [What follows, and how firmly](#what-follows-and-how-firmly)
- [Where it unifies](#where-it-unifies)
- [What the lens made easy to see](#what-the-lens-made-easy-to-see)
- [Leads worth a first look](#leads-worth-a-first-look)
- [Where this sits in mathematics](#where-this-sits-in-mathematics)
- [How the work is checked](#how-the-work-is-checked)
- [Finding your way around](#finding-your-way-around)
- [How to contribute](#how-to-contribute)
- [Cite, credits and license](#cite-credits-and-license)

## The guiding principle: an idea, not a catalog

More than anything, this project tries to stay one idea, a theory, rather than a catalog of facts. A theory is a compression: it stays small while what it explains grows. So each addition has to explain something it wasn't built for, and a fact added only for its own sake stays out of the core. One more rule runs through it: an outcome counts only when it is geometric, with a geometric underpinning we're sure of, which is why every operation carries its picture beside its equation.

## It starts with y = mx + b

Everyone meets y = mx + b in school as a line to graph. Read it instead as a move you make on a number: scale it by m, then shift it by b. Make one move and then another, and you get another move of the same kind:

    first y = 2x + 1, then y = 3x − 1:   y = 3(2x + 1) − 1 = 6x + 2
    first y = 3x − 1, then y = 2x + 1:   y = 2(3x − 1) + 1 = 6x − 1

The slopes multiply (6 either way), but the shift depends on which move came first. That is about the simplest rule with both scaling and shifting in it, and already the order matters: a first taste of non-commutativity, from something a ninth grader knows.

![Two lines composed in both orders, and lines through one centre composed](docs/y-mx-b.svg)

Each move has a centre, the one point it leaves where it was (where its line crosses y = x). y = 2x + 1 keeps −1 in place; y = 3x − 1 keeps 1/2. Moves that share a centre don't care about order: y = 3x + 2 also keeps −1, and with y = 2x + 1 it gives y = 6x + 5 either way round.

That shared-centre family is the project's core operation. Put the centre at −1/k, where k is a setting we call the **dial**. A line through that centre is fixed by its intercept, because its slope has to be m = 1 + k·b. Making the moves with intercepts a and b, in either order, gives the line with slope (1 + k·a)(1 + k·b) and intercept

    a ∘ₖ b = a + b + k·ab

So the operation is how intercepts combine when lines share a centre, and the slope 1 + k·a, called the **lift**, turns it into plain multiplication. Two settings of the dial show the range. At k = 1, a = 1 and b = 2 give 1 + 2 + 2 = 5: the y = 6x + 5 above. At k = 0 the centre runs off to infinity, every slope is 1, and the operation is ordinary addition. The element a = −1/k is the **wall**: its line has slope 0, sends every number to the centre, and can't be undone.

For values whose order matters, such as matrices, the dial stands between the two, a·k·b. For numbers that is the same; [why it stands there](topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_2__where-order-matters/README.md).

None of this is new. Lines composed this way are the affine maps of the line, the ones sharing a centre are what geometers call homotheties, and at k = 1 the rule is ring theory's circle operation ([names](topics/0__trunk/0_1_4__affine-names/README.md); [the operation in m and b](topics/0__trunk/0_7__slope-intercept/README.md), with pictures). What the project adds is following this one rule, with its dial, through many parts of mathematics and physics, and writing down where it stops.

## Why the name

**A map of maps.** Each move is a map from one view of a number to another, like a change of units or of frame, and the operation is how those maps join up: the same move always does the same thing, and stacked moves land in the same place however you group them. Ordinary arithmetic throws information away (3 × 0 = 0 forgets the 3); here, away from the wall, every move can be undone, so a chain of moves loses nothing. Stretch a unit square by a one way and by b the other, and the new area is a + b + ab: two edge strips and a corner patch, nothing lost. With three numbers the pieces of the cube come in layers of 1, 3, 3, 1, a row of Pascal's triangle ([the Boolean lattice](topics/0__trunk/0_1_2__boolean-lattice/README.md)).

**Root.** Splitting a move into two equal half-moves, c ∘ₖ c = a, comes down to an ordinary square root of the slope: (1 + k·c)² = 1 + k·a. It exists on the near side of the wall and fails past it, so the name marks the edge the operation shows everywhere: where a move can be split and undone, and where it can't. Since the theory runs on fractions, the old surprise that √2 is not a fraction does real work here: it is what splits regions with different pulls into islands that can't pass a turn between them ([prime exponents](topics/0__trunk/0_9__fractions-underneath/0_9_1__prime-exponents/README.md)). The full story of the name, which was Affine Composition Theory until Dec 1, 2026, is in [For mathematicians](docs/FOR-MATHEMATICIANS.md#two-layers-and-the-name).

## From counting to a theory: the axioms

An **axiom** is a starting assumption, taken as true without proof. Root Composition keeps them few, single-purpose and finite, and lists them in one place, [docs/AXIOMS.md](docs/AXIOMS.md). They come in two parts, kept apart. The first says nothing about nature and is all the mathematics needs:

- **Counting picks.** Things come in finite collections. Pick one from the first, one from the second, or one from each in one of k kinds, and the count of picks is a + b + k·ab. So the operation is not assumed as a formula; it is what counting gives, and signed numbers, fractions and the other number systems are built from counts.
The rest are assumptions about nature, and they start the physics, called **Causal Composition** here because it is built on composition and is about how one event leads to another:

- **Local frames.** Space is finitely many points, each linked to its neighbours. Each point reads everything against its own zero, its own clock and rulers, and none can tell it is moving. There is no shared clock for the whole universe.
- **Neighbours tend to agree.** An update at a point reads only that point and its neighbours, neighbouring zeros pull on each other, and a floor on the quantity an update keeps makes the pull point toward the neighbours and bounds how strong it is.

The physics uses the mathematics, never the other way round, so everything in the mathematics stands whether or not the physics turns out right. The proofs are split the same way, into two Lean packages, and every build checks the wall between them ([the mathematics and the physics, kept apart](docs/MATH-AND-PHYSICS.md)). The words "causal composition" also turn up as an ordinary phrase in papers on the foundations of quantum theory; in this repo they always name this physics.

The **core results** are the main path from those axioms to what we observe, each proved in Lean or checked by a script, with quicker follow-ons, **corollaries**, listed under them. Several of them began as axioms and were later retired into results: a pull between neighbours turned out to be built from meetings, and what a meeting does (keeping a record, grouping, losing nothing, combining two cells the way quantum theory combines them) now follows from the axioms plus two named readings, assumed and not derived: that of two steps far apart neither is first, not even in what the two share, and that a meeting is the same combined pick the operation counts. Those two readings are the assumptions left where those axioms stood. The first is also behind a result on quantum theory's side, that a step on arrows can only take fixed shares and add them up; there two more readings are put in by hand, that a step far away can add and that any two pages of arrows, however long, can share a table ([docs/AXIOMS.md](docs/AXIOMS.md#1-the-physics-axioms), Part II). Every change is logged, with what it fixed and what it broke, in [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md).

The same results are drawn two ways, from above as rings and from the side as a tree:

<p align="center"><img src="docs/axioms/axioms_map.png" width="49%" alt="From above: the axioms at the centre, core results proved in Lean and checked numerically in rings around them, the limits as the outer ring; unproven, open and ruled-out pieces outside"> <img src="docs/axioms/axioms_tree.png" width="49%" alt="From the side: the axioms as the root, each core result above the results it rests on, and the limits branching off to the side"></p>

*Green is proved from the axioms in Lean, blue is checked numerically, grey is the limits, where the theory stops; outside, orange is added by hand, purple is open and red was tried and ruled out. [docs/AXIOMS.md](docs/AXIOMS.md) has the key and the whole picture.*

## What follows, and how firmly

Every result carries a label for how it is backed, the same labels [Reality Check](docs/REALITY-CHECK.md) uses: **derived** (proved in Lean from the axioms), **partly derived**, **adapted** (reworked to fit, including forced fits) and **unproven**. In practice Lean proves the ingredients, and the step from the axioms to a result is argued on the result's page. A few of each:

- **Derived.** Counting picks gives the operation and its lift, and the Cartesian product is exactly what dial 1 adds over dial 0 ([sets from the operation](topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/README.md)). A problem's moves pick its number system: a move that squares to −1 makes it complex, to +1 split, to 0 dual ([number jobs](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)). From "no point can tell it is moving" plus one observed fact, a speed that is the same in every frame, come relativity's velocity addition, light's speed limit and slow moving clocks, along one line of space ([speed ruler](topics/4__gravity/4_1_5__speed-ruler/README.md)). The undo is proved too.
- **Partly derived.** The pull between neighbours and the rules of a meeting are proved from the axioms plus the two named readings above. Two cells combine as the tensor product, the usual source of entanglement in quantum theory; it rests on the reading of a meeting above, so it sorts entanglement into place rather than explaining it ([threads from products](topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md)).
- **Unproven.** With frames that tend to agree, light grazing the Sun bends by 1.751 arcseconds and Mercury's orbit turns by 42.98 arcseconds a century, matching what is measured; but the step leans on an assumption that is general relativity's own, and the measured values were fitted through general relativity, so the comparison counts as unproven ([sync and stretch](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md)). The sizes of Planck's constant, Newton's G and the particle masses are not fixed by the axioms at all.
- **Ruled out, and kept on purpose.** Clocks alone can't be gravity (light would bend half as much); a rule that fit gravity beautifully made spinning black holes ring about 15% too low against a measured gravitational-wave signal; masses as squared counts miss by about 5%; and a shared start alone can't reach the entanglement experiments see. Each marks a place where the idea stops ([axioms page](docs/AXIOMS.md), section 6, and its limits).

## Where it unifies

It's easy to get stuck in one corner of mathematics and miss the forest for the trees. The same box shape, a + b + k·ab, turns up in areas usually kept apart.

![The circle-operation box in the middle, with counting, primes, probability, special relativity, general relativity and topology hanging off it](docs/where-it-unifies.svg)

- **Counting:** multiplying out (1 + t₁)(1 + t₂)… gives one term per subset, so the 2ⁿ subsets of n things are the box's corners.
- **Primes:** a dial on each prime runs from ζ(s)/ζ(2s) at one end to Riemann's ζ(s) at the other.
- **Probability:** at k = −1 the operation is "A or B" for independent events, p + q − pq; Sugeno's λ-measure and determinantal point processes are the same dial.
- **Special relativity:** adding velocities is the operation, and rapidities simply add.
- **General relativity:** in the "river" picture of a black hole, clocks and radial rulers stretch by inverse amounts, which matches light bending twice Newton's angle (given γ = 1 from general relativity, the clock and ruler halves contribute equally).
- **Electromagnetism:** the speed of light fixes the one dial setting at which the wave equation keeps its form.
- **Composition laws, topology, Clifford algebra and shapes:** every rule of the form (a + b + k·ab)/(1 − d·ab) is a point on one plane, Hirzebruch's genera lie on one line of it, and one roundness dial reaches every polytope.

Every link here is known mathematics; what the box adds is one shape that holds them all, so a fact in one area suggests where to look in another. The full table, with sources and folders, is in [For mathematicians](docs/FOR-MATHEMATICIANS.md#where-it-unifies-the-full-table).

## What the lens made easy to see

Settled results, mostly known mathematics and physics, that became easy to see once the pieces sat in one toolkit. Each page names who found it first; nothing here is a new prediction.

- **Quantum mechanics' i is one shared quarter turn.** Given that energy is a turning rate and only energy differences matter, Lean proves every evolution turns states by the same quarter turn J with J² = −1, which does the job of i ([rotations force i](topics/3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md)).
- **A quantum walk and a random walk are one chain.** Set the dial to −i and the chain goes to the relativistic electron's equation; set it to −1 and it goes to diffusion ([checkerboard](topics/3__quantum/3_1__why-i/3_1_2__checkerboard/README.md)).
- **Special relativity and a black hole use the same operation.** Velocity addition is the operation after a change of variable, and in the "river" picture of a black hole the clock and ruler deficits are each other's undo ([relativity](topics/4__gravity/4_1_1__relativity/), [general relativity](topics/4__gravity/4_2_1__general-relativity/)).
- **Three probability tools are one dial,** the same a + b + k·ab at different k ([dial point processes](topics/5__fields/5_2_4__dial-point-processes/)).
- **One plane holds the composition laws.** Every law (a + b + k·ab)/(1 − d·ab) is a point (k, d), and dozens of known laws, from velocity addition to the genera of topology, are placed on it ([landscape](topics/0__trunk/0_4_1__landscape/)).
- **One roundness dial reaches every angular shape,** from a ball to the exact polytope, for every regular polytope up to six dimensions and more ([shape dials](topics/2__shapes/2_2_4__shape-dials/README.md)).
- **A real zero is the shadow of a point on a circle.** Composing a slope with itself n times and looking from the side gives the classical cosine-multiple polynomials, whose zeros are all real for that reason ([real zeros](topics/7__pure-math/7_2_12__chebyshev-real-zeros/README.md)).

## Leads worth a first look

Open questions that are still open, rest on something proved in Lean or checked on main, can be tested with the repo's own tools, and are tied to a big question or to the toolkit itself. [docs/LEADS.md](docs/LEADS.md) keeps the full list, closed leads included.

- **When are all the zeros real on the ℓp ball?** A rule that may be new: exactly when n ≤ 1 + p² or p is even (the Lee–Yang property). It is computer-assisted for 1.1 ≤ p ≤ 50, not refereed, and conditional in Lean on named analytic inputs; a global proof built from the repo's own whole-number work is the goal, and whether the operation explains the cutoff is open ([shape-dial survey](topics/2__shapes/2_2_5__shape-dial-survey/README.md)).
- **Why a complex shift spins a black hole.** Shifting a still black hole's source along its axis by i·a gives the spinning one, a trick found in 1965 and still not fully explained. Since i is a setting of the dial here, the operation might explain it; it doesn't yet ([spinning river](topics/4__gravity/4_2_4__gravity-from-theory/4_2_4_4__spinning-river/README.md)).
- **A fractional power set without the axiom of choice.** With choice there can be no "half power set"; Lean proves the obstruction. Without choice it goes away, and we have not found the dial built or ruled out in print ([fractional power set](topics/1__dials/1_4_5__fractional-powerset/)).
- **e at fractional rung heights.** Building e from the n-cube at any real height gives a smooth family through 2, e and e^(e−1), with no closed form known at the half rung ([e at every height](topics/0__trunk/0_2_2__fractional-rungs/0_2_2_1__e-every-height/)).

## Where this sits in mathematics

The core is standard mathematics, and the repo uses its names: the affine group of the line, the multiplicative formal group law, ring theory's circle operation, and the old idea that a geometry is defined by its moves. Every nonzero dial is ordinary multiplication in shifted units, so every fact about the operation is a fact about multiplication plus a change of variable, and the project's own test found that proofs through the operation were never shorter than the usual ones ([proof complexity](topics/9__reviews/9_2_3__proof-complexity/)). What is new is not a theorem at the core. It is the organisation: one route from y = mx + b out to light cones, chaos and fractals, every page on one tree, the misses kept, and a theory-neutral [Reality Check](docs/REALITY-CHECK.md) that grades this theory too. [For mathematicians](docs/FOR-MATHEMATICIANS.md) lists what is usable now (open questions, tools, negative results that save effort), each with how solid and how new it is.

## How the work is checked

- **Proofs:** every theorem in the two Lean packages, the [mathematics](lean-library/README.md) and the [physics](lean-causal-composition/README.md), is checked by computer, with no gaps (`sorry`) and only Lean's standard axioms ([ASSUMPTIONS.md](ASSUMPTIONS.md)).
- **Finite and constructive:** every build checks that Root Composition Language reaches no real-number type ([docs/REAL-FREE.md](docs/REAL-FREE.md)) and that no proof in either package relies on the axiom of choice ([docs/CHOICE-FREE.md](docs/CHOICE-FREE.md)). π, e and the factorial's growth formula are built this way, from fractions.
- **Checks:** each page's scripts test its claims numerically or symbolically and save their output. A passing check is evidence, not proof.
- **Labels:** every claim says whether it is known (with its source) or new, and anything chosen to match a target is labelled a fit, with where it broke. [docs/CLAIMS.md](docs/CLAIMS.md) lists the claims the theory stands on, strongest first.
- **Against reality:** the [Reality Check](docs/REALITY-CHECK.md) badge above counts only targets derived from the axioms in Lean; a met target can be a consistency check rather than proof that the theory produces the result, and the page says which.

On every push, [CI](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml) rebuilds the proofs and runs the framework checks; a red badge at the top means something new broke it.

**Run it yourself.** Python 3 and four packages are enough for the framework checks; Lean is needed only to rebuild the proofs. [docs/SETUP.md](docs/SETUP.md) has every step, matching CI.

```
python3 -m pip install numpy scipy sympy mpmath                        # or: -r tools/requirements-checks.txt for every check
python3 tools/run_checks.py --framework                                # expect: every framework check passes.
python3 tools/run_checks.py topics/0__trunk/0_1_2__boolean-lattice/checks.py # rerun one check
bash lean-library/build.sh                                             # the mathematics alone; needs Lean (docs/SETUP.md); checks every proof
bash lean-causal-composition/build.sh                                  # the physics, built on top of it
```

## Finding your way around

- **First time here:** read this page, then [docs/AXIOMS.md](docs/AXIOMS.md) for the one-page picture and [the Boolean lattice](topics/0__trunk/0_1_2__boolean-lattice/README.md) for the theory's shape, short and picture-led.
- **Reviewing:** start with [docs/CLAIMS.md](docs/CLAIMS.md), then [docs/FOR-MATHEMATICIANS.md](docs/FOR-MATHEMATICIANS.md#reviewing-the-work). AI agents can start from [llms.txt](llms.txt).
- **Every page:** [INDEX.md](INDEX.md) lists them all as a tree, with each page's folder. The operation is the trunk,
  [0](topics/0__trunk/), and there are nine main branches: [1 dials](topics/1__dials/), [2 shapes](topics/2__shapes/),
  [3 quantum](topics/3__quantum/), [4 gravity, spacetime and time](topics/4__gravity/),
  [5 fields, matter, heat and flow](topics/5__fields/), [6 big open problems](topics/6__big-problems/) (Riemann,
  Navier–Stokes, Yang–Mills, three bodies), [7 pure-math branches](topics/7__pure-math/),
  [8 applied fields](topics/8__applied/) (chemistry, biology, economics, engineering) and
  [9 tools, maps and reviews](topics/9__reviews/) (the Lean library, audits, naming, Mathlib). Every page carries a
  code, like `3.3.1`: where it hangs (main branch 3, quantum; branch line 3.3; page 1), with a letter for how
  settled it is: W working, O open, S solid, X a dead end kept on purpose ([docs/TREE.md](docs/TREE.md)).
  Glossaries, ledgers and plans are in [docs/](docs/).
- **A tool for Lean users:** [junk-fix/](junk-fix/README.md) is the junk-value linter, an opt-in Lean linter that flags theorems that can reach one of Mathlib's junk values (such as `Real.log 0 = 0`) and writes the fix.
- **Everything else:** [docs/LEADS.md](docs/LEADS.md) keeps every lead, open or closed; [docs/KNOWN-VS-NEW.md](docs/KNOWN-VS-NEW.md) sorts what is known from what is ours; [docs/INTUITIONS.md](docs/INTUITIONS.md) keeps the hunches that steered the work, misses included; [docs/CI-COVERAGE.md](docs/CI-COVERAGE.md) says what the automatic checks cover and what they don't; [docs/GOVERNANCE.md](docs/GOVERNANCE.md) says who decides what; [docs/DATA.md](docs/DATA.md) lists large files left out.

## How to contribute

Corrections, new checks, Lean proofs and sharper literature searches are all welcome. [CONTRIBUTING.md](CONTRIBUTING.md) explains how, and the [code of conduct](CODE_OF_CONDUCT.md) applies everywhere in the project. **Found a problem?** [Open an issue](https://github.com/BrennanRPope/root-composition/issues/new/choose): there are short forms for a mistake, a claim you think fails or a setup problem ([how to report a problem](CONTRIBUTING.md#reporting-a-mistake)). **Questions and ideas** go in [Discussions](https://github.com/BrennanRPope/root-composition/discussions).

The project's working rules are in [CONTRIBUTING.md](CONTRIBUTING.md#design-principles): build on published work first and use its names; prove in Lean whatever is exact; write down the result that would kill an idea before testing it; label anything tuned to fit; and test against what was observed, not against numbers another theory already inferred. [docs/FORKING.md](docs/FORKING.md) covers forking or reusing the work.

## Cite, credits and license

Cite all versions with DOI [10.5281/zenodo.24539304](https://doi.org/10.5281/zenodo.24539304), which always points to the newest release; each release also has its own DOI, listed in the [version history](CHANGELOG.md#version-history). How releases are made is in [CONTRIBUTING.md](CONTRIBUTING.md#releases).

### Credits

**The tricks come from other people.** The ones this repo leans on most: the circle operation of ring theory and the Jacobson radical; Goodstein's hyperoperation ladder (1947); Cole (1951) and Hopf (1950) for the log move that linearises Burgers' equation; Coleman and McGuinness (1991) for the plane of composition laws; Sugeno (1974), Tsallis (1988) and Shirai and Takahashi (2003) for the probability dials; Lee and Yang (1952) and Asano (1970); Rota (1964) for the Boolean lattice; Moran (1946) for fractal dimension; Mayer (1991) for the Gauss-map transfer operator; Jacobson (1995), Lovelock (1971) and Deser (1970) for routes to Einstein's equations; Painlevé (1921), Gullstrand (1922) and Hamilton and Lisle (2008) for the river picture; Newman and Janis (1965); Gaveau, Jacobson, Kac and Schulman (1984); and Turaev and Viro. Each write-up cites its sources, and [the running tally](docs/KNOWN-VS-NEW.md) sorts what is known from what is ours.

**Community tools.** The proofs are checked by [Lean 4](https://lean-lang.org/), and the Mathlib folders build on [Mathlib](https://github.com/leanprover-community/mathlib4) and borrow from Buzzard's Lean FLT project where noted. The checks use NumPy, SciPy, SymPy and mpmath.

**What this repo adds.** One operation and its dials, gathered in one place, with Lean proofs and framework checks of the operation itself, and a record of which known results it reaches.

**Brennan Pope** came up with the circle-operation picture and the idea of one standard toolkit, set the questions, chose what to pursue, and reviewed every result. He is the author.

**Built with Claude, Anthropic's AI, as a working partner.** Claude wrote nearly all of the Lean proofs and framework checks and ran the tests, under the author's direction and review.

### License

Copyright 2026 Brennan Pope.

- **Code** (the Lean library and every `.lean` file, the Python checks and scripts, and the page-building code) is under the [Apache License 2.0](LICENSE).
- **Everything else** (the write-ups, READMEs, notes, pages, figures and the data we generated) is under [Creative Commons Attribution 4.0 International](LICENSE-docs) (CC BY 4.0): share and adapt it freely, with credit.
- Outside data copied in for checks, such as the Pantheon+ supernova tables, keeps its own source's terms.
