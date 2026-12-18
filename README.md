# Root Composition

***A map of maps***

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24539304.svg)](https://doi.org/10.5281/zenodo.24539304)
[![CI](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml/badge.svg)](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml)
[![Lean kernel axioms: standard only](https://img.shields.io/badge/Lean%20kernel%20axioms-standard%20only-blue)](ASSUMPTIONS.md)
[![sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen)](ASSUMPTIONS.md)
[![Reality Check](https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2FBrennanRPope%2Froot-composition%2Freality-check-results%2Fbadge.json)](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md)

<p align="center"><img src="topics/0__trunk/0_1_9__aggregate/core.png" width="62%" alt="Two elements drawn as arrows from the origin to the points (1, 0.5) and (1, 1.2). Their product is a third arrow whose angle is the sum of their two angles; extended, it crosses the line re = 1 at height 4.25, the composed value."></p>

**The core picture.** Every element is a point: x sits at (1, x), on the line re = 1. Composing two elements multiplies their points, and two things happen at once: the turns add (α + β) and the lengths multiply. The answer is the slope of the new ray, which is where it crosses the line re = 1. Away from the wall (the one element whose length is 0, met below), nothing is lost: every turn can be turned back.

The picture is drawn on the dial where the turn is an ordinary rotation, (k, d) = (0, 1) of the family (a + b + k·ab)/(1 − d·ab) (composing there is (a + b)/(1 − ab), how tangents of angles add). On the project's own rule, a ∘ₖ b = a + b + k·ab (d = 0), the same product (1, a)·(1, b) = (1, a ∘ₖ b) stays on the line re = 1, and what multiplies is the stretch 1 + k·a, the side of the grid of picks in [axiom 1](docs/AXIOMS.md).

**The main operations, each beside its picture.** The same point-and-turn picture carries every operation the theory is built from:

![Compose, undo, aggregate and decompose as turns of a point in the plane](topics/0__trunk/0_1_9__aggregate/geometry.png)

- **Compose:** a ∘ b; multiply the points (1, a) and (1, b), so the turns add.
- **Undo:** −a/(1 + k·a); the point whose turn cancels a's, so the product lands back on the flat axis, value 0.
- **Aggregate:** fold ∘ over x₁ … xₙ; a walk from (1, 0), one turn per element, with the slope read once at the end.
- **Decompose:** fill one branch with 0; the same walk with that turn left out, since 0 is the point (1, 0), which does not turn.

The equations and the shapes say the same thing, and the [aggregate page, 0.1.9](topics/0__trunk/0_1_9__aggregate/README.md#each-operation-beside-its-picture) sets them side by side, with the norm and with the operations still waiting for their picture. The figures are drawn by that page's `figures.py`.

---

**What this project is for.** Root Composition studies one binary operation, a ∘ₖ b = a + b + k·ab, as a common language for the places in mathematics and physics where things compose. The operation is classical: it is Jacobson's circle operation and the multiplicative formal group law, and through 1 + k(a ∘ₖ b) = (1 + ka)(1 + kb) it is ordinary multiplication in shifted coordinates. The project asks how far that one rule reaches: which known composition rules it reproduces, which classifications it organises, and where it stops. Its theorems are checked in Lean 4, and where a page leans on a result it does not prove, the page names it.

**What it offers.**
- **A lens:** results organised around the operation, with each step read as a turn plus a stretch (a point moving along a helix).
- **A proof language:** a curated vocabulary of named Lean lemmas ("proof moves") that starts from the operation's own steps, so that a proof reads as a chain of named moves.
- **A test bed:** known theorems rewritten in that language beside their usual proofs, line for line, and one open problem where it is being tried.

**What is established.** A library of several thousand machine-checked statements in core Lean 4 with no Mathlib, most of them short identities. Among them:
- the operation's algebra, and its picture as lines y = (1 + ka)x + a sharing the fixed point −1/k;
- velocity addition (after the change of variable d(u) = 2u/(1 − u)), Cartesian products and power sets as instances of the operation;
- the classification of two-dimensional number systems, and which multiplication tables the operation preserves;
- π, e, Γ(1/2)² = π, Stirling's formula with Robbins' remainder and Wallis's product, built from fractions with no real-number type;
- Fermat's Last Theorem for exponent 4, Wilson's theorem and Kummer's theorem on the carries in binomial coefficients.

These are known results, reframed or reformalised, and each is labelled as such. One result may be new: a rule for when the Lee–Yang property holds on the ℓp ball (all zeros real exactly when n ≤ 1 + p² or p is even). It is computer-assisted for 1.1 ≤ p ≤ 50, not refereed, and conditional in Lean on named analytic inputs; its proof uses Pólya's and Laguerre's tools rather than the operation.

**What is not claimed.** The physics models here are built on axioms chosen so that known physics comes out. They show where the operation fits; they are not a derivation of physics from first principles, and they do not unify quantum mechanics and gravity.

**Where to go next.** [Key results](docs/CLAIMS.md) (each with its evidence and novelty label) · [The axioms](docs/AXIOMS.md) · [How to check everything](docs/SETUP.md) · [For mathematicians](docs/FOR-MATHEMATICIANS.md) · [Open problems](docs/OPEN-TASKS.md), kept apart from results · How to cite: the DOI badge above.

> *"This work is all about changing perspective in a way that is repeatable and consistent and deterministic."* (Brennan Pope, Nov 30, 2026)

## What this is

A way of seeing mathematics through one operation, plus a language for writing proofs the way a programmer thinks.

- **The lens:** the operation a ∘ₖ b = a + b + k·ab. The operation itself is known mathematics; what this project adds is organizing results around it, and around a picture of every step as a turn plus a stretch, like a point moving along a helix.
- **The language:** a curated vocabulary of named Lean lemmas ("proof moves"), whose first moves are the operation's own steps and which read like database queries (SQL, LINQ) and graphics operations. Names follow one scheme: `is_` for yes-or-no tests, `yield_` for steps that hand back a proved fact, plain verbs for steps that change a shape. Each move carries a level, a running use count and a place on a try list ([proof moves, 9.2.5](topics/9__reviews/9_2_5__proof-moves/)).
- **The test bed:** real problems, to see whether the lens and the language do work rather than restate it. The [showcase page, 9.2.5.2](topics/9__reviews/9_2_5__proof-moves/9_2_5_2__showcase/) sets proofs in moves beside the usual proofs, line for line; some come out shorter and some longer, and a longer one is read as a sign that a move may be missing. The [proof index](docs/PROOF-INDEX.md) lists every known theorem the repo proves, where it is proved, whether it is in moves yet and which are proved more than once. The Lee–Yang question on the ℓp ball ([shape-dial survey](topics/2__shapes/2_2_5__shape-dial-survey/README.md)) is where the moves are being tried on an open problem.

## Contents

- [What this is](#what-this-is)
- [Scope](#scope)
- [The guiding principle: an idea, not a catalog](#the-guiding-principle-an-idea-not-a-catalog)
- [It starts with y = mx + b](#it-starts-with-y--mx--b)
- [Why "a map of maps"](#why-a-map-of-maps)
- [Why "root"](#why-root)
- [From one rule to a theory: the axioms](#from-one-rule-to-a-theory-the-axioms)
- [What the axioms give, and what they don't](#what-the-axioms-give-and-what-they-dont)
- [Where it unifies](#where-it-unifies)
- [What the lens made easy to see](#what-the-lens-made-easy-to-see)
- [Leads worth a first look](#leads-worth-a-first-look)
- [Where this sits in mathematics](#where-this-sits-in-mathematics)
- [How the work is checked](#how-the-work-is-checked)
- [Finding your way around](#finding-your-way-around)
- [How to contribute](#how-to-contribute)
- [Cite, credits and license](#cite-credits-and-license)

## Scope

One operation, two settings: order is a choice (Brennan, Dec 8, 2026).

- **One centre, order doesn't matter.** Elements on one dial all hold the same point fixed (−1/k), so they commute, and the operation is ordinary multiplication in shifted units (C01, C02; [axioms page](docs/AXIOMS.md), 2.1 and 2.2). Wherever k can be divided by, every nonzero dial is the same up to units; over whole numbers it can't, and the dial carries content ([the whole-number dial](topics/7__pure-math/7_4_5__whole-number-dial/), C03).
- **Different centres, order matters.** Straight lines y = mx + b with different fixed points, mixed dials, quaternions and frames compose in an order that matters; the lift and grouping still hold there (proved in Lean, with k central), and the other core results are proved for the commuting case ([axioms page](docs/AXIOMS.md), 2.2).

What it reaches, with the labels the work has earned:

- **Number systems:** Lean proves the classification behind a working rule, that a problem's moves pick its number system (complex, dual and split planes by the sign of p² + 4q, after Yaglom; quaternions) (C115, [number jobs](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/)).
- **Lee–Yang on the ℓp ball:** a rule that may be new. It sits in the one-centre setting, but the proof uses Pólya's and Laguerre's tools, not the operation, and in Lean it is conditional: the analytic steps and the interval checks are inputs, not proved there. Whether the operation explains its cutoff is open ([shape-dial survey](topics/2__shapes/2_2_5__shape-dial-survey/README.md), section N3).
- **Physics models:** speeds, frames, complex values and the tensor product, built on axioms chosen so that known physics comes out. Lean proves the ingredients; the step from the axioms to each result is argued on its page ([axioms page](docs/AXIOMS.md), section 2).
- **Where it stops:** the negative results are kept ([axioms page](docs/AXIOMS.md), Limits and section 6).

## The guiding principle: an idea, not a catalog

More than anything, this project tries to stay one idea, a theory, rather than a catalog of facts (Brennan, Nov 30, 2026). A theory is a compression: it stays small while what it explains grows. So each addition has to explain something it wasn't built for, and a fact added only for its own sake stays out of the core. Everything below is written with that test in mind. One more rule runs through it: an outcome counts only when it is geometric, with a geometric underpinning we're sure of, and pictures are how the proofs are understood.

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

None of this is new. Lines composed this way are the affine maps of the line, the ones sharing a centre are what geometers call homotheties, and at k = 1 the rule is ring theory's circle operation ([names](topics/0__trunk/0_1_4__affine-names/README.md); [the operation in m and b](topics/0__trunk/0_7__slope-intercept/README.md), with pictures). What the project adds is following this one rule, with its dial, through many parts of mathematics and physics, and writing down where it stops.

## Why "a map of maps"

Each move is a map from one view of a number to another, like a change of units or of frame. The operation is how those maps join up. It makes them deterministic (the same move always does the same thing) and associative (stacked moves land in the same place however you group them).

Ordinary arithmetic throws information away: 3 × 0 = 0 forgets the 3. Away from the wall every move here can be undone, so a chain of moves loses nothing. A picture shows why. Stretch a unit square by a one way and by b the other: the area beyond the old square is a + b + ab, two edge strips plus a corner patch, and nothing is lost. With three numbers you get a cube whose pieces come in layers of 1, 3, 3, 1, a row of Pascal's triangle ([the Boolean lattice](topics/0__trunk/0_1_2__boolean-lattice/README.md)). Keep the links and you can dial from any view to any other.

## Why "root"

A root is what things grow from, and the operation has roots in the plain sense too. Splitting a move into two equal half-moves, c ∘ₖ c = a, comes down to an ordinary square root of the slope: (1 + k·c)² = 1 + k·a. In the literature that half-move is a functional square root of the line (Kuczma, Choczewski and Ger, 1990). It exists on the near side of the wall and fails past it. So the name marks the edge the operation shows everywhere: where a move can be split and undone, and where it can't. The project was called Affine Composition Theory until Dec 1, 2026; the full story of the name is in [For mathematicians](docs/FOR-MATHEMATICIANS.md#two-layers-and-the-name).

**A small irony (Brennan's catch, Dec 8, 2026).** The Pythagoreans were shaken to find that the square root of 2 is not a fraction. Since the theory now runs on fractions, that old shock does real work here. A move splits into two equal half-moves only when its slope is the square of a fraction, which means every prime in it appears an even number of times. And two regions with different pulls can pass a turn between them only when the ratio of their pulls is the square of a fraction (proved in Lean). So the roots in Root Composition are what split pulled regions into islands: pulls 1, 4 and 9 on one, 2, 8 and 18 on another, 3 and 12 on a third ([prime exponents](topics/0__trunk/0_9__fractions-underneath/0_9_1__prime-exponents/README.md)).

## From one rule to a theory: the axioms

An **axiom** is a starting assumption, taken as true without proof. Root Composition starts from the operation above, which since Dec 14, 2026 is itself counted out of picks from finite collections (see the axioms page), from every point carrying its own frame (its own clock and rulers, with no shared clock for the whole universe), and from a syncing process that makes neighbouring frames tend to agree. A few more rules were added by hand because the results needed them. Each is flagged as a patch, to be derived later, and none counts as a success until it is; some have since been derived and retired.

The axioms and their status are kept in one place, [docs/AXIOMS.md](docs/AXIOMS.md), so this page doesn't number or count them.

The **core results** are the main path from the axioms to what we observe. Each is either proved in Lean or checked by a script. They are told there as one story, from the operation itself up through the mathematics it rebuilds to the physics, and each core result has its quicker follow-ons, the **corollaries**, listed underneath it. That page puts the whole picture in one place: the axioms, the core results, the **limits** (results that mark where the theory stops), what is taken from outside, what is still open and what is ruled out. Every change to the axioms is logged, with what it fixed and what it broke, in [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md).

The same results are drawn two ways, side by side: from above as rings, and from the side as a tree.

<p align="center"><img src="docs/axioms/axioms_map.png" width="49%" alt="From above: the axioms at the centre, core results proved in Lean and checked numerically in rings around them, the limits as the outer ring; unproven, open and ruled-out pieces outside"> <img src="docs/axioms/axioms_tree.png" width="49%" alt="From the side: the axioms as the root, each core result above the results it rests on, and the limits branching off to the side"></p>

- *From above (rings):* the axioms at the centre; green is proved from them in Lean, blue is checked numerically (core results bold, corollaries plain), and the grey outer ring is the limits, where the theory stops. Outside, orange is added by hand, purple is open and red was tried and ruled out. Drawn by `docs/axioms/axioms_map.py`.
- *From the side (tree):* the axioms are the root, and each core result sits above the ones it rests on (thick boxes are core results, thin ones corollaries), so going up the tree shows what depends on what; the limits branch off to the right. Drawn by `docs/axioms/axioms_tree.py`.

## What the axioms give, and what they don't

The results are grouped by how each one is backed, using Reality Check's labels ([docs/REALITY-CHECK.md](docs/REALITY-CHECK.md)): **derived** means proved in Lean from the axioms, with no flagged axiom or unproven piece in the chain. In practice Lean proves the ingredients, and the step from the axioms to the result is argued on the result's page; it is not yet stated as one Lean theorem of the form "axioms imply result".

### Derived: proved in Lean from the axioms

- **Relativity's velocity addition is the operation** after the change of variable d(u) = 2u/(1 − u) (proved in Lean). Also in Lean: when a value's lift squares to −1, as unit quaternions and some 2 × 2 matrices can, two steps give −1 and four give 1, the sign pattern of a spin-½ half turn; reading this as spin is our interpretation.
- **Set theory's product is in the operation.** Pick from one set, from another, or from both: that is (1 + a)(1 + b) − 1 = a ∘₁ b choices, so the Cartesian product is exactly what dial 1 adds over dial 0, and power sets compose at the same dial: (2^a − 1) ∘₁ (2^b − 1) = 2^(a+b) − 1. Proved in Lean; unions of freely overlapping sets and infinite sets don't come out ([sets from the operation](topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/README.md)).
- **Speeds, light's limit and slow moving clocks follow from the relativity principle plus one observed fact,** that some finite speed is the same in every frame (this picks Einstein's case over Galileo's). Axiom 2 was widened on Dec 6, 2026 to say that a frame can't tell its own state of motion from any other, which is the relativity principle itself. With that, speed is a frame's ruler reading over its clock reading, speeds combine by Einstein's rule, light's speed is the same in every frame, and a moving clock runs slow by exactly the measured amount. Proved in Lean on that footing, with frame changes taken to be linear; these are Reality Check's first two targets met (L1, L5). Known physics by another route (Ignatowski 1910), along one line of space only ([speed ruler](topics/4__gravity/4_1_5__speed-ruler/README.md)).
- **The operation alone gives time no direction,** and a record that writes itself can be read back, away from the wall, and erases nothing (proved in Lean; [grown helix](topics/4__gravity/4_4__time-study/4_4_20__grown-helix/)).

### Partly derived: proved in Lean, but resting on a flagged axiom

- **The problem's moves pick the number system.** Do a move twice and see what you get: if it turns you round the problem is complex (clocks, waves), if it puts you back it is split (speed, the light wall), if it vanishes it is dual (rates). One home the theory already built holds them all, the quaternions and the Grassmann numbers (matter that can't share a state) included, so switching systems is just looking along another move; the octonions are the first system that can't come in, and nothing that fails to group can. The classification behind this is proved in Lean (Yaglom's, by the sign of p² + 4q); choosing a system from a problem's moves is the working rule built on it; the home part rests on a flagged axiom ([number jobs](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)).
- **Entanglement follows from the flagged rules that make values complex.** One of those rules (axiom 7) says two cells combine as a product, which is the tensor product, the usual source of entanglement in quantum theory; so this sorts entanglement into place rather than explaining it. A pair that has met holds one shared record that local turns can't undo, and reading one end settles the other without sending anything. Some steps are proved in Lean and the rest checked by script ([threads from products](topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md)).

### Checked numerically, resting on an unproven piece

- **Space stretches as much as clocks slow.** With frames that tend to agree, light grazing the Sun bends by 1.751 arcseconds and Mercury's orbit turns by 42.98 arcseconds a century, matching the measured values (about 1.75 and 43). The derivation rests on one working assumption, stated on its page: syncing frames charges nothing for merely relabelling points. That assumption is general relativity's own defining one (with a spin-2 field it gives Einstein's equation, the Fierz–Pauli and Deser route), so getting general relativity's numbers is expected, not a separate success. Kept fair at every order, that assumption gives Einstein's equation (C80), and both measured values are fitted through general relativity's PPN framework, so by the testing rule these comparisons count as unproven ([Reality Check](docs/REALITY-CHECK.md)) ([sync and stretch](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md)).
- **Frames kept fair at every order give Einstein's equation, if one unproven piece holds,** so a spinning black hole is Kerr's and rings as the GW250114 signal did, with no recipe added for spin. This is checked by script, not yet in Lean, and leans on one unproven piece: fairness to smooth relabelling, which a grid of cells has only approximately. Whether it joins the core results is still to be decided ([ruler check](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md)).
- **The price of energy at a place is its clock rate.** One more unit of energy is worth more where clocks run fast, which is the gravitational redshift measured by Pound and Rebka and corrected for in every GPS satellite. Its exact pieces are proved in Lean and the full statement is checked numerically, using one unproven piece: that energy couples to clocks ([price](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md)).

### Unproven

- **The flagged axioms**, marked on [docs/AXIOMS.md](docs/AXIOMS.md).
- **A particle's width.** The axioms' own costs give particles no width at all; only an unproven cost from superconductivity theory (Ginzburg and Landau's) does.
- **The sizes of Planck's constant ħ, Newton's G and the particle masses.** The axioms fix only one ratio, the smallest step in space over the smallest step in time, which is the speed of light.

### Ruled out, and kept on purpose

These belong to the story as much as the successes: each marks a place where the idea stops.

- **Clocks alone can't be gravity.** A clock field leaves space flat, so light would bend only half as much as measured, the same way Nordström's 1913 theory fails.
- **A rule that fit gravity beautifully was retired.** Clocks and rulers that both grow exponentially made curvature fall right out, but spinning black holes built on it ring about 15% too low against the GW250114 gravitational-wave signal, and no refit rescues it.
- **Heavier particles as more turns in one place.** Masses would go as squared counts, and the muon and tau masses miss the nearest squares by about 5%.
- **Quark colour from a frame's three rulers, or from the grid of cells.** Neither gives the three colours quarks have.
- **Entanglement from a shared start alone.** It stops at Bell's limit, which experiments pass.

The full list, with the evidence for each, is section 6 of [docs/AXIOMS.md](docs/AXIOMS.md).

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

Settled results, with no more work planned, that became easy to see once the pieces sat in one toolkit. Each is checked on main, most of the mathematics and physics is known, and each line names who found it. Nothing here is a new prediction.

- **Quantum mechanics' i is one shared quarter turn.** Given two textbook facts as stated assumptions, energy = ħ × turning rate and "only energy differences matter" (plus two technical ones on the page), Lean proves that they force every Hamiltonian to turn states by the same quarter turn J with J² = −1, which does the job of i. The building blocks are Segal's and Ashtekar and Magnon's, and Stueckelberg (1960) already showed that real quantum theory needs one such J commuting with every observable; the short route here is a variation on that, not claimed as new. ([rotations-force-i](topics/3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md))
- **Feynman's checkerboard and Kac's random walk are one chain.** Set the dial to −i and the chain is Feynman's checkerboard, which goes to Dirac's equation; set it to −1 and it is Kac's telegraph walk, which goes to diffusion. The link is known (Gaveau, Jacobson, Kac and Schulman 1984); the one-chain identity is, as far as we have looked, not stated in this form in print. It is a continuation in the mass, not a Wick rotation. ([checkerboard](topics/3__quantum/3_1__why-i/3_1_2__checkerboard/README.md))
- **Special relativity and the black-hole river use the same operation.** Velocity addition is the circle operation in d = 2u/(1 − u). In the river picture of a black hole (Painlevé 1921, Gullstrand 1922, Hamilton and Lisle 2008) the clock and radial-ruler deficits are circle inverses, which matches the doubled bending of light: given γ = 1 from general relativity, the two halves contribute equally. ([relativity](topics/4__gravity/4_1_1__relativity/), [general-relativity](topics/4__gravity/4_2_1__general-relativity/))
- **Gravity's four classical routes go through, and it is clear where the metric has to come in.** A dial that varies only by place can't give curvature in 3D or 4D (Schur's theorem). A dial on each pair of directions is a metric, and with it the routes of Jacobson (1995), teleparallel gravity, Lovelock (1971) and Deser (1970) all reach Einstein's equations. The routes are argued on the page and checked by script; the identities each step uses are in Lean. ([gr-bridges](topics/4__gravity/4_2_2__gr-bridges/README.md))
- **Three probability tools are one dial.** Sugeno's λ-measure (1974), Tsallis' q-algebra (1988) and α-determinantal point processes (Shirai and Takahashi 2003) are the same a + b + k·ab at different k (checked by script; the identities in Lean). ([dial-point-processes](topics/5__fields/5_2_4__dial-point-processes/), [measure-probability](topics/7__pure-math/7_2_7__measure-probability/))
- **One plane holds the composition laws.** Every law (a + b + k·ab)/(1 − d·ab) is a point (k, d) on one plane, which is Coleman and McGuinness's 1991 classification of rational formal group laws; more than 44 known laws are placed on it, from velocity addition to Hirzebruch's genera (checked by script; the identities in Lean). ([landscape](topics/0__trunk/0_4_1__landscape/))
- **One roundness dial reaches every angular shape.** Aimed at a polytope's faces, the ℓp dial gives a ball at p = 2 and the exact shape at p = ∞, for every regular polytope in 2D to 6D, permutohedra, associahedra and more. Checked, with Lean against Mathlib. ([shape-dials](topics/2__shapes/2_2_4__shape-dials/README.md))
- **The hyperoperation ladder's laws, for every rung.** Read through x ↦ 1 + x, Goodstein's 1947 ladder gets a fused twin at every rung, and which laws each rung keeps is proved in Lean. ([hyperoperation-ladder](topics/0__trunk/0_2_1__hyperoperation-ladder/))
- **Chebyshev's real zeros are shadows of points on a circle.** Composing a slope z with itself n times gives zⁿ; seen from the side, x = (z + z⁻¹)/2, that is Chebyshev's Tₙ. A zero needs z²ⁿ = −1, which puts z on the unit circle, so every zero is real and inside (−1, 1), and Tₘ ∘ Tₙ = Tₘₙ because (zⁿ)ᵐ = zᵐⁿ. All classical (Chebyshev 1854); asked for by Brennan, proved in Lean against Mathlib. ([chebyshev-real-zeros](topics/7__pure-math/7_2_12__chebyshev-real-zeros/README.md))
- **Riemann's zeros under heat flow are shock waves.** They are the poles of a Burgers gas, through Cole's and Hopf's 1950–51 transform, and a pair of zeros landing on the line is a shock forming. Classical; kept as a finding about how the zeros move, not as a lead on the Riemann hypothesis, which this project no longer pursues as a goal: it treats the hypothesis as proved, by choice, on an announced proof still under review ([axioms page](docs/AXIOMS.md), section 4), and does not prove it here. ([physical-model](topics/6__big-problems/6_1_1__riemann/6_1_1_11__physical-model/README.md))

## Leads worth a first look

Open questions that clear five boxes: still open, resting on a result proved in Lean or passing a framework check on main, testable with the repo's own tools, tied to a big question or to the toolkit itself, and honest about what is shown. There is no fixed number. [docs/LEADS.md](docs/LEADS.md) explains the boxes and keeps the full list, including leads that fail a box and leads that are closed.

- **Why the Newman–Janis shift works.** Shifting a non-spinning black hole's source along its axis by i·a gives Kerr's spinning black hole, a shift Newman and Janis found in 1965; why it works is still discussed, with partial explanations in print (for example through the Kerr–Schild double copy). Kerr's hole follows if frames are kept fair to smooth relabelling at every order (above; checked by script, one unproven piece); what is open here is whether the operation explains the shift. In the river picture that one move sets each cell's speed and turn, and every field equation of empty space holds to 50 digits. Since i is a setting of the dial here, the theory might explain the shift; it doesn't yet. Proved in Lean in part. ([spinning-river](topics/4__gravity/4_2_4__gravity-from-theory/4_2_4_4__spinning-river/README.md))
- **A fractional power set without the axiom of choice.** With choice, there is no dial of power sets: the halves P^(1/2), P^(1/4), … would have to shrink forever. Lean proves the argument once for every well-ordered scale of sizes, in the proof language (page 9.2.5.3.16); it is the standard well-ordering argument, and the obstruction may well be folklore. Without choice the obstruction goes away (Karagila 2014), and we have not found the dial built or ruled out in print; a permutation model is a concrete line of attack. ([fractional-powerset](topics/1__dials/1_4_5__fractional-powerset/))
- **e at fractional rung heights.** Building e from the n-cube at any real rung height s gives a smooth family through 2, e and e^(e−1), using Szekeres's and Écalle's iteration theory. No closed form is known at the half rung (2.27102741…, which failed a 120-digit integer-relation search), and the follow-ups, starting with entropy and Rényi at height s, are open. The rung ladder at real height is a framework check. ([e-every-height](topics/0__trunk/0_2_2__fractional-rungs/0_2_2_1__e-every-height/))
- **The Tate curve for Mathlib.** Mathlib has no Tate curve. A draft is in Lean, built by CI, with its E₄, E₆ and Δ matched to Mathlib's modular forms. Still to do: merge it with the overlapping pieces of Buzzard's FLT project, then the uniformisation, where the circle operation's node law would be the q = 0 end. Not yet sent to Mathlib. ([MathlibCandidates](lean-library-mathlib/MathlibCandidates/))

## Where this sits in mathematics

The core is standard mathematics, and the repo uses its names: the affine group of the line (the "ax + b group") in Lie theory, the multiplicative formal group law of Bochner and Lazard, ring theory's circle operation and Jacobson's adjoint group, the contractions of Inönü and Wigner, and Klein's Erlangen program, which defines a geometry by its moves. What is new is not a theorem at the core. It is the organization: one route from y = mx + b out to light cones, chaos and fractals, every page coded on one tree, and the misses kept. It doesn't claim to solve quantum gravity or any famous problem; it shows that some ideas usually kept apart are the same idea.

Said plainly: every nonzero dial is ordinary multiplication in shifted units (C02, C03 in [the claims](docs/CLAIMS.md)); wherever k can be divided by, the dials differ only by units (over whole numbers they don't: [the whole-number dial](topics/7__pure-math/7_4_5__whole-number-dial/)), so every fact about the operation is a fact about multiplication plus a change of variable, and the project's own test found that proofs through the operation were never shorter than the usual ones ([proof complexity](topics/9__reviews/9_2_3__proof-complexity/), C24). The physics results come from axioms chosen so that known physics comes out, and the labels say so. What holds up is the map itself and its teaching route, a few small results that may be new (the Lee–Yang rule above is the strongest, and it doesn't use the operation), the negative results that mark where the idea stops, and the method: a rigor ladder, forced fits flagged, failures kept, and a theory-neutral [Reality Check](docs/REALITY-CHECK.md) that grades this theory too.

### What's here that could help mathematicians

A strict list of what is usable now: three sharp open questions (the Lee–Yang rule on the ℓp ball among them), five tools (a machine-checked library of the a + b + k·ab family, a map of one-parameter composition laws, a proved map of where the operation sits in gravity, and more), six negative results that save effort, and known results usefully reframed. Each entry says how solid it is and how new. The list, the full mathematical background and what the results rest on are in [docs/FOR-MATHEMATICIANS.md](docs/FOR-MATHEMATICIANS.md).

## How the work is checked

- **Proofs:** every theorem in the [Lean library](lean-library/README.md) is checked by computer, with no gaps (`sorry`) and only Lean's three standard axioms ([ASSUMPTIONS.md](ASSUMPTIONS.md)). A proof is the strongest evidence here.
- **Checks:** each page's scripts test its claims numerically or symbolically and save their output. A passing check shows a claim held on the cases tried; it is evidence, not proof.
- **Labels:** every claim says whether it is known (with its source) or new, and anything chosen to match a target rather than derived is labelled as a fit, with where it broke. [docs/CLAIMS.md](docs/CLAIMS.md) lists the claims the theory stands on, one sentence each, strongest first.
- **Against reality:** the [Reality Check](docs/REALITY-CHECK.md) badge above counts only targets **derived**, proved in Lean from the axioms. "Met" means the theory's model proves the target's Lean goal; for many targets that is a consistency check, since a model can be written to contain the known answer, so a met target is not by itself proof that the theory produces the result. Every other target carries a coloured label for how far its journey has got, partly derived, adapted (the repo's forced fits), unproven or not yet, shown as a progress bar beside the score. An idea from elsewhere counts as derived once it is proved from the axioms, with a credit note saying where it came from.

On every push, [CI](https://github.com/BrennanRPope/root-composition/actions/workflows/ci.yml) rebuilds the proofs and runs the checks of the framework itself; a red badge at the top means something new broke it.

**Run it yourself.** Python 3 and four packages are enough for the framework checks; Lean is needed only to rebuild the proofs. [docs/SETUP.md](docs/SETUP.md) has every step, matching CI.

```
python3 -m pip install numpy scipy sympy mpmath                        # or: -r tools/requirements-checks.txt for every check
python3 tools/run_checks.py --framework                                # expect: every framework check passes.
python3 tools/run_checks.py topics/0__trunk/0_1_2__boolean-lattice/checks.py # rerun one check
bash lean-library/build.sh                                             # needs Lean (docs/SETUP.md); rebuilds what changed, checks every proof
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

**Built with Claude, Anthropic's AI, as a working partner.** Claude wrote nearly all of the Lean proofs and framework checks and ran the tests. Brennan set the questions, chose what to pursue, and reviewed every result.

### License

Copyright 2026 Brennan Pope.

- **Code** (the Lean library and every `.lean` file, the Python checks and scripts, and the page-building code) is under the [Apache License 2.0](LICENSE).
- **Everything else** (the write-ups, READMEs, notes, pages, figures and the data we generated) is under [Creative Commons Attribution 4.0 International](LICENSE-docs) (CC BY 4.0): share and adapt it freely, with credit.
- Outside data copied in for checks, such as the Pantheon+ supernova tables, keeps its own source's terms.
