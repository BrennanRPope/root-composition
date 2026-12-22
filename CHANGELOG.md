# Changelog

Each `## vX.Y.Z` section below becomes the notes of that GitHub release (and its Zenodo version). Changes to the axioms and core results are also logged one by one, with what each fixed and what it broke, in [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md).

## Version history

A version changes only when VERSION is bumped, not with each commit. Every new DOI Zenodo mints gets a row here. The all-versions DOI [10.5281/zenodo.24539304](https://doi.org/10.5281/zenodo.24539304) always points to the newest release.

| Version | Released | DOI | What changed |
|---|---|---|---|
| [v0.13.0](#v0130) | Dec 22, 2026 | [10.5281/zenodo.25535285](https://doi.org/10.5281/zenodo.25535285) | Headline: the core library is proved without the axiom of choice, and the build fails on any use of it. Also fewer axioms: the old axioms 6 and 7 are now core results 2.11 and 2.13 to 2.15, resting on two named readings, and axiom 3 is split into locality, a pull and a floor (the floor is new). Constructive reals and complex numbers on them; the undo (2.12); the aggregate; the names expression language and proof language. Lean library 7,896 theorems in 353 modules. |
| [v0.12.0](#v0120) | Dec 15, 2026 | [10.5281/zenodo.25239434](https://doi.org/10.5281/zenodo.25239434) | Headline: local frames as four single-purpose parts. Axiom 2 is split into points and neighbours (finitely many, 2a), own zero (2b) and own motion (2c), with agreement (3) worded on updates; results now name the part they rest on, and two results that took a continuum of points as given (C80, C110) read as limits. Also every build checks that Root Composition Language reaches no real numbers, and move set 2.4. Lean library 6,721 theorems in 317 modules. |
| [v0.11.0](#v0110) | Dec 14, 2026 | [10.5281/zenodo.25212433](https://doi.org/10.5281/zenodo.25212433) | Headline: axiom 1 rests on counting. The operation is split into three single-purpose parts on finite counts (collections, combining, kinds of pairing), with a ∘ₖ b = a + b + k·ab counted out of them and the bridge to integers and fractions built in core Lean. Also Γ at every fraction and every number, Γ(1/2)² = π and Γ(1/2) = √π, log as the area under 1/x, move review round 2 and a naming pass to standard terms (rules 2.2 and 2.3), and the count gap for sets that grow like half a power set. Lean library 6,717 theorems in 317 modules. |
| [v0.10.0](#v0100) | Dec 13, 2026 | [10.5281/zenodo.25159077](https://doi.org/10.5281/zenodo.25159077) | Headline: Euler's identity in Root Composition Language. The proof language (RCL) is named and built: is_/yield_/view as moves, a proof index of every known proof in the repo with duplicates marked, proof golf from Fermat to the halting problem, move set 2.0 after checking every move against Lean and Mathlib, and every move reviewed by Brennan. Numbers as shrinking brackets of fractions give e, exp, log, cos, sin, π and i, then cos (π/2) = 0 and e^(iπ) + 1 = 0, all in core Lean. Axioms 6 and 7 read over fractions; the number recipe; Lee–Yang proved for 1.1 ≤ p ≤ 50 (computer-assisted). Lean library 5,915 theorems in 292 modules. |
| [v0.9.0](#v090) | Dec 8, 2026 | [10.5281/zenodo.24964622](https://doi.org/10.5281/zenodo.24964622) | Headline: speeds come out of the axioms. Axiom 2 widened so speeds chain by Einstein's rule and moving clocks run slow (C122, Reality Check's first two targets met); axiom 5 folded into axiom 6; axioms 6 and 7 rest on weaker readings; new core results C108 to C118 told as one story with corollaries; complex values in Lean (C82); the repo tidied for release. |
| [v0.8.0](#v080) | Dec 2, 2026 | [10.5281/zenodo.24759337](https://doi.org/10.5281/zenodo.24759337) | Headline: less taken on faith. Complex values and axiom 4's no-sync rule are now derived (C82, C95), with flagged axioms 6 and 7 replacing "values are complex"; axiom 5, the log reads its last x entries, is added flagged; the exponential clock and rulers are retired as a miss; the operation is forced as the order-free slice of straight-line maps (C88, Lean). Bounds: the axioms fix no mass, scale or temperature; quark colour in five rounds. An axiom change log. Lean library 4,161 theorems in 207 modules. |
| [v0.7.0](#v070) | Dec 2, 2026 | [10.5281/zenodo.24734330](https://doi.org/10.5281/zenodo.24734330) | Headline: the axioms, named and widened. The project is now Root Composition, and the theory is told as axioms and core results (no more "the law"). Local frames that tend to agree become axioms 2 and 3; long-thread entanglement (axiom 4) and the exponential clock and rulers are added flagged as patches. New core results: space stretches as much as clocks slow (light 1.751″, Mercury 42.98″ a century, nothing tuned), and the price of energy at a place is its clock rate. Lean library 4,161 theorems in 207 modules. |
| [v0.6.0](#v060) | Nov 30, 2026 | [10.5281/zenodo.24690598](https://doi.org/10.5281/zenodo.24690598) | Headline: the law in the letters of y = mx + b, and its polar view. An element a is the line with slope m = 1 + k·a (the lift) and intercept b = a; the dial k is itself a slope; three root kinds of angle (circular, plain, hyperbolic). The README gets a subtitle, *A map of maps*, and Brennan's perspective line. Also the law at more levels (matrices to sedenions, tensors). Lean library 3,985 theorems in 184 modules. |
| [v0.5.0](#v050) | Nov 30, 2026 | (not yet recorded here) | Headline: the repo as a tree. Every page has a permanent decimal code (the law is the trunk, 0; nine branches; 57 branch lines; 382 pages) and a status mark, W working, O open, S solid, X dead end kept, which replaces DRAFT. Folders and Lean files carry the codes. Also the law's history page. Lean library unchanged at 3,960 theorems. |
| [v0.4.0](#v040) | Nov 29, 2026 | [10.5281/zenodo.24660408](https://doi.org/10.5281/zenodo.24660408) | Headline: the law reaches every useful shape (DRAFT): one system of knobs, the law's own equations for Q⁵ and K3, and the law forcing all four knobs. Also one equation for the time helix, the naming pass (NAMES.md), Navier–Stokes rounds 6 to 10 ending at Miller's proved blow-up, spinning-river rounds 35 to 40, the strong-coupling hunt behind gravity's weakness, a Mathlib map of 17 modules, the DRAFT label limited to open work, and a narrower per-push CI. Lean library 3,960 theorems in 183 modules. |
| [v0.3.0](#v030) | Nov 28, 2026 | [10.5281/zenodo.24622769](https://doi.org/10.5281/zenodo.24622769) | Headline: what time could be (time study, DRAFT). Also the quantum–gravity bridges study, unimodular gravity, the Navier–Stokes blow-up hunt and the known-vs-yours tally. Lean library 3,957 theorems in 183 modules; CI split into three quick jobs. |
| [v0.2.0](#v020) | Nov 27, 2026 | [10.5281/zenodo.24589932](https://doi.org/10.5281/zenodo.24589932) | Headline: shared-centre fractals (new ties, DRAFT). The two-layer names (Fused Hyperoperation Algebra and Affine Composition Theory), 89 new topic folders, a Mathlib version of the library. Lean library 3,875 theorems in 181 modules. |
| [v0.1.0](#v010) | Nov 25, 2026 | [10.5281/zenodo.24539305](https://doi.org/10.5281/zenodo.24539305) | First public release: the a + b + k·ab framework, a Lean library of 3,003 theorems in 119 modules, lens results for gravity and electromagnetism, and the licenses. |

## Corrections to earlier notes (Dec 16, 2026)

Brennan asked for no overclaims (Dec 15 to 16, 2026: "I just wanna make sure we're not over claiming anything", then "Fix all 51"). These notes correct wording in earlier release notes below, which are kept as written:

- **v0.10.0, Lee–Yang:** "the rule proved for every p from 1.1 to 50" is computer-assisted and not refereed: hand-derived bounds plus certified interval arithmetic in Python, not in Lean or CI. In Lean the rule is a conditional theorem from named inputs, for 1.1 ≤ p ≤ 8.
- **v0.10.0, proof golf:** the Rouché and Brouwer entries are discrete (sampled) versions of Rouché's theorem and Brouwer's theorem in the plane, and the golf line counts set top-level proofs that cite moves against self-contained ones, so they are not like-for-like.
- **v0.12.0, no real numbers:** the check is that Root Composition Language uses no real-number type (no Mathlib ℝ or ℂ, no Float). Limits are built as nested intervals of fractions, so real numbers appear only as those brackets.
- **Citation text:** "over 4,000 theorems" is replaced by "several thousand statements, most of them short identities".

## v0.13.0

Thirteenth release (Dec 22, 2026). A minor version because the axioms changed, each change logged one by one, with what it fixed and what it put at risk, in the [axiom change log](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/AXIOM-CHANGELOG.md).

### Headline: the core library is proved without the axiom of choice

No theorem, definition or instance in the core Lean library reaches Lean's `Classical.choice`, the axiom that lets a proof say "one of these exists, take it" or "it can't fail, so it holds" without showing which or how. Every build follows each declaration down to Lean's own core and fails if any reaches it, with no list of exceptions ([how it was done, and the rule](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/CHOICE-FREE.md)). At this release that covers 7,896 theorems in 353 modules, most of them short identities; the per-theorem list is in [ASSUMPTIONS.md](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/ASSUMPTIONS.md). Constructive mathematics is a long tradition (Brouwer, Bishop) with libraries of its own (CoRN in Coq); what is added here is this library, held to that standard by its own build.

- **Its own fractions and provers.** Core Lean's fractions and its automatic provers `grind` and `omega` bring choice in. The library now has [fractions as pairs of whole numbers compared by cross-multiplying](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/9__reviews/9_2_5__proof-moves/9_2_5_7__fractions/README.md), and provers for ring identities, linear inequalities and field identities whose soundness is proved once, without choice.
- **Constructive reals, and complex numbers on them.** A number is a run of shrinking brackets of fractions, with equal runs [glued into one number](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_53__constructive-reals/README.md). [Complex numbers](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_54__complex-from-constructive-reals/README.md) are pairs of them, and are exactly the maps of the plane that keep a quarter turn.
- **Known theorems, now constructive.** Euler's identity, Γ(1/2) = √π, [Stirling's formula with Robbins' remainder](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_42__stirling-remainder/README.md) and [its constant](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_43__stirling-constant/README.md), and Fermat's Last Theorem for cubes and fourth powers. The theorems are known; the choice-free route on fractions is this project's.

### Fewer axioms

- **Four axioms became core results.** The old axiom 6 (a pull is a meeting) is now core result 2.11, and the three parts of axiom 7 (records are values, meetings group, meetings lose nothing) are 2.13 to 2.15 ([axioms and core results](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/AXIOMS.md)). Two named readings stay as assumptions where those axioms stood: that a meeting is the operation's own combined pick, and that a tick adds member by member over a far frame's readings.
- **Axiom 3 is split into three single-purpose parts:** locality (3a), a pull between neighbours (3b) and a floor (3c). The floor is new and not derived. It replaces the assumed direction of the pull, and it bounds the pull's strength without picking it.
- **Values are complex (2.9)** no longer leans on a list of candidate number systems or a numerical check for the steps now proved in Lean. That each cell has a quarter turn, and that neighbours share it exactly, is still argued on the page and not derived.

### Two things built from the one operation

- **[The undo](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/0__trunk/0_1_8__undo/README.md) (core result 2.12):** an element that can be undone has exactly one undo, on every dial. Removing a known part has one answer, and the wall has no undo.
- **[The aggregate](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/0__trunk/0_1_9__aggregate/README.md) (page 0.1.9):** the operation run down a whole list. The same page draws the core picture that now opens the README: a size times a turn at every dial, called generalized polar coordinates.

### Also new

- **Names for the language.** Root Composition Language has two parts: the *expression language*, whose operations and fields hand back an object, and the *proof language*, whose moves hand back a proved fact. Lean is the host language.
- **[Tropical numbers](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/0__trunk/0_4_4__operation-at-levels/0_4_4_6__tropical/README.md):** read with min and plus, the operation is min(A, B, K + A + B), and it has no wall.
- **Splitting on whole numbers:** parts that split no further are unique on dials 0, 1 and 2 and fail from dial 3 up ([7.4.5](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/7__pure-math/7_4_5__whole-number-dial/README.md)).
- **A data kit** is attached to each release from this one on: claims, proofs, theorems, moves, fields, axioms, pages and terms as JSON and CSV, with loaders for Python and R.
- **[Project decisions](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/DECISIONS.md)** and [parked leads](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/PARKED-LEADS.md) each have a page of their own.

### What this release does not claim

- **The choice check covers the core library only.** The separate [Mathlib edition](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/lean-library-mathlib/README.md) and the topic files that import Mathlib still use choice, and topic drafts outside the library are not checked.
- **"Any ordered field" does not yet include the constructive reals.** Those theorems ask for an order that can be decided, which the fractions have and constructive reals do not. Restating them is future work.
- **Lean checks the mathematics, not the physics.** Where a page reads a result as physics, that reading is an assumption and is labelled. The axioms fix no particle mass, and they do not unify quantum mechanics and gravity. On [Reality Check](https://github.com/BrennanRPope/reality-check) the theory meets 2 of 122 targets, light's speed limit and slow moving clocks, both proved without choice.
- **Nothing here has been refereed.**

### Future work

- **Lee–Yang on the ℓp ball.** For p above 1 and up to 6/5 there is now a [written proof](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/2__shapes/2_2_5__shape-dial-survey/README.md) of one main case, the weight (1 − xᵖ)^p, where the page's two settings a and p are equal. It is on paper, not in Lean, not refereed, and cites some classical facts. Below 1.1 the cases with a between 1 and p are open. From 1.1 to 50 the rule stays computer-assisted. One proof for the whole range is the goal.
- **Lepton masses.** A long series of [tests on the own-zero tick page](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md) looks for the muon's mass and has not derived it. The misses are kept.
- **Under review, not adopted:** a proposed axiom 8 and a proposed wall inertia. No axiom, core result or claim rests on either, and the proposed axiom failed the first test it was not built for ([status and tests](https://github.com/BrennanRPope/root-composition/blob/v0.13.0/docs/AXIOMS.md#under-review-proposed-axioms-not-adopted)).

## v0.12.0

Twelfth release (Dec 15, 2026). A minor version because the axioms changed: axioms 2 and 3 were split into four single-purpose parts, logged in [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.12.0/docs/AXIOM-CHANGELOG.md). Brennan reviewed it on a branch first and said "Merge it".

- **Local frames as four single-purpose parts** (Dec 14 to 15, 2026, Brennan: "for all axioms, I want them to be single responsibility and composable"; "Keep finitely many"). Axiom 2 is now a chain: 2a points and neighbours (finitely many points, each linked to some others), 2b own zero (each point's clock and rulers, with no shared zero) and 2c own motion (no point can tell it is moving). Axiom 3, agreement, keeps its one job: each update moves a point's zero toward its neighbours'. Axiom 6's turns now cite 2b alone (C119) and the speed ruler 2c alone (C122). Pages were checked for results that take infinitely many points as given: the ruler check (C80) now waits on an open step in discrete gravity, and the smooth-soup knots (C110) read as a grid-spacing limit. See [docs/AXIOMS.md](docs/AXIOMS.md). No Lean change.
- **No real numbers in Root Composition Language** (Dec 14, 2026, Brennan: "make that something that happens all the time for every single build"): every build checks that no move or field reaches real or complex numbers ([docs/REAL-FREE.md](docs/REAL-FREE.md)).
- **Move set 2.4**: four pairs of moves merged into one move each, with the setting as a parameter; the square move split into its two jobs and kept as a shortcut (Brennan: "Keep as shortcut").

## v0.11.0

Eleventh release (Dec 14, 2026). A minor version because the axioms changed: axiom 1 was split into three single-purpose parts, logged in [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.11.0/docs/AXIOM-CHANGELOG.md). Brennan reviewed it on a branch first ("I don't want the minor version to change without ... me knowing about it"), then, Dec 14, 2026: "Merge it".

- **Axiom 1 rests on counting** (Dec 14, 2026, Brennan, on a call: "as little assumed as possible", "based on our finite ... work ... as opposed to anything that requires continuous numbers", "I want single purpose axioms just like single purpose functions"). Axiom 1, the operation, is now a chain of three parts: 1a collections (things come in finite collections, counted by whole numbers), 1b combining (pick one from the first, one from the second, or one from each) and 1c kinds of pairing (a one-from-each pick comes in one of k kinds). Counting the picks gives a ∘ₖ b = a + b + k·ab (core Lean on lists, page [7.1.5.1](topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/README.md)); new in core Lean, casting counts to integers and fractions keeps the operation, and a fractional dial p/q is a count with a unit of q. Negative dials still rest on the Mathlib build, and a complex dial comes in through the built levels, not as a count ([docs/AXIOMS.md](docs/AXIOMS.md) section 1). Known math underneath (casts are ring maps); the reading as the ground of axiom 1 is ours.
- **Γ, from fractions to every number** (Dec 13 to 14, 2026, Brennan: "Start Γ(1/2)² = π", then "Build it"): the integral by halving boxes and its rules, out to infinity; Γ at whole numbers (n!), at every fraction and at every number s > 0, with Γ(s + 1) = s·Γ(s); Γ(1/2)² = π in five steps, then the root of a number and Γ(1/2) = √π ([9.2.5.4.14 to 9.2.5.4.40](topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/README.md)). Log as the area under 1/x, equal to the series log, with log(xy) = log x + log y and e^(log t) = t (Brennan: "The more geometric proofs, the better"). All core Lean, no real numbers. Known math; the route on fractions and in moves is ours.
- **Move review round 2 and a naming pass** (Dec 13 to 14, 2026, Brennan: "Yes", then "All of them"): moves renamed to say what they do, merged into one action with named settings, split where they did two things, and checked against standard terms in mathematics, computer science, graphics, physics and engineering (rules versions 2.2 and 2.3, [docs/PROOF-INDEX.md](docs/PROOF-INDEX.md)). Fields join moves on the language's design surface (Brennan: "Make it a field"): the line's slope is the field `Aff.slope`.
- **Sets and power sets** (Dec 13 to 14, 2026): no halving dial of power sets on any well-ordered sizes, in moves ([9.2.5.3.16](topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_16__dyadic-dial/README.md)); the count gap, that no set built over atoms grows like half a power set ([1.4.5.1](topics/1__dials/1_4_5__fractional-powerset/1_4_5_1__support-count-gap/README.md)).
- **Also** e at every rung height, the height walk built ([0.2.2.1](topics/0__trunk/0_2_2__fractional-rungs/0_2_2_1__e-every-height/README.md)); the Dec 8 Lee–Yang composition-count check on the ℓp ball brought onto main; and caching gaps closed (named numbers in cached values, THEOREMS.md checked in CI, saved outputs of hand-run checks).

## v0.10.0

Tenth release (Dec 13, 2026). A minor version because the axioms changed: axioms 6 and 7 moved from real numbers to fractions (Dec 8), and core results 2.3 and the number systems were reworded or widened, each logged in [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.10.0/docs/AXIOM-CHANGELOG.md). Brennan, Dec 13, 2026: "Let's wait until we have euler's identity in RCL", then "Cut the release". Known math throughout the limits work; the route on fractions and the proof language are ours.

- **Euler's identity, e^(iπ) + 1 = 0, in Root Composition Language** (Dec 13, 2026, Brennan: "Build it"): for π the number built from Machin's Gregory sums, exp's series at i·s, for s close enough to π and taken far enough, is within any ε of −1, with one argument and no case split ([9.2.5.4.13](topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_13__euler-identity/README.md)). It rests on cos (π/2) = 0 and cos π = −1 ([9.2.5.4.12](topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_12__cos-half-pi/README.md)), built in the order Brennan approved ("Build it in that order"): angle addition, cos and sin of a number, Gregory's sum as the angle of 1 + ix, then Machin's product.
- **Numbers as shrinking brackets of fractions** (Dec 12 to 13, 2026, Brennan: "if we can do our own more efficient derivation"): [9.2.5.4 Limits](topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/README.md) builds e, exp, log, cos, sin, π and i, with adding, multiplying and equality of numbers, exp (a + b) = exp a · exp b, cos² + sin² = 1 and e^(it) = cos t + i sin t, all in core Lean with no real numbers. i is read as the missing half of the operation's half turn. Computed values are proved once as named `cached_` theorems ([docs/CACHED-VALUES.md](docs/CACHED-VALUES.md)).
- **Root Composition Language, the proof language** (Dec 9 to 13, 2026): proofs as chains of moves, named by Brennan's rules (`is_` tests, `yield_` hands back a proved fact, `view as` changes the view; precise, unique names). Every move was checked against Lean and Mathlib and 39 copies were dropped (move set 2.0); every remaining move has Brennan's verdict and a plain-words and a formal explanation; Lean's own lemmas are wrapped as six moves where the language's names read better ([9.2.5](topics/9__reviews/9_2_5__proof-moves/README.md)).
- **Proof index and proof golf** (Dec 11 to 12, 2026, Brennan: "let's create the index"): [docs/PROOF-INDEX.md](docs/PROOF-INDEX.md) lists every known theorem the repo proves, with duplicates marked and move use counts kept by script. Proof golf rewrites famous proofs in moves: infinitely many primes, Fermat's little theorem, Wilson, the Chinese remainder theorem, Euler's theorem, Bézout, Cantor, Russell, pigeonhole, the halting problem, AM–GM, Young's inequality, Gauss–Lucas, Rouché, Brouwer in the plane and Jensen.
- **Axioms 6 and 7 read over fractions** (Dec 8, 2026, Brennan: "Switch them"), with [0.9 Fractions underneath](topics/0__trunk/0_9__fractions-underneath/README.md) on what stays exact and what becomes a limit; the [number recipe](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_3__number-recipe/README.md) (0.4.4.3): every number system the operation can carry, with octonions by [doubling](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md) (0.4.4.2); biquaternions and vectors added to the number-systems core result, and core result 2.3 reworded so a positive Δ gives the split plane only when it is a square over fractions.
- **Lee–Yang** (Dec 10 to 11, 2026): the rule proved for every p from 1.1 to 50 (computer-assisted disc bound), a hand-proof skeleton for p ≥ 4 and the Kummer leash below 4, with the misses kept. A global proof in RCL is the next aim.

## v0.9.0

Ninth release (Dec 8, 2026). A minor version because the axioms changed: axiom 2 widened, axiom 5 folded into axiom 6, and axioms 6 and 7 reworked, still flagged. Each change is logged one by one, with what it fixed and what it broke, in [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.9.0/docs/AXIOM-CHANGELOG.md). Brennan, Dec 8, 2026: "Cut both releases".

- **Complex values in Lean, with fraction parts (C82)** (Dec 7, 2026, Brennan, on a call: "I'd like to do both ... let's just go ahead and go with any recommended work next"): the rung exclusions behind core result 2.9 are proved in Lean using fractions only, in line with the finite, rational core: octonions break grouping, a real cell has no quarter turn, two quaternion cells can't share one untouched by local turns (their joint centre is plain numbers), two complex cells can, and two real cells hide a joint record no local read sees ([4.4.29.32](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md), `WhyComplex.rungs_picked`). Still checked only: complex local reads reaching all 16 joint values, and sync making the two turns one. Still rests on flagged axioms 6 and 7. Known math throughout (Frobenius, Stueckelberg, Wootters); the reading is ours.
- **Axiom 2 widened: a frame's own zero covers its motion; the speed ruler is a core result (C122)** (Dec 6, 2026, Brennan: "Yes, widen axiom 2"). Speeds chain by Einstein's rule, light's speed is shared, a moving clock runs slow; Reality Check's L1 and L5 are the first targets met.
- **Axioms 5, 6 and 7 reworked, still flagged** (Dec 3 to 5, 2026). Axiom 5 is folded into axiom 6 (Dec 4, "Fold it in"); axiom 6 rests on axiom 2's own zero, its tick part on "a pull is a meeting" (Dec 5, "1. yes", "Both"); axiom 7 rests on four rules, with "lose nothing" corrected to placements (Dec 5, "Swap it", "Both").
- **New core results** (Dec 3 to 4, 2026): the tensor product (C108), the Fourier transform (C109), the wall is light speed (C114), the problem's moves pick the number system, Grassmann numbers included (C115), the set product (C117) and power sets (C118), with a Limits section for local k (C107).
- **Core results told as one story** (Dec 4, 2026, Brennan: "Corollaries. That sounds pretty good"): headings in docs/AXIOMS.md section 2, with corollaries under the result each leans on.
- **Cleanup before release** (Dec 5, 2026, Brennan: "All three", "Rename them"): the AI-made brainstorm images are gone, described in words; the README's results are split into derived, partly derived and checked on an unproven piece; pages that treated retired axioms as live carry a note; broken links fixed; the folders that used "law" for the theory now say "operation".
- **Reality Check labels and progress bar** (Dec 3, 2026, Brennan: "maybe different colors", then "yes i like that"): every Reality Check answer carries a coloured label, Derived, Partly derived, Adapted, Unproven or Not yet, with a progress bar split by label beside the score, which still counts only Derived. Ideas from elsewhere carry a credit note (`origin`). Q7 moved from borrowed to adapted. "Borrowed" is now **unproven** across the repo's pages, README, axioms page wording, claims and tree (Brennan: "Unproven's good", "I want those to follow, those labels to follow"); dated history, quotes, saved check output and pictures other than the axioms map keep the old word. Built generically in the Reality Check repo ([docs/REALITY-CHECK.md](docs/REALITY-CHECK.md)).
- **Axiom 4, long threads, retired: it follows from axioms 6 and 7** (Dec 2, 2026, Brennan: "Retire it", after "All three" at 19:19). Axiom 4 was added flagged on Dec 1 to make entanglement work. Its no-sync part was derived earlier the same day (C95). Its other two parts, that meetings leave threads and that reading one end settles both, now follow from flagged axioms 6 and 7, which went in for complex values ([3.3.3.2](topics/3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md), C98, algebra in Lean). Flagged patches go from four to three; nothing comes unflagged, because entanglement now rests on axioms 6 and 7. An axiom change, logged in [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md), so it goes in the next minor release.
- **Axiom knock-out, C99** (Dec 2, 2026, Brennan: "All three"): C75's frozen particles rerun with each axiom removed in turn ([0.8](topics/0__trunk/0_8__knock-out/README.md)). The freezing needs axioms 2, 3, 6 and 7 on a grain; the patches 4 and 5 don't lift it; a shared clock frees far pairs only by screening gravity, and real or quaternion values remove the particles. Part 2 (Brennan: "Run it"): a random 3D net pins the pair at the same distance as the cubic grid, so it is not the square grid. No axiom changed.
- **Core theorem C96, one wall forces the operation, kept beside C88** (Dec 2, 2026, Brennan: "Keep both and just be clear that the [theory] doesn't end at order free. It's a nice and known slice, but it's not everything", and "Quantum mechanics relies on order mattering"). Over any numbers you can divide, if chaining two one-number elements gives another element's line, 0 does nothing and at most one element has slope 0, then the slope is 1 + k·a, and order-freeness comes out instead of going in (Lean, [6.1.1.30.1.1](topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/6_1_1_30_1_1__one-wall/README.md)). C88 is reworded: order-free is a known slice of the theory, not all of it, and the core where order matters stays as central. This landed minutes after v0.8.0 was tagged, so it is not in that snapshot; the v0.8.0 notes' line that "whether it replaces C88 is open" is answered here. A core-result change, so it goes in the next release.

## v0.8.0

Eighth release, the same day as v0.7.0 (Dec 2, 2026). A minor version because the axioms changed (Brennan: "anytime we change the axioms, we need to change the minor version"). Each change below is logged one by one, with what it fixed and what it broke, in [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/docs/AXIOM-CHANGELOG.md). Checked by its own scripts, not reviewed by anyone outside the project, and not claimed as a discovery unless proved.

![The axioms at the centre; core theorems proved in Lean around them; core results checked numerically; borrowed, open and ruled out outside](https://github.com/BrennanRPope/root-composition/raw/v0.8.0/docs/axioms/axioms_map.png)

*The axioms and the core results as they stand at this release ([docs/AXIOMS.md](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/docs/AXIOMS.md)). Green: proved in Lean. Blue: checked numerically. Orange: added by hand (borrowed). Red: tried and ruled out.*

### Headline: less taken on faith

v0.7.0 named the axioms. This release works on them: two things that were assumed are now derived, one borrowed piece that failed a real measurement is retired, the operation itself turns out to be forced rather than chosen, and every change now gets its own entry in a change log.

- **Complex numbers are no longer an axiom** (Dec 2). For a few minutes "values are complex" was a flagged axiom 6. Brennan then asked to "remove the axiom of use complex numbers because it doesn't really read like an axiom, and then put in place of that axiom the 2 things we found that would make it fall right out". So flagged axiom 6 is now *turns at a cell are multiplications by its values*, and flagged axiom 7 is *two cells combine as a product*. With axioms 1 to 3 these two pick complex values: octonions break the operation's grouping, and reals and quaternions can't hold the quarter turn energy needs (C82, page [4.4.29.32](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md), checked numerically). From complex values come the 1 + 3 dimensions and quantum's complex amplitudes. The cost: two flagged patches where there was one.
- **Axiom 4's no-sync rule is derived** (Dec 2, 18:35; Brennan: "Narrow the flag"). Axiom 4 says a meeting can leave a long thread whose two ends are one cell, and that the thread carries no trade or sync. The second part now follows from the first: any share of syncing threads stops space being 3D at large scales, and any sync strength sends signals ahead of the light cone (C95, page [3.3.3.1](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/topics/3__quantum/3_3_3__entanglement/3_3_3_1__no-sync-threads/README.md), checked numerically). Still flagged: that a meeting leaves a thread at all, and the one-cell reading.
- **The operation is forced, not just chosen** (core theorem C88, Dec 2, 14:39; Brennan: "Add it that way"). Among straight-line maps y = m·x + a, the ones where order doesn't matter are exactly a + b + k·ab, all holding −1/k fixed (Lean, page [6.1.1.30.1](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/topics/6__big-problems/6_1_1__riemann/6_1_1_30__reported-proof-method/6_1_1_30_1__level-two-dial/README.md)). Order still matters in the theory: this is the order-free slice of a bigger family that stays fully in scope (Brennan: "I'm not wanting to only study systems where order matters"). A stronger proof that drops the order-free assumption is on main (6.1.1.30.1.1, Lean); whether it replaces C88 is open.
- **Axiom 5, the log reads its last x entries, added flagged** (Dec 2, 01:05; Brennan: "Yes please add the read the last x entries as flagged axiom"). x = 1 is plain sync, x = 2 is momentum. Needed so far for frame sync to ring at light speed, for prices to reach Newton's 1/r and for particles to travel farther (C78). Not derived, so counted as borrowed; larger x is open.
- **The exponential clock and rulers retired, kept as a miss** (Dec 2, 04:28; Brennan: "Yes" to retiring it). Spun up, it rang about 15% low against GW250114 (C79), and frame sync kept fair to relabelling at every order gives general relativity's rulers and horizon with nothing added (C80). It was a borrowed piece, not an axiom; the pages built on it stay as results about the retired patch.
- **An axiom change log** (Brennan: "I feel like we do need the finer granularity of a change log"): [docs/AXIOM-CHANGELOG.md](https://github.com/BrennanRPope/root-composition/blob/v0.8.0/docs/AXIOM-CHANGELOG.md) lists every change to the axioms and core results, newest first, with why, what it fixed, what it broke and the commit.

### Results that set the bounds (kept on purpose)

- **The axioms fix no mass** (C89): a lone kept turn costs without limit, clock waves are massless, and any gap or particle width comes only from a borrowed size-holding cost (C86). Masses read as squared counts miss the muon and tau by about 5%. The slope's own size gives that cost its shape but not its strength (C87).
- **No scale and no temperature from the axioms** (C90, C91). The clock net the axioms build is the 3D XY model, with its critical point near 2.23 (C84). The only scale between one cell and the whole net is closeness to that point, set by a cost per cell the axioms don't fix, and nothing in them sets how hot the net runs: a "no shared zero" start lands 1.7% below the critical point on the cubic grid, and 12.5% below on a random 3D net (C93).
- **Quark colour, five rounds, misses kept.** The frame's three rulers can't be colour (C83); the cubic grid pins a row to two places, not three (C85); two coils bind quarks the abelian way, where three quarks don't cancel (C92); three equal coils give colour in thirds, one of each colour neutral and pulling together (C94, forced fit: the equal coils are put in by hand; no string yet, and not SU(3)).
- **Lovelock's assumptions against the axioms** (C81): which of the conditions behind Einstein's equation the axioms supply, and which are still borrowed.
- **Momentum doesn't unstick particles** (C78, test of axiom 5): a released pair's reach grows from 11 to 18 cells, and stuck pairs stay stuck.
- **Negative energy as information** (C76), and with the retired exponential clock, a record held, not destroyed (C77).

### Also new since v0.7.0

- **The Riemann hypothesis is treated as proved and borrowed** (Brennan: "I want to drop it as a goal. Treat it as proved"). The repo's earlier Riemann findings stay as standalone results, not leads. The reported proof's method is set beside the operation (6.1.1.30), and a dial to level 2 reads the operation as the pinched end of an elliptic curve (6.1.1.30.1).
- **A testing rule** (Brennan, Dec 2): compare predictions with observations refitted with our own model, not with numbers already inferred using general relativity or another theory; where that can't be done, mark the comparison as borrowed (CONTRIBUTING.md).
- **The README** rewritten as one story for the public, from y = mx + b to how to help.
- **Readings**: what published coarse-lattice work gets (4.4.29.31), the ruler check (4.4.29.30) and the spin check (4.4.29.29).

### The library and the build

- Lean library: 4,161 theorems in 207 modules (unchanged), core Lean 4 only, no `sorry`, only the three standard axioms. The new Lean proofs (C88 and its stronger form) live in their pages' own files, which CI builds.
- The tree: 473 pages, 3 W, 251 O, 203 S, 16 X; 30 pages flagged as forced fits. Claims C75 to C95 added.

## v0.7.0

Seventh release, two days after v0.6.0 (Nov 30 to Dec 2, 2026). A minor version because the axioms changed (Brennan: "anytime we change the axioms, we need to change the minor version"). Checked by its own scripts, not reviewed by anyone outside the project, and not claimed as a discovery unless proved.

![The axioms at the centre; core theorems proved in Lean around them; core results checked numerically; borrowed, open and ruled out outside](https://github.com/BrennanRPope/root-composition/raw/v0.7.0/docs/axioms/axioms_map.png)

*The axioms and the core results as they stand at this release ([docs/AXIOMS.md](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/docs/AXIOMS.md)). Green: proved in Lean. Blue: checked numerically. Orange: added by hand (borrowed). Red: tried and ruled out.*

### Headline: the axioms, named and widened

- **New words.** The project is now **Root Composition** (formerly Affine Composition Theory), and it no longer calls the theory "the law" (Brennan: "It's just a little too muddy"). **Axioms** are the starting assumptions; **core results** are the main path from them to what we observe; a core result proved in Lean is a **core theorem**. One page, [docs/AXIOMS.md](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/docs/AXIOMS.md), lists what is in and what is out, with a picture, and every new piece of work starts from it.
- **Axiom 1, the operation** a ∘ₖ b = a + b + k·ab, unchanged.
- **Axioms 2 and 3, local frames that tend to agree.** Each point carries its own clock and three rulers, there is no shared clock, and a sync pulls neighbouring frames toward the same values (Brennan: "it tends for them to be the same, not shared"; then "Make it a frame").
- **Axiom 4, long threads, flagged as a patch.** A neighbour is a thread in the log, not a place. A thread whose two ends move apart carries no trade or sync, but its two ends are one cell: reading either settles both. Without it the axioms stop at Bell's 2 (proved in Lean); with it a pair reaches exactly 2√2 and sends no message, and gravity is untouched (C71 to C73, page [3.3.3](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/topics/3__quantum/3_3_3__entanglement/README.md)). Chosen to match entanglement rather than derived, so it is counted as borrowed until it is derived.
- **The exponential clock and rulers, flagged as a patch** (C74, page [4.4.29.23](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_23__whole-jet/README.md)). Taking the rulers to compose like the clocks gives the exponential metric (Papapetrou 1954, Yilmaz 1958): the same as general relativity wherever the solar system and binary pulsars can see, but with no horizon, a black hole shadow 4.6% wider, and neutron stars about 1% redder at the surface. Listed with the core results, counted as borrowed until the Event Horizon Telescope shadows, LIGO ringdowns and echo searches, and Sgr A*'s missing surface glow test it.

### New core results

- **Space stretches as much as clocks slow** (C69, page [4.4.29.21](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_21__sync-stretch/README.md), Lean). Frames synced by the cheapest fair cost give the full stretch. With the lift's clock e^(−U), light bends 1.751″ at the Sun's edge and Mercury's orbit turns 42.98″ a century, nothing tuned.
- **The price of energy at a place is its clock rate** (C70, page [4.4.29.25](https://github.com/BrennanRPope/root-composition/blob/v0.7.0/topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md), Lean for the price theorems). Read as a market with local prices and players who check only their neighbours, one more unit of energy is worth the local clock rate, which is the measured gravitational redshift (Pound and Rebka, GPS). Local prices agree only as temperature × clock rate (Tolman), and the market's Nash state is the frame-sync state.

### Results that set the bounds (kept on purpose)

- Space doesn't curve from the operation and local clocks alone: moving points never curves space (4.4.29.20, Lean; Saint-Venant 1864). That is why the frames were widened.
- Syncing rates alone stretches cells by U², not U (4.4.29.21, Lean).
- Entanglement from a shared start stays at Bell's 2 (C71, Lean); long threads that traded like short ones would change the field around a mass by up to 31% (C73).
- Every hyperoperation rung above the exponential adds 7″ a century to Mercury, so the tower stops at exp (4.4.29.23).
- What sits where a black hole would be, under the exponential clock (4.4.29.26, forced fit): a throat at 2.72 M, nothing infinite at any place, no echoes, no surface glow, but the ringdown tone comes out about 4% below general relativity's where GW250114 allows about 2%. A rough number and a warning, not a kill; the first strong-field test the patch fails on its face.
- Many bodies against Misner's objection (4.4.29.27): bodies at rest do fall here (his test hits Yilmaz's field equations, which we don't use), and the field's negative energy is Newton's own field energy. But two and three bodies move correctly only if each body's pull is weighted by the clock rate where it sits; bare masses fail the double pulsar and action and reaction, and are ruled out.
- Negative energy as information (4.4.29.28, from Brennan's hunch on the Dec 2 call): a place drops below the vacuum only if someone holds a record of its jitter and acts on it, and the low refills from the cost of writing that record, with nothing erased. The literal reading, negative energy as information waiting to be erased, is ruled out (C76); with the exponential clock a record is held for a time that grows like e^(2M/r), with no point of no return (C77).
- The critics of emergent gravity, run against these results (4.4.29.24): the neutron and interference tests miss us (the pull here is an ordinary energy, not an entropy), but Verlinde's galaxy claims don't apply either, so dark matter is still needed. The gap is kept.

### Also new since v0.6.0 (marked O unless settled)

- **Spin ½ from a skipping-rope whirl** (4.4.29.19): a rope circling its own centre line carries real turning while nothing spins, and a held −1 can't be synced away. Twist and writhe in Lean (4.4.29.22).
- **Two kinds of force** (AXIOMS section 7, a way to sort, not a claim): exchange forces along single threads (electromagnetism, weak, strong) and crowd forces of the whole net (gravity, like pressure).
- **The hunt** (4.4.29 to 4.4.29.25): what single object gives probability, information and gravity, as a two-partner expedition log, misses kept: helices, braided ribbons, coil crowds, tangles, a held electron, quark colour, stability and decay, slack and springs, clock sync.
- **The time study** 4.4.21 to 4.4.28: memory written by links, a dial written by the log, a dial that pushes back gives no arrow, one cell of the log as a unit, looking for the log's writer (and why a hidden writer can't be quantum), random cells, collapse as a write.
- **Navier–Stokes on a granularity dial** (6.2.9 and its rounds): the graphics fluid and Navier–Stokes as one system, what a coarse view drops sets its arrow of time, in 3D the flow stretches what a coarse view drops, and how far the graphics fluid refines smoothly toward Navier–Stokes. The theory's particles go on the same dial (6.2.9.3): a coarse view keeps every particle's turn count exactly and drops only close pairs, but with sync alone a lone pair more than about 12 cells apart never meets, so the finest net freezes (C75, a bound).
- **Penrose's spin networks** from angles to distances (4.5.5), and why only one complex dial (4.5.5.1: one time and three space directions).
- **Calculus**: the jet solver for differential equations (7.2.9), derivative rungs under a boost (4.1.4), 39 Stewart textbook examples side by side (7.2.10: helps 15, same 14, doesn't help 10), and a teachers' note (draft).
- **The growth dial**: exponential growth as one turn of the dial (1.2.5), and real growth curves on it (1.2.6).
- **For reviewers**: a core claims table (docs/claims.csv, opens in Excel; CLAIMS.md) with evidence, novelty and an importance score; forced fits flagged on the tree and the claims; a coverage map of which pieces the worked examples exercise; Brennan's hunches in docs/INTUITIONS.md; GitHub Discussions for ideas and a Challenge-a-claim form.

### The library and the build

- Lean library: 4,161 theorems in 207 modules (from 3,985 in 184), core Lean 4 only, no `sorry`, only the three standard axioms.
- The tree: 453 pages, 3 W, 234 O, 200 S, 16 X; 24 pages flagged as forced fits.

## v0.6.0

Sixth release, the same day as v0.5.0 (Nov 30, 2026). A notation release: Brennan asked for the y = mx + b letters "all through the repo", with a version bump ("I feel like this is really important"). No existing proof changed; one Lean module was added. Checked by its own scripts, not reviewed by anyone outside the project, and not claimed as a discovery unless proved.

### Headline: the law in the letters of y = mx + b

- **One page for the letters** (topics/0__trunk/0_7__slope-intercept/, 0.7-S), told as the journey: stack two lines; find the law inside (the element a is the line with **slope m = 1 + k·a**, the lift, and **intercept b = a**, so "an element is its own intercept"); the dial as a line m = k·b + 1 in the (b, m) plane, whose slope is k and whose b-intercept is the wall −1/k; when order matters (the gap (m₁ − 1)b₂ − (m₂ − 1)b₁, which for two dials is b₁b₂(k₁ − k₂)); the polar view; and three root kinds of angle. 36 checks (sympy and numpy), two figures, and the misses kept.
- **The polar view.** Brennan: "we should also show this in whatever the polar equivalent of it is". Write the slope as a radius and an angle: stacking multiplies radii and adds angles, logs turn the law into plain adding on the identity's side of the wall, and the wall is the polar origin. With a second dial s = ε², the angle is circular (s < 0), a plain slope (s = 0) or hyperbolic, relativity's rapidity (s > 0). All classical (Clifford 1873, Yaglom 1968); the page does not claim these are the only coordinate systems, and links the polar coordinates page (2.3.1), which had reached the same split from the plane law.
- **Where the letters strain**, listed on the page and in NAMING-COLLISIONS: b is also the law's second element (write m_b, b_b); m is also a mass and a running index; "order matters" is true across dials and for matrices, never inside one dial; the plane law needs a third letter (x ↦ (m·x + b)/(c·x + 1), projective, not affine); tensors join slopes but the joint intercept is A ⊗ I + I ⊗ B + k·A ⊗ B; the polar view needs m ≠ 0. The higher rungs and shape dials have no y = mx + b reading.
- **Lean**: `lean-library/FusedAlgebra/Foundations/Lean_0_7__SlopeIntercept.lean`, 25 theorems: lines y = m·x + b as a structure with fields `m` and `b`, their composition (associative, with identity), the law as composition of `lawMap k a = ⟨1 + k·a, a⟩`, the dial line, the order gap and its two-dial form, the wall as common fixed point, the plane law as a map with a third coefficient, and the size and slope rules of the second dial. The old identifiers (`circK`, `circK_lift`) keep their names; the base file's header points to the new module.
- **Through the repo**: the README's three ways to read the slope (rectilinear, polar, hyperbolic); NAMES.md and NAMING-COLLISIONS rows for m and b; a notation rule in CONTRIBUTING.md and CLAUDE.md; the letters added at the lift's first definition on the operations catalog, the affine names page, the levels page, polar coordinates, hypersphere, Cayley–Klein, quantum to classical, forces as curvature and the Q# functors pages.
- **Gallery entry 9**: °F = 9/5·°C + 32 is the law at k = 1/40, wall −40, the one temperature both scales agree on (41 of 41 end-to-end checks).

### The README

- A subtitle, ***A map of maps***, and Brennan's line under it: *"This work is all about changing perspective in a way that is repeatable and consistent and deterministic."* A short section, "Where this sits in mathematics", places the law in Lie theory (the ax + b group and its point stabilizers), formal group laws and ring theory, Inönü–Wigner contraction and the Cayley–Klein geometries, Klein's Erlangen program and category theory, with sources, and says the new part is the organization. The intro says plainly what it claims: the moves are deterministic and associative, every move off the wall can be undone so a chain keeps its whole path, the pieces are known math, and what is new is laying them out on one map.

### Also new since v0.5.0

- The law at more levels (topics/0__trunk/0_4_4__operation-at-levels/, 0.4.4-O): matrices (the wall grows into a surface, and a matrix dial keeps only its rank), the number-system ladder up to the sedenions, the half turn from 2×2 or quaternion values, tensors that join by the law but never entangle, the dial as a signature, and the 1 → 2 step where s = 1/c².

### The library and the build

- Lean library: 3,985 theorems in 184 modules (from 3,960), core Lean 4 only, no `sorry`, only the three standard axioms.
- The tree: 384 pages, 175 O, 193 S, 16 X.

## v0.5.0

Fifth release, one day after v0.4.0 (Nov 29 to Nov 30, 2026). An organizational release: Brennan asked for a minor version bump to go with it ("when we have an organizational change we probably should bump the version"). No proof changed. Checked by its own scripts, not reviewed by anyone outside the project, and not claimed as a discovery unless proved.

### Headline: the repo as a tree

Brennan asked for "something like a Dewey Decimal System ... a simple string of letters, numbers, and decimals", with the pages as "leaves on a tree": the law as the trunk, "here's the branch it's coming off of ... and then here's how far we've explored down this way".

- **Codes** (docs/TREE.md): every page has a permanent code, `main branch . branch line . page`, with rounds and follow-ups going deeper (`6.1.1.2` is Riemann round 3). Branch 0 is the trunk, the law itself; 1 dials, 2 shapes, 3 quantum, 4 gravity, spacetime and time, 5 fields and matter, 6 big open problems, 7 pure-math branches, 8 applied fields, 9 tools, maps and reviews. Numbers are never reused; a new page takes the next free number.
- **Status marks replace DRAFT.** W working, O open (saved with a named gap), S solid (settled), X dead end kept (a bound of the law, kept because it is instructive). The first marks: 174 O, 192 S, 16 X. They were sorted once from the old labels (DRAFT became O, finished or unlabeled became S, closed negative results became X); a page's mark moves as the work does.
- **Registry and check**: docs/TREE.tsv lists every page (code, mark, folder, title, other branches it touches), and `tools/tree.py` (standard library only, run in CI) checks that every code is well formed and used once, that its parent exists, that every coded folder is registered and named after its code, and that each page's header agrees with the registry.
- **Folders carry the codes**, with underscores for dots and a double underscore before a short name: `topics/3__quantum/3_3_1__born-from-operation/`. Each page opens with a tree line under its title, for example `Tree 3.3.1-O · open · 3 Quantum › 3.3 Born rule and probability`. Every folder keeps its README.md, so GitHub still shows the page when the folder opens. Dots appear only in text.
- **Lean files carry the codes** too, as `Lean_<code>__<Name>.lean` (`Lean_3_1__WhyI.lean`, `Lean_0_1__Base.lean`), so a downloaded file still says where it sits and what it is. The Mathlib side (lean-library-mathlib, and topic files that import Mathlib) keeps Mathlib-style names. The library is unchanged: 3,960 theorems.
- **INDEX.md is now the tree**: one section per branch, one table per branch line, rounds indented under their page.
- **The README now opens with y = mx + b**, read as a move you make on a number: two moves compose to another of the same kind and the order matters, lines sharing a centre commute, and their intercepts combine by a ∘ₖ b = a + b + k·ab with the slope 1 + k·a as the lift. Known geometry (affine maps and homotheties), with a picture (docs/y-mx-b.svg, drawn by docs/y_mx_b_figure.py).
- **Old paths still run**: `tools/run_checks.py` maps working-folder paths from before the move onto the new folders.

### Also new since v0.4.0 (marked O unless settled)

- Where the law appeared before this repo (topics/0__trunk/0_6__operation-history/), as a journey: Pascal and Fermat (1654), ring theory's circle operation (1940s), Tsallis (1988), quantum gravity's deformed addition (1990s), and a lead in the Gołąb–Schinzel equation and Popa groups.
- Does the whole Born rule fall out of the law? (topics/3__quantum/3_3_1__born-from-operation/): partly; one assumption is left open.
- The law mapped onto a vortex crowd, with Bell at the heart (topics/1__dials/1_9__vortex-temperature/), written as the journey.
- Known math put through the law as end-to-end tests (topics/0__trunk/0_5__known-math-gallery/), and the fluid lens and fluid substrate pages.

## v0.4.0

Fourth release, one day after v0.3.0 (Nov 28 to Nov 29, 2026). Checked by its own scripts, not reviewed by anyone outside the project, and not claimed as a discovery unless proved. From this release on, **DRAFT** marks a page that is still being worked on or holds an open lead; pages whose result is settled, closed leads included, are published without it and listed under "Finished explorations" in [INDEX.md](INDEX.md).

### Headline: the law reaches every useful shape (DRAFT)

- One system of knobs (topics/2__shapes/2_2_1__shape-knobs/): five topological knobs (rungs, holes, twists, gluing twist, cell attaching), combined by a + b + k·ab, plus the geometry dials, reach the useful shapes; Q⁵, K3 and exotic spheres were left outside.
- The law reaches the ones the knobs missed (topics/2__shapes/2_2_3__operation-reaches-shapes/): with k read as the degree of the equation that cuts a shape out, −1 composed n + 2 times at k = d gives its Euler number (all 64 shapes with n, d up to 8), and dimension and degree fix Q⁵'s twist list and K3's −E8 ⊕ −E8 ⊕ 3H grid.
- The law forces all four knobs (topics/2__shapes/2_2_2__operation-forces-knobs/): several equations are divided differences of the same law power (330 shapes; K3 = 24 three ways), cone pinches fill the holes knob between whole counts, Hirzebruch's χ_y gives K3's signature with the plane law, and commuting Adams steps limit the number systems to four. Every useful shape on the list is reached.
- Along the way: a dial from the sphere to the doughnut (topics/2__shapes/2_2_6__sphere-to-torus-dial/), where the Euler number moves smoothly from 2 to 0 and composes by the law, and the 120-cell as the unwrapped form of Poincaré's dodecahedral space (topics/2__shapes/2_2_4__shape-dials/ section 8), now compiled in the Mathlib map.

### Also new since v0.3.0 (all DRAFT unless settled)

- One equation for the time helix (topics/4__gravity/4_4__time-study/4_4_2__one-equation/), with six follow-up rounds and a summary, and a corrected Born page: any step that mixes the readings forces the square.
- Where gravity's weakness could come from (topics/4__gravity/4_4__time-study/4_4_1__g-weakness/): the forces meet, what could fix the strong coupling at the Planck scale, whether spacetime's dimension near Planck could (it pins hypercharge, never the strong force; d = 4.021 would work, with no known mechanism), and the last door. No derivation of G yet.
- Navier–Stokes as crossing flat flows, rounds 6 to 10 (topics/6__big-problems/6_2_4__ns-two-planes/), ending with Miller's proved blow-up as the far end of a map (section 18).
- The spinning river, rounds 35 to 40 (topics/4__gravity/4_2_4__gravity-from-theory/4_2_4_4__spinning-river/), ending with horizons that move.
- Naming pass: [NAMES.md](docs/NAMES.md), a credit glossary built around the affine dial names (homothety k, determinant dial d, ℓp exponent p, cubic form C); a +⁽ˢ⁾ b replaces B_s; figures relabeled.
- Known vs new: the running tally [KNOWN-VS-NEW.md](docs/KNOWN-VS-NEW.md) now has 149 items (79 known, 33 yours, 37 unsure), with the time study's rows and its Nov 28 lit check, and row Y7, the q → 1 slope of Bradley's q-MZVs, proved. It now counts toward the 1.0 known-vs-new rule.
- The bridge paper's Part 1.1, the rotation test, and twelve more time-study folders (probability to edge-pieces). The unimodular fit is not in this release; its pages point to the supernova data it used, on the data teams' own GitHub releases.
- Also: the q-deformation dial on words that start with 2, 1; new-force sections 16 and 17; spin-i-tie rounds 18 to 21 and a summary of rounds 13 to 17; three-body section 9, where an orbit's word does not fix its mean index; the Riemann chain operator; and the Nov 29 dial audit and dial map.

### The library and the build

- The shared Lean 4 library grew from 3,957 theorems to 3,960 in 183 modules. Still core Lean only, no `sorry`, only Lean's three standard axioms.
- The Mathlib map grew to 17 modules and 77 theorems with Cell120.lean.
- The repo is reorganized: the topics are now grouped into six folders (framework, shapes, physics, big problems, branches, reviews), and the extra top-level pages moved to docs/. Old folder addresses changed, and the 26 relative links that were broken now work.
- Ready for open-source contributors: the repo stands on its own (links to private pages now open copies inside the repo), the README opens by presenting the project as a standard toolkit for tricks people already use, leads are listed only when they clear five boxes (the full list is in [docs/LEADS.md](docs/LEADS.md)), a lens section collects nine settled results with their originators credited, an honest credits section names every originator and tool, and setup and contributor files are added (docs/SETUP.md, CONTRIBUTING.md, CODE_OF_CONDUCT.md, docs/GOVERNANCE.md, issue templates). A newcomer test on a fresh clone then found three Riemann checks still requiring the old DRAFT label, a research data file SETUP didn't say how to build, and a pass-count guard that missed some summary lines; all are fixed, with a few stale or contradictory docs.
- Per-push CI now runs only the Lean builds and the 18 framework checks; the research checks and slow runs are started by hand.

## v0.3.0

Third release, one day after v0.2.0 (Nov 27 to Nov 28, 2026). As before, almost everything new is marked **DRAFT**: checked by its own scripts and by CI, not reviewed by anyone outside the project, and not claimed as a discovery unless proved.

### Headline: what time could be (topics/4__gravity/4_4__time-study/, DRAFT)

- One shared time axis survives a passing gravitational wave, provided each place's winding rate may change in time: a four-leaf pattern of faster and slower winding then carries the wave's whole tidal pull, and a rate fixed in time fails.
- Read as a composition chain (each point a function that passes its output to the next), the law gives the time axis's tilt, the arrow of time and the speed limit (tilt/). From the rate pattern, the wave's direction and c alone, the twist comes out as exactly i × the rate pattern, with no field equations (twist/). The four-leaf shape follows with one input added, "balanced for every observer", which is what Einstein's vacuum equation says for a wave (shape/).
- Everything here matches general relativity; there is no new prediction yet, and the parts marked ours have not yet been checked against the published literature. 35 checks across the four folders, all run in CI.

### Also new since v0.2.0 (all DRAFT)

- Unimodular gravity as the one place in gravity where the why-i derivation of i goes through unchanged (topics/3__quantum/3_1__why-i/3_1_11__unimodular/; the physics is known, the reading is ours), and the why-i paper widened to a small bridge toward gravity (topics/3__quantum/3_1__why-i/3_1_10__bridge-paper/).
- The quantum–gravity bridges as one study (topics/4__gravity/4_5_1__bridges-study/), with its three candidate bridges run and four follow-ups, ending with the clock slowdown and the helix as the real and imaginary parts of one composition.
- The spinning river, rounds 23 to 34 (topics/4__gravity/4_2_4__gravity-from-theory/4_2_4_4__spinning-river/), now 152 checks; the spin-i-tie study and its sub-studies (topics/3__quantum/3_2__spin-i-tie/); Navier–Stokes as crossing flat flows, rounds 1 to 5, ending in a blow-up hunt that finds no blow-up in real flow (topics/6__big-problems/6_2_4__ns-two-planes/); every force as curvature (topics/4__gravity/4_2_5__forces-as-curvature/); Riemann studies on the cusp tail, the cusp size and the k dial (topics/6__big-problems/6_1_1__riemann/); new-ties rounds 14 to 22; torsion as the law's order gap (topics/1__dials/1_6_3__torsion-dial/); and the physics bridges survey (topics/4__gravity/4_5_2__physics-bridges/).
- A naming review (topics/9__reviews/9_4_2__naming-review/) and a running known-vs-yours tally, [KNOWN-VS-NEW.md](docs/KNOWN-VS-NEW.md): 65 known, 31 yours, 31 unsure.
- The Klein-bottle blow-up check is closed and kept as a one-time record, out of the automatic checks.

### The library and the build

- The shared Lean 4 library grew from 3,875 theorems in 181 modules to 3,957 in 183. Still core Lean only, no `sorry`, only Lean's three standard axioms.
- Per-push CI now runs the Lean builds and the quick, unit-test-style checks in three parallel jobs; the slow numeric runs moved to a separate workflow started by hand.

## v0.2.0

Second release, two days after v0.1.0 (Nov 25 to Nov 27, 2026). Most of what is new here is marked **DRAFT**: a first write-up, checked by its own scripts and by CI, but not reviewed by anyone outside the project. Nothing in this release is claimed as a discovery unless it is proved, and even the proved results below are unreviewed.

### Headline: shared-centre fractals (topics/1__dials/1_1_5__new-ties/, DRAFT)

- When several maps share a centre, the size (dimension) of the fractal they build solves one closed equation. On the line, Bárány and Verma (arXiv:2507.05835, 2025) already proved this formula for almost every choice of parameters; that part is theirs. The plane version, and exact sizes for whole families of specific examples on the line and in the plane, are ours.
- Proved here: the size is exactly min(d, D*) for an explicit dense family with any pattern of class sizes; any accidental collision drops the size below D*, with a concrete break; and on the collision surface, under three stated conditions, the size of a break is exactly min(1, s_F) (resting on Hochman 2014).
- Rounds 10 to 13 attack the original break: no second collision for whole ranges of bad pairs covering 72.7% of the windows (computer-assisted, exact), and for every bad pair with a ≤ 10⁶. The original break's exact size is still open; the write-up explains why this route cannot finish it.
- 58 Lean theorems in the library (Topics.Lean_1_1_5__NewTies, Topics.Lean_1_1_5__NewTies11) and 178 numeric checks, all run in CI.

### The library and the build

- The shared Lean 4 library grew from 3,003 theorems in 119 modules to 3,875 theorems in 181 modules. It is still core Lean only, with no `sorry` and only Lean's three standard axioms.
- A Mathlib version of the library, built in CI, plus a Mathlib map (sixteen modules, 71 theorems) linking our results to Mathlib's.
- CI now also compiles every topic's own Lean file and runs every topic's numeric checks (every `checks*.py` plus 80 other scripts) against their saved output.

### Names

- The project now has two layers: Fused Hyperoperation Algebra (the algebra: a ∘ₖ b = a + b + k·ab, the plane law, the hyperoperation rungs) and Affine Composition Theory (the theory built on it). Mult-add is now called the circle operation, its name in ring theory. The repository and citation keep the algebra's name until the 1.0 name question is settled.

### New write-ups (89 new topic folders, almost all DRAFT)

- Mathematics: the union-find and order dials, decrement paths, the q-deformation dial, the Riemann studies, Lee–Yang on the ℓp ball (partly proved), the Tate curve drafted for Mathlib, hypersphere and division algebras, hat primes, and dial surveys across shapes, ratios and odds.
- Physics bridges, all DRAFT and none claimed as new physics: the spinning river (rebuilding general relativity's slow-orbit field from three rules plus the field's own energy; it matches the known 2PN results, and no prior-art check has been done), the new-force study, the Conley and Conley–Zehnder indices on a three-body return map, Newton's G, three-body orders, the Klein-bottle flow, quantum-to-classical, and others.
- [INDEX.md](INDEX.md) lists every page with its status; [IN-PROGRESS.md](docs/IN-PROGRESS.md) logs what changed and when.

## v0.1.0

First public release of Fused Hyperoperation Algebra.

- The mult-add framework (a + b + k·ab) and the one-picture idea behind it.
- A shared Lean 4 library of 3,003 theorems in 119 modules, core Lean only, no `sorry`, standard axioms only.
- Lens results for general relativity and electromagnetism: where mult-add sits in gravity, and how light sets the dial q = −1/c². No new predictions are claimed.
- Licenses: Apache 2.0 for code (LICENSE), CC BY 4.0 for write-ups, figures and generated data (LICENSE-docs).
