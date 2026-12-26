# Root Composition: the math library

**Tree [9.1.1-S](../docs/TREE.md)** · solid · 9 Tools, maps, reviews › 9.1 Lean library and Mathlib

**What this is.** The mathematics of the project in Lean, all built on one base, the operation a ∘ₖ b = a + b + k·ab, so
each new proof starts from the same foundation. It is a package of its own: it builds alone, needs nothing outside core
Lean (no Mathlib), and knows nothing of physics. The physics built on it is the repo's second package,
[Causal Composition](../lean-causal-composition/README.md), which imports this one and never the reverse. Which file is on
which side, and why, is in [docs/MATH-AND-PHYSICS.md](../docs/MATH-AND-PHYSICS.md).

**Status:** every module compiles with core Lean 4.37.0-rc1, no theorem uses `sorry` or the axiom of choice, and every one
uses only Lean's standard axioms. `Check.lean` verifies this on every build. The list of theorems is
[THEOREMS.md](THEOREMS.md); the live count is at the top of [ASSUMPTIONS.md](../ASSUMPTIONS.md), which CI regenerates.

The module root is `FusedAlgebra`, the library's first name.

## Build

```
bash build.sh       # needs Lean 4.37.0-rc1 (`lean` and `lake`) on PATH
```

To install that Lean version, see [docs/SETUP.md](../docs/SETUP.md).

`build.sh` runs `lake build` (settings in `lakefile.toml`), which compiles
into `build/` only the files that changed since the last build and the files
that import them, in the order their imports set (a build with nothing changed
takes seconds). Then it runs `Check.lean` every time. The checks are written once, in
`LibraryChecks.lean`, and the physics package uses the same ones. The build fails if a
theorem uses `sorry` or a non-standard axiom, if anything outside this library and core Lean is
reached, or if a file under `FusedAlgebra/` is not imported by `FusedAlgebra.lean`. It writes the full
list to `build/theorems.tsv` (a copy is `theorems.tsv` here).
`python3 tools/theorem_lists.py`, run from the repo root, copies both packages' lists over and turns them into `THEOREMS.md`.

`lake test` runs the unit tests in `FusedAlgebraTest/`: worked values of the definitions, one file per library file
([docs/TESTS.md](../docs/TESTS.md)).

To use the library in a new proof of mathematics, put the file under `FusedAlgebra/Topics/`,
start it with `import FusedAlgebra.Lean_0_1__Base` and `open CircleOp`, add an
import line for it to `FusedAlgebra.lean` (the one list of the library's files),
and run `bash build.sh`. A proof about nature goes in the physics package instead; if a file lands in the wrong one,
`python3 tools/sides.py --move` puts it right.

## Layout

Foundation (imported by the topics):

- `FusedAlgebra/Lean_0_1__Base.lean`: the circle operation a ◯ b = a + b + ab on any commutative
  semiring (so Nat, Int and Rat at once): the lift 1 + (a ◯ b) = (1+a)(1+b),
  commutative, associative, identity 0, the wall −1, the circle operation
  a + b + k·ab with its lift, scaling, flip and wall, the circle power and
  weighted power, list folds with the corner expansion, the inverse
  −u/(1+u) and circle-operation subtraction on fields, and a few power laws.
- `FusedAlgebra/Lean_0_2_1__Rungs.lean`: the fused ladder on Nat (shifted add, the circle operation ∘₁ (called mult-add before 1.0),
  fused exponent, fused tetration, fused pentation), each rung as the rung
  below iterated, the laws that hold at rung 3 and fail at rung 4.
- `FusedAlgebra/Lean_0_1_2__Cube.lean`: the layers of the circle-operation cube (Pascal),
  absorption, factorial.
- `FusedAlgebra/Lean_9_4_1__Deprecated.lean`: built after every topic, it keeps each pre-1.0 name
  (`MultAdd.multAdd`, `wAdd`, `MAFound.MARing`, ...) as a deprecated alias of its 1.0
  name (`CircleOp.circ`, `circK`, `CircFound.CircRing`, ...) for one minor release.
  The aliases have no source range, so `Check.lean` does not count them.

Topics (each imports the foundation). The table and the notes under it record where the first files came from; they are a
history, not a list of every module, and the physics rows are in the [physics package's README](../lean-causal-composition/README.md):

| Module | From | Note |
|---|---|---|
| `Topics/Lean_0_3_3__ClosingRate` | fused-constants/lean/ClosingRate.lean | |
| `Topics/Lean_8_4_5__Consensus` | consensus/lean/ConsensusFused.lean | one step updated for Lean 4.37 |
| `Topics/Lean_0_3_1__E` | e/EFromMultAdd.lean | |
| `Topics/Lean_8_4_1__Finance` | econ-forecasting/lean/FinanceMultAdd.lean | |
| `Topics/Lean_0_2_2__FractionalRungs` | fractional-rungs/lean/FractionalRungs.lean | first compile, three proofs fixed |
| `Topics/Lean_0_3_3__FusedConstants` | fused-constants/lean/FusedConstants.lean | |
| `Topics/Lean_0_3_6__Infinities` | infinities/lean/Infinities.lean | |
| `Topics/Lean_7_5_4__InformationTheory` | information-theory/lean/InfoFused.lean | |
| `Topics/Lean_0_4_1__Landscape` | landscape/lean/LandscapeMap.lean | first compile, no fixes needed |
| `Topics/Lean_0_2_3__RungShape` | rung-shape/lean/RungShape.lean | first compile, no fixes needed |
| `Topics/Lean_7_4_2__Elliptic` | elliptic/lean/EllipticLead.lean | first compile, no fixes needed |
| `Topics/Lean_7_4_2__EllipticS3` | elliptic/lean/EllipticS3.lean | first compile, one step fixed |
| `Topics/Lean_0_4_2__NumberPlane` | simple-laws/lean/NumberPlane.lean | |
| `Topics/Lean_0_4_2__GeometryTrig` | simple-laws/lean/GeometryTrig.lean | |
| `Topics/Lean_9_2_4__Patterns` | patterns/lean/Patterns.lean | first compiled here; three steps fixed |
| `Topics/Lean_9_2_4__EllipticCounting` | patterns/lean/EllipticCounting.lean | first compiled here; fixes listed below |
| `Topics/Fermat/Lean_6_5_1__Fermat4` | fermat/lean/Fermat4.lean | |
| `Topics/Fermat/Lean_6_5_1__Fermat3` | fermat/lean/Fermat3.lean | |
| `Topics/Fermat/Lean_6_5_1__FreyPieces` | fermat/lean/FreyPieces.lean | |
| `Topics/Fermat/Lean_6_5_1__FermatRoute` | fermat/lean/FermatRoute.lean | imports the three above |
| `Topics/Fermat/Lean_6_5_3__CounterexampleMap` | fermat-counterexample-map/lean/CounterexampleMap.lean | first compiled here; one proof reworked |
| `Foundations/Lean_0_1_1__CircleRing` | axioms/lean/Axioms/MultAddRing.lean | standalone; does not import Base |
| `Foundations/Lean_0_1_1__Independence` | axioms/lean/Axioms/Independence.lean | standalone |
| `Foundations/Lean_0_1_1__FusedPeano` | axioms/lean/Axioms/FusedPeano.lean | standalone |
| `Foundations/Lean_0_4_3__RungOneSemiring` | written here (semiring-audit) | 32 theorems: rung 1, a + b + 1, is a commutative semiring on any commutative semiring, one unified proof of what five topic files proved separately |
| `Foundations/Lean_0_4_3__RungOneLineage` | written here (semiring-audit) | 10 theorems tying the five earlier rung-one proofs to the unified one; pre-1.0 names kept as lineage in its header |
| `Topics/Lean_0_3_2__Pi` | pi/lean/PiFromMultAdd.lean | |
| `Topics/Lean_7_2_1__Calculus` | calculus/lean/FusedCalculus.lean | |
| `Topics/Lean_7_1_1__AbstractAlgebra` | abstract-algebra/lean/AbstractAlgebra.lean | |
| `Topics/Lean_7_2_8__Statistics` | statistics/lean/Statistics.lean | |
| `Topics/Lean_6_2_3__NSContinuum` | ns-continuum/lean/NSContinuum.lean | first compiled here |
| `Topics/Lean_0_1_7__JetFields` | jet-fields/lean/JetFields.lean | |
| `Topics/Lean_0_1_6__OsgoodInverse` | osgood-inverse/lean/OsgoodInverse.lean | first compiled here |
| `Topics/Lean_7_1_2__LinearAlgebra` | linear-algebra/lean/LinearAlgebra.lean | first compiled here |
| `Topics/Lean_7_1_2__DialSweep` | linear-algebra/lean/DialSweep.lean | first compiled here |
| `Topics/QAcross/Lean_7_4_4__QDial` | q-across/lean/QDial.lean | first compiled here |
| `Topics/QAcross/Lean_7_4_4__Knots` | q-across/lean/Knots.lean | first compiled here; class name fixed |
| `Topics/QAcross/Lean_7_4_4__Partitions` | q-across/lean/Partitions.lean | first compiled here |
| `Topics/QAcross/Lean_7_4_4__QCounting` | q-across/lean/QCounting.lean | first compiled here; class name fixed |
| `Topics/Lean_5_4_1__SolitonsRungs` | solitons-rungs/lean/SolitonsRungs.lean | first compiled here |
| `Topics/Lean_6_6__PvsNP` | p-vs-np (written here) | 20 theorems; first try |
| `Topics/Lean_5_2_3__LeeYang` | lee-yang/lean/LeeYang.lean | |
| `Topics/Lean_5_2_3__LeeYangCluster` | lee-yang/lean/LeeYangCluster.lean | |
| `Topics/Lean_5_2_3__LeeYangSpill` | lee-yang/lean/LeeYangSpill.lean | |
| `Topics/Lean_2_2_7__ShapeDirections` | shape-directions/lean/ShapeDirections.lean | first compiled here |
| `Topics/Lean_7_1_6__LogicSets` | logic-sets/lean/LogicSets.lean |  |
| `Topics/Lean_7_1_5__CategoryTheory` | category-theory/lean/CategoryTheory.lean |  |
| `Topics/Lean_7_5_1__Combinatorics` | combinatorics/lean/Combinatorics.lean |  |
| `Topics/Lean_7_1_3__GroupsLie` | groups-lie/lean/GroupsLie.lean | 2 twins removed |
| `Topics/Lean_7_1_4__Clifford` | clifford/lean/Clifford.lean | first compile, Nov 25; imports GroupsLie |
| `Topics/Lean_7_5_2__GraphTheory` | graph-theory/lean/GraphTheory.lean | 4 twins removed |
| `Topics/Lean_7_2_7__MeasureProbability` | measure-probability/lean/MeasureProbability.lean |  |
| `Topics/Lean_7_2_2__ComplexAnalysis` | complex-analysis/lean/ComplexAnalysis.lean |  |
| `Topics/Lean_7_2_3__FunctionalAnalysis` | functional-analysis/lean/FunctionalAnalysis.lean |  |
| `Topics/Lean_7_2_4__DiffGeometry` | differential-geometry/lean/DiffGeometry.lean | 1 twin removed |
| `Topics/Lean_7_3_2__KnotTheory` | knot-theory/lean/KnotTheory.lean | 1 twin removed |
| `Topics/Lean_7_2_6__Dynamics` | dynamical-systems/lean/Dynamics.lean | 1 twin removed |
| `Topics/Lean_7_5_5__InformationFull` | information-theory-full/lean/InformationFull.lean | 2 twins removed |
| `Topics/Lean_7_2_5__Numerical` | numerical-analysis/lean/Numerical.lean |  |
| `Topics/Lean_7_5_3__GameTheory` | game-theory/lean/GameTheory.lean | 1 twin removed |
| `Topics/Lean_5_2_5__DiamondLattice` | diamond-lattice/lean/DiamondLattice.lean | |
| `Topics/Lean_5_2_4__DialPointProcesses` | dial-point-processes/lean/DialPointProcesses.lean | |
| `Topics/Lean_2_2_7__SeveralWaves` | shape-directions/lean/SeveralWaves.lean | first compiled here |
| `Topics/Lean_2_2_7__RuleBreakers` | shape-directions/lean/RuleBreakers.lean | first compiled here; recursion limit raised |
| `Topics/Lean_1_4_5__FractionalPowerset` | fractional-powerset/lean/FractionalPowerset.lean | first compiled here, unchanged |
| `Topics/Lean_1_4_6__PowersetDials` | fractional-powerset-dials/lean/PowersetDials.lean | 48 theorems: per-element dials, merging, the half, complement, known sets |
| `Topics/Lean_1_1_4__DialSurvey` | dial-survey/lean/DialSurvey.lean | first compile, Nov 25: k on per-element dials, odds, necklaces |
| `Topics/Lean_1_2_4__SizeDialResidual` | size-dial-residual/lean/SizeDialResidual.lean | 18 theorems, first compile Nov 25: the size weight as a twist, the weighted merge gap, sharp weights commute, distinct-times-doubled and alternating doubling, two sign dials |
| `Topics/Lean_1_1_4_1__DialWall` | dial-survey/wall/DialWall.lean | first compile, Nov 25: necklace exponents behind the wall at Re s = 0, k = ±1 special, the k = −1/2 cancellation |
| `Topics/Lean_1_5_3__FractalBoxes` | fractal-boxes/lean/FractalBoxes.lean | 15 theorems, first compile Nov 25: signed corner layers of a half box (Newton's C(½,k)), two halves join to a stick, Cantor codes one to one in any base, no linear-size rule is a half of 2^d |
| `Topics/Lean_1_5_4__FractalDials` | fractal-dials/lean/FractalDials.lean | 14 theorems, first compile Nov 25: five half-dimension sets certified exactly, Moran's equation as the circle-operation identity, the uneven set is non-lattice (no Minkowski wobble), weights are the dial t, joining keeps shapes self-similar, gasket touches where dust never does, the power set fits no shape class |
| `Topics/Lean_1_2_3__RepetitionDial` | repetition-dial/lean/RepetitionDial.lean | 22 theorems, first compile Nov 25: 1/k cells per element, at most m copies at k = 1/m, coefficients polynomial in k, k read off average copies, negative counts between the k = 1/m values |
| `Topics/Lean_1_5_2__ZoomDial` | zoom-dial/lean/ZoomDial.lean | 10 theorems, first compile Nov 25: zoom weight is a twist, zooms compose, words of depth n weigh x(s)ⁿ, the word series, dimension at the wall x(d) = 1 (Moran), half boxes hit the wall |
| `Topics/Lean_1_6_1__OrderDial` | order-dial/lean/OrderDial.lean | 33 theorems, first compile Nov 25: the circle operation as composition of maps sharing the wall, stretch-and-shift composition, the order gap a·d − b·c, commuting iff shared centre, compounding corner, mutation algebras, quantum plane counts, anticommuting forces no repeats, no functor half power set |
| `Topics/Lean_3_1_5__EIPi` | why-i/e-i-pi/lean/EIPi.lean | 17 theorems, first compile Nov 25: the lift 1 + k(a ∘ₖ b) = (1 + ka)(1 + kb) for two and three steps, a dial is a direction (k(a ∘ₖ b) = ka ∘₁ kb), a discrete Euler on the Gaussian integers (q = −1 + i lifts to i, four copies lift to 1), local tomography as the circle operation of parameter counts: true for complex counts, false for real and quaternionic |
| `Topics/Lean_2_2_8__ShapeDependencies` | shape-dependencies/lean/ShapeDependencies.lean | 21 theorems, first compile Nov 25: every law is addition plus a dialed corner, zoom keeps the sign of the discriminant k² − 4d, turning by i maps (k, d) to (ik, −d) and flips that sign, two-wall laws merge to the border law, the nodal cubic composes by the circle operation and the cuspidal cubic by addition |
| `Topics/Lean_0_1_2__BooleanLattice` | boolean-lattice/lean/BooleanLattice.lean | 9 theorems, first compile Nov 25: a chain of circle operations is a sum over the non-empty corners of the n-cube, the dial weights a rank-m corner by k^(m−1), k = −1 is inclusion–exclusion |
| `Topics/Lean_1_4_3__CornerWeights` | corner-weights/lean/CornerWeights.lean | 12 theorems, first compile Nov 25: the cube's corners are the principal minors of one matrix, det(I + tM); Cauchy minors give pair weights only, with no three-body term; Lucas weights from a 2×2 dial; KdV pair factor as velocity subtraction |
| `Topics/Lean_9_3_3__FreshLook` | closed-leads-fresh-look/lean/FreshLook.lean | 4 theorems, first compile Nov 26 (DRAFT topic): the phase-average step for tunnelling, the mean resistance law is ∘₂, the norm of the Edwards-parameter-0 law is multiplicative, and pair-product corner weights for equal off-diagonals only at c = 0, 1, −2 |
| `Topics/Lean_6_3__YangMillsGap` | yang-mills-gap/lean/YangMillsGap.lean | 10 theorems, first compile Nov 26 (DRAFT topic): completing the square for 1 + kx + dx², no wall in the circle class (Δ < 0), the abelian plaquette is order-free while non-abelian links leave k²(AB − BA), the parity dial and two ratio checks; `lift_order_gap` expands the products by hand before `grind`, which does not normalize non-commutative products; `wAdd` updated to `circK` |
| `Topics/Lean_0_2_1__HyperLadder` | hyperoperation-ladder (written in the library) | 80 theorems, first compile Nov 26 (DRAFT topic): rung n is Goodstein's H_n read through x ↦ 1 + x, uniqueness, Knuth arrows, and every law at every rung: commutative/associative ⟺ rung 1 or 2, identity ⟺ rung 2, distributivity over the rung below exactly (giant rungs by remainders mod 7); the height ladder B_s for any flow; the dial k rescaling. |
| `Topics/Lean_6_1_1__Riemann` | riemann/lean/Riemann.lean | 10 theorems, first compile Nov 26 (DRAFT topic): the prime cube fold lifts to the Euler product, boson cube times fermion cube, the step identity's kernel side and the heat step, reciprocal roots of the local factor, no integer root on the elliptic side |
| `Topics/Lean_6_1_1_1__RiemannElliptic` | riemann/elliptic-object/lean/EllipticObject.lean | 10 theorems and 1 definition, first compile Nov 26 (DRAFT topic): pairing degree-1 factors never reaches the elliptic side, the Cayley map without division, the pair factor on d = 1, Dickson traces and Li's term |
| `Topics/Lean_6_1_1_2__RiemannRound3` | riemann/round3/lean/RiemannRound3.lean | 10 theorems, first compile Nov 26 (DRAFT topic, no proof changed; namespace set to `CircleOp.RiemannRound3`): the fused pair and its discriminant, a conjugate pair as a real fused point, the heat flow moving one pair's discriminant along a straight line, the ring averages adding v² or (turned by i) subtracting w², one barrier with a random phase, and pointwise steps keeping every zero |
| `Topics/Lean_6_1_1_3__RiemannRound4` | riemann/round4/lean/RiemannRound4.lean | 12 theorems, first compile Nov 26 (DRAFT topic, no proof changed; namespace set to `CircleOp.RiemannRound4`): a lone pair's local fused discriminant and Laguerre expression, the Laguerre ladder under the flow, the exact rate of the local fused discriminant at an extremum (sin a steady state), the barrier-chain letters (order gap, Euler factor as centre), the link dial's split, and the hypernatural log as a Laguerre dial |
| `Topics/Lean_6_1_1_4__RiemannRound5` | riemann/round5/lean/RiemannRound5.lean | 10 theorems, first compile Nov 26 (DRAFT topic, no proof changed; namespace set to `CircleOp.RiemannRound5`): the trace log turning × into the circle operation and undoing each prime factor, the homothety and height bends meeting only at k = 0 and k = −1, two small q-multinomials and the necklace step behind the order-dial identity, a boost keeping x·p and an i-turned speed keeping its size, and Laguerre's expression detecting a non-real pair (h* = 1 − 1/N_eff for two real zeros) |
| `Topics/Lean_1_3_2__EllipticModulus` | elliptic-modulus/lean/EllipticModulus.lean | 11 theorems, first compile Nov 26 (DRAFT topic): the Wick turn flips κ = 1 − 2m, the slope chart's log quartic, a conic law's quartic is a perfect square, the fingerprint R = 6/5 − (9/10)ε/κ² and its normal-form inverse, heights scale the fingerprint, the slope numerator and its sum-of-squares monotonicity, the pendulum's κ = cos(swing), theta folds three inputs by the circle operation (one proof changed to unfold `circ`) |
| `Topics/Lean_9_4_1__Conventions` | names-review/lean/Conventions.lean | 7 theorems, first compile Nov 25: the weight-to-probability sign flip, both ring-theory circle conventions on the dial, (weights compose by k, probabilities by −k) and related notation facts; recommendations only, nothing renamed |
| `Topics/Lean_9_4_1__PathNames` | names-review/lean/PathNames.lean | 5 theorems, first compile Nov 25: facts behind the "path theory" naming-collision notes; nothing renamed |
| `Topics/Lean_6_2_2__NavierStokes` | ns-rungs/lean/FusedRungs.lean (Burgers, shell model) | |
| `Topics/Lean_8_4_3__Rulecraft` | rulecraft/lean/RulecraftFused.lean | first compile, one step fixed |
| `Topics/Toric/Lean_2_1_1__ToricCharts` | tesseract/ToricCharts.lean | |
| `Topics/Toric/Lean_2_1_1__ProjectivePlane` | tesseract/ProjectivePlane.lean | |
| `Topics/Topology/Lean_7_3_1__CubeProofs` | topology/lean/CubeProofs.lean | |
| `Topics/Topology/Lean_7_3_1__KummerWilson` | topology/lean/KummerWilson.lean | |
| `Topics/Topology/Lean_7_3_1__HopfInvariantOne` | topology/lean/HopfInvariantOne.lean | keeps its own circle operation on truncated series |

Infinities, InformationTheory and FractionalRungs were re-copied from their
finished files on Nov 25 (only InfoFused had changed: two proofs, now matched).
Landscape (27 theorems) and RungShape (17, updated version) were added later that day; both
compiled on the first try. Elliptic (22) followed and also compiled
unchanged; none of it needs mathlib. EllipticS3 (17, the 3-sphere section)
compiled after one call to Rat.le_total was given its type. Thermodynamics
(68) compiled unchanged, and so did the three simple-laws files (67).
The four Fermat files (172 theorems by the check's count, including 24
`@[simp]` and `@[ext]` lemmas on the Eisenstein integers that a plain
search for `theorem` misses) and three foundation files from the axioms
folder (123) compiled unchanged; only their `#print axioms` lines were
dropped, since `Check.lean` covers that. The axioms folder's `Rederive.lean`
and its own check stay in that folder: they import the whole library.
Pi (45 theorems), Calculus (29) and AbstractAlgebra (62 by the check's count)
compiled unchanged too.
Statistics (98 theorems) compiled unchanged as well.
NSContinuum (18) had never been compiled; it built on the first try with no
changes beyond its header note.
JetFields (46) compiled unchanged. OsgoodInverse (53) and LinearAlgebra (51) had
never been compiled either; both built on the first try with no changes beyond
their header notes. NSContinuum, JetFields and OsgoodInverse come after the
Topology modules in the build because NSContinuum imports CubeProofs (the
build has followed the imports by itself since Dec 18, 2026); a clean build
from scratch (`rm -rf build && bash build.sh`) passes.
EntropyNoise came with 47 theorems. Six stated exactly what a library theorem
already states, so they were removed and a comment names the library theorem in
each place: tsallis_two_is_union, weights_compose and linear_entropy_parallel
(InfoFused.gini_simpson), tsallis_weight (InfoFused.tsallis), carnot_weight
(ThermoFused.carnot_series) and decimation (QuantumNoise.bit_flip). The other
41 compiled unchanged.
DialSweep (28) had never been compiled; it built on the first try with no changes
beyond its header note, and none of its theorems is a twin of a library theorem.
The four q-across files (QDial 16, Knots 19, Partitions 13, QCounting 13) had never
been compiled. QDial and Partitions built unchanged. Knots and QCounting each needed
one fix: `[CommRing R]` became `[Lean.Grind.CommRing R]`, core Lean's ring class.
No statement changed and none is an exact twin; QDial's parity_xor and failure_or
give the same truth tables as StatFused.xor_table and or_table but over Int, and
their docstrings say so. Partitions' theorems are finite checks (to q^30 or p(50)),
as its header says.
SolitonsRungs (26) had never been compiled; it built on the first try with no
changes and has no twins. Relativity came with 34 theorems; four stated exactly
what a library theorem already states and were removed, with a comment naming the
library theorem: lift_num (ThermoFused.lens_den), lift_den (ThermoFused.lens_num),
light_absorbs (ThermoFused.vel_wall_pos) and circ_wall (CircleOp.neg_one_absorbs).
The other 30 compiled unchanged. Relativity builds right after Thermodynamics.
LeeYang (39) compiled unchanged after Relativity; none of its theorems is an
exact twin of a library theorem.
TwistedBoosts (32 theorems, 36 by the check's count with its two @[ext] lemma
pairs) had never been compiled. One proof step changed, no statement: in
sphere_no_wall, two `Rat.le_total 0 x` calls became `(Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0)`.
LeeYangCluster (10) compiled unchanged after LeeYang. It has no exact twins; its
ring-general `circK_units` is kept beside the Int-only Landscape.units_num.
GravityProbeB (16) had never been compiled; it compiled unchanged after
TwistedBoosts, every `grind` step closing, with no exact twins.
LeeYangSpill (10) compiled unchanged after LeeYangCluster; its Int helper
`sq_nonneg'` stays local like the others under Small leftovers.
The first three chemistry subjects go under Topics/Chemistry. All compiled as
sent. ChemPeriodic (12) is unchanged. Five theorems were exact twins of Base
and were removed with a comment naming the Base theorem: in ChemQuantum,
cisd_is_weight_zero (circK_weight_zero), exact_is_weight_one (circK_one),
n_fragments (slope_of_circ_power_equal_power_of_slope) and fragments_assoc (mpow_add); in ChemConservation,
fugacity_mul (pw_add). That leaves ChemQuantum 8 and ChemConservation 10.
Patterns (32) had never been compiled and builds right after EarlyScience. Three
proof steps changed, no statement: step_is_law splits the pair before `grind`, and
the two parity proofs take their split from `omega` because `Int.emod_add_ediv` and
`Int.emod_two_eq_zero_or_one` are not in core Lean 4.37. No exact twins.
ShapeDirections (36) had never been compiled; it compiled unchanged with no exact
twins. Its Int star_def and weight_is_units sit beside the general circ_def and
LeeYangCluster.circK_units.
BinaryPulsar (10) compiled unchanged after GravityProbeB, with no exact twins.
The 14-branch pass added 14 modules (513 theorems as sent), built after the Fermat
modules so that their imports (Statistics, InformationTheory, the QAcross files) come
first. All compiled as sent. Twins were found by comparing every new theorem's
elaborated statement with every library theorem's, so a match is the same statement
up to variable names. Twelve exact twins were removed, each with a comment naming the
theorem that stays: GroupsLie scale_disc and shift_disc (ShapeDirections), GraphTheory
parallel_rel, or_line, union_circ and series_fails, DiffGeometry halfplane_dilation,
KnotTheory qnum_at_one, Dynamics chain_circ, InformationFull joint_mass and
shannon_engine, and GameTheory hedge_expert (a twin of kelly_many in the same file).
Numerical keeps circ_bound, the same statement as ComplexAnalysis.corner_bound,
because a later proof there uses it and the file does not import ComplexAnalysis; its
Rat helpers sq_nonneg_rat and pow_nonneg_rat stay local as under Small leftovers.
Chemistry subjects 4 to 6 compiled as sent. ChemBonding (23) is unchanged. ChemStoichiometry
lost yield_lift (StatFused.de_morgan) and any_heavy (loss_n in the same file), leaving 15;
ChemGas lost mayer_list (ThermoFused.fermion_lift), leaving 12.
Chemistry subjects 7 to 9 compiled as sent. ChemGibbs (11) and ChemEquilibrium (11) are
unchanged. ChemRates lost first_order_compose (ThermoFused.ratio_series), qlog_zero
(ThermoFused.partition_square) and qlog_two (InformationFull.qlog_neg_one), leaving 8.
DiamondLattice (48) and DialPointProcesses (40) compiled unchanged after GameTheory, with no
exact twins; DialPointProcesses keeps its Rat helper sq_nonneg' local.
SeveralWaves (23) had never been compiled; it compiled unchanged, the four `rule4` checks
included, with no exact twins.
RuleBreakers (14) had never been compiled and builds after SeveralWaves. Its seven symbolic
`grind` proofs on the expanded rule4 hit Lean's default recursion limit, so the file sets
`maxRecDepth 100000`; no proof step or statement changed otherwise. No exact twins.
Later, paw_obeys was widened by its author from one weight to four (rule4 x y 1 z 1 w = 0);
it compiles with the same setting.
Chemistry subjects 10 to 13 compiled with no proof changes; ten theorems were exact twins.
ChemElectro lost ratio_series and bv_one_sided (InfoFused.campbell) and stage_losses
(ChemStoichiometry.loss_two), leaving 9. ChemAcids lost chained_K (InfoFused.campbell) and
indep_groups (ChemStoichiometry.loss_two), leaving 7. ChemOrganic lost hammett_compose
(InfoFused.campbell) and route_losses (ChemStoichiometry.loss_two), leaving 9. ChemBiochem
lost exclusive_loewe (InfoFused.shannon_weight), proofreading (InfoFused.campbell) and
bliss_fraction (ChemStoichiometry.loss_two), leaving 8.
Biology, eleven files with 164 theorems, compiled with no proof changes and builds after
RuleBreakers; MolecularBiology also imports LeeYang. 36 theorems were exact twins and are
removed with a comment naming the survivor, leaving 128. Every file restated the ✳
definition as star_def, so the copy in MolecularBiology stays and the other ten go. The rest
mostly restate Metabolism.limitation_pow (the "or" power), ChemQuantum.fragments_circ,
CellBiology.bliss_or and MolecularBiology.mwc_R. Development keeps pow_mul', a twin of
Dynamics.pow_mul_R, because its later proofs use it and it does not import Dynamics.
FractionalPowerset (11) was written without a toolchain and compiled unchanged, with no
imports and no exact twins; it builds after the biology files.
GeneralRelativity (28) imports only Base and builds last. Written and compiled in the same
pass: the dial's boosts close on −q·rotation, PPN fractions for dial-only theories, the river
facts (deficits are circle inverses, horizon at the wall, β = γ = 1 remainders, Friedmann as
Newton, Gravity Probe B's factor), and the b = −a/2 step behind G = R − ½Rg.
CounterexampleMap (24 theorems) was written without a toolchain and builds after
FermatRoute. One proof changed: germain_residues used decide on a nested bounded ∀, which
core Lean cannot decide, so it now checks the same table as a Bool over List.range 11 and
reads it back; the statement is unchanged. No exact twins. The theorem count lists 28
names for it, because the four fields of its DeepArrows structure (wiles, ribet, mazur,
dim_eq_genus) are Props. They are named hypotheses, not proofs: flt_of_deep_arrows proves
Fermat's Last Theorem only from them.
EllipticCounting (19) had never been compiled and builds after Patterns. Proof fixes:
lucas_shift_one's step case gives grind the two recurrence steps, lucas_eds_unit uses
CircleOp.one_pow', and disc needed a `;` after its `let b8` line, because the next line's
leading minus was read as part of b8. One statement was false as written and was corrected
to match its own docstring: order_five_point's last conjunct had w3 * (w3 * w3 * w3), which
is W3⁴ and evaluates to −2; it now has w3 * w3 * w3 (W3³), and the conjunct is 0 as claimed.

## Dial names in prose and in code

The notes now use affine-geometry names for the dials (see `topics/0__trunk/0_1_4__affine-names/`).
The Lean names stay as they are; this table maps one to the other. The notes use no κ for a dial;
in the code, `κ` keeps its existing local meanings (the k dial in `Behaviour`, e² = κ in `CliffordW`).

| Prose name (old name) | Symbol | In the Lean code |
|---|---|---|
| trace dial (k dial) | k | `k` in `circK k a b` (notation `a ◯[k] b`; prose a ∘ₖ b; `wAdd` before 1.0) |
| determinant dial (plane dial) | d; the curvature is read as −Δ/4 = d − k²/4, with Δ = k² − 4d | `d` |
| ℓp dial (roundness dial) | p | not in the library yet |
| cubic-form dial (shape dial) | C | not in the library yet |
| odds (per-element dial) | t; the chance t/(1 + t) is a reading | `t`, `s` in `PowersetDials`, `DialSurvey` |
| similarity ratio (zoom dial) | r; the dimension D is a reading | `ZoomDial` (`zoom_is_twist`; zooms multiply by `OrderedFieldFacts.mul_pow`) |
| growth degree (size dial), a setting | β | `SizeDialResidual` works with the weight w = 2^(−β) |
| holonomy (twist), a reading | ω | `TwistedBoosts`; the order gap a·e − b·c is `order_gap` in `OrderDial` |

Some Lean names say "twist" where the prose now says trace dial (`weight_is_twist`, `zoom_is_twist`, `twisted_half`):
there a weight w acts as the trace dial k = w. They stay as they are.

## What was merged

The 19 source files held 449 theorems that compile. About 100 of them were
the same few laws proved again in each file (the circle-operation lift, commutative,
associative and identity laws, the circle operation with dial k, powers, the inverse, the
cube layers, `pw`, a few power helpers). Each of those now exists once, in
Base, Rungs or Cube. Where a topic gave a law a real-world name (Fisher's
rule, the MOND inverse, the union rule), the name stays as a one-line reading
of the base law.

## Not in the library

- `tesseract/TesseractCoords.lean` (14 theorems) imports mathlib, which this
  environment cannot download. It has never been compiled. Porting it to core
  Lean means replacing `Finset` sums and products.
- `proof-engine/lean/FusedPictures.sketch.lean` is a design sketch of the
  geometric proof engine. By design it imports the library, not the other way.
- Pages whose results exist only as Python checks: actuarial,
  navier-stokes (simulations), primes, toric (point counts),
  photosynthesis-twists, fractional-rungs `symbolic_proofs.py` (42 sympy
  identities, 10 of them also proved here), and the loose scripts
  `photosynthesis_calc.py`, `ssh_chain_checks.py`, `anomaly_checks.py`.

## Small leftovers

A few number-type helpers stay in their topic because they are about one
type only: `sq_nonneg'` (Rat in Finance, Int in Rulecraft), the Rat and Int
binomial sums in E and Topology, `FusedConstants.circ_eq_product_of_slopes_sub_one` (the rung-2 case of
its general hyperoperation), and the topology `layer_pos`.
