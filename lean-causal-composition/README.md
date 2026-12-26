# Causal Composition: the physics library

**What this is.** The physics of the project in Lean: quantum theory, gravity and time, fields and matter, and the chemistry
and biology pages, each proved from the operation of [Root Composition](../lean-library/README.md), the math library. In
this repo "Causal Composition" always means this physics, built on Root Composition. (Some papers on the foundations of
quantum theory use the words "causal composition" for joining processes in a given causal order; that is a different thing,
see [NAMING-COLLISIONS.md](../docs/NAMING-COLLISIONS.md).)

It is a second Lean package in the same repo. It imports the math library; the math library never imports it. What the
physics assumes about nature, on top of the mathematics, is in Part II of [AXIOMS.md](../docs/AXIOMS.md). Which file is on
which side, and why, is in [docs/MATH-AND-PHYSICS.md](../docs/MATH-AND-PHYSICS.md).

**Status:** every module compiles with core Lean 4.37.0-rc1 (no Mathlib), no theorem uses `sorry` or the axiom of choice, and
every one uses only Lean's standard axioms. `Check.lean` verifies this on every build. The list of theorems is
[THEOREMS.md](THEOREMS.md).

## Build

```
bash build.sh       # builds the math library first, then this one; needs Lean 4.37.0-rc1 (`lean` and `lake`) on PATH
```

`build.sh` works as the [math library's](../lean-library/README.md#build) does and runs the same checks, except the ones about
the proof language itself, which live with the language in the math library. It also lists any theorem here whose statement
repeats one of the math library's.

`lake test` runs the unit tests in `CausalCompositionTest/`: worked values of the definitions, one file per library file
([docs/TESTS.md](../docs/TESTS.md)).

To add a proof about nature, put the file under `CausalComposition/Topics/`, import what it needs from `FusedAlgebra` and
`CausalComposition`, add an import line for it to `CausalComposition.lean` (the one list of this library's files), and run
`bash build.sh`. If a file lands in the wrong package, `python3 tools/sides.py --move` puts it right.

## What else is here

- `RootCompositionRealityCheck.lean`: the project's answers to [Reality Check](../docs/REALITY-CHECK.md), for the mathematics
  and the physics together. It sits here because it reads both.

## Where the first files came from

A history, not a list of every module. Notes on how each one was first compiled are in the
[math library's README](../lean-library/README.md#layout), written when the two were one library (until Dec 25, 2026).

| Module | From | Note |
|---|---|---|
| `Topics/Lean_5_5_3__DarkSector` | dark-sector/DarkSector.lean | |
| `Topics/Lean_8_5_2__DataCenter` | datacenter-energy/lean/DataCenterFused.lean | |
| `Topics/Lean_5_2_1__Thermodynamics` | thermodynamics/lean/ThermoFused.lean | first compile, no fixes needed |
| `Topics/Lean_0_4_2__EarlyScience` | simple-laws/lean/EarlyScience.lean | |
| `Topics/Lean_4_2_4_2__JetRiver` | gravity-from-theory/jet-river/lean/JetRiver.lean | 6 theorems, first compile Nov 26 (DRAFT topic): the river cell's second layer Q = 2ab + b² for the gradient diag(a, b, b), its vanishing when 2a = −b (the vacuum case), the Friedmann layer 3H², and Q along a line X + tY; `MultAdd` names updated to `CircleOp` |
| `Topics/Lean_4_2_4_4__SpinningRiver` | gravity-from-theory/spinning-river/lean/SpinningRiver.lean | 13 theorems, first compile Nov 26 (DRAFT topic): the cell map's shear squares to zero, cell maps compose by adding shears, the shear keeps volume, Kerr's circular-orbit period cleared of roots; round 7 adds the area law, the light-speed rim, the t–φ block and the horizon rate; rounds 8–11 add the complex distance, the conjugate product, the shifted ray's norm, velocity addition of clock rates and the strut's push (using `grind` for Mathlib's `ring`) |
| `Topics/Lean_3_5_2__EntropyNoise` | entropy-noise/lean/EntropyNoise.lean | 6 twins removed |
| `Topics/Lean_4_1_1__Relativity` | relativity/lean/Relativity.lean | 4 twins removed |
| `Topics/Lean_4_1_2__TwistedBoosts` | twisted-boosts/lean/TwistedBoosts.lean | first compiled here; one step fixed |
| `Topics/Lean_4_1_2__GravityProbeB` | twisted-boosts/gpb/lean/GravityProbeB.lean | first compiled here |
| `Topics/Lean_4_1_2__BinaryPulsar` | twisted-boosts/pulsar/lean/BinaryPulsar.lean | first compiled here |
| `Topics/Chemistry/Lean_8_1_1__ChemQuantum` | chemistry/01-quantum/lean/ChemQuantum.lean | 4 twins removed |
| `Topics/Chemistry/Lean_8_1_2__ChemConservation` | chemistry/02-conservation/lean/ChemConservation.lean | 1 twin removed |
| `Topics/Chemistry/Lean_8_1_3__ChemPeriodic` | chemistry/03-periodic/lean/ChemPeriodic.lean | |
| `Topics/Chemistry/Lean_8_1_4__ChemBonding` | chemistry/04-bonding/lean/ChemBonding.lean | |
| `Topics/Chemistry/Lean_8_1_5__ChemStoichiometry` | chemistry/05-stoichiometry/lean/ChemStoichiometry.lean | 2 twins removed |
| `Topics/Chemistry/Lean_8_1_6__ChemGas` | chemistry/06-gas-laws/lean/ChemGas.lean | 1 twin removed |
| `Topics/Chemistry/Lean_8_1_7__ChemGibbs` | chemistry/07-gibbs/lean/ChemGibbs.lean | |
| `Topics/Chemistry/Lean_8_1_8__ChemEquilibrium` | chemistry/08-equilibrium/lean/ChemEquilibrium.lean | |
| `Topics/Chemistry/Lean_8_1_9__ChemRates` | chemistry/09-rates/lean/ChemRates.lean | 3 twins removed |
| `Topics/Chemistry/Lean_8_1_10__ChemElectro` | chemistry/10-electrochemistry/lean/ChemElectro.lean | 3 twins removed |
| `Topics/Chemistry/Lean_8_1_11__ChemAcids` | chemistry/11-acids-bases/lean/ChemAcids.lean | 2 twins removed |
| `Topics/Chemistry/Lean_8_1_12__ChemOrganic` | chemistry/12-organic/lean/ChemOrganic.lean | 2 twins removed |
| `Topics/Chemistry/Lean_8_1_13__ChemBiochem` | chemistry/13-biochemistry/lean/ChemBiochem.lean | 3 twins removed |
| `Topics/Biology/Lean_8_2_1__MolecularBiology` | biology/01-molecular/lean/MolecularBiology.lean | no twins |
| `Topics/Biology/Lean_8_2_2__Metabolism` | biology/02-metabolism/lean/Metabolism.lean | 3 twins removed |
| `Topics/Biology/Lean_8_2_3__CellBiology` | biology/03-cell/lean/CellBiology.lean | 2 twins removed |
| `Topics/Biology/Lean_8_2_4__Genetics` | biology/04-genetics/lean/Genetics.lean | 3 twins removed |
| `Topics/Biology/Lean_8_2_5__Development` | biology/05-development/lean/Development.lean | 3 twins removed, 1 kept |
| `Topics/Biology/Lean_8_2_6__Physiology` | biology/06-physiology/lean/Physiology.lean | 5 twins removed |
| `Topics/Biology/Lean_8_2_7__NeuroScience` | biology/07-neuroscience/lean/NeuroScience.lean | 4 twins removed |
| `Topics/Biology/Lean_8_2_8__Evolution` | biology/08-evolution/lean/Evolution.lean | 8 twins removed |
| `Topics/Biology/Lean_8_2_9__Population` | biology/09-population/lean/Population.lean | 7 twins removed |
| `Topics/Biology/Lean_8_2_10__Ecology` | biology/10-ecology/lean/Ecology.lean | 3 twins removed |
| `Topics/Biology/Lean_8_2_11__Behaviour` | biology/11-behaviour/lean/Behaviour.lean | 6 twins removed |
| `Topics/Lean_5_5_2__DialPotential` | dial-potential/lean/DialPotential.lean | 24 theorems, first compile Nov 25: dial flip and rescaling, even and power-law potentials, the mirror well, exponential fixed point, Coleman-Weinberg and Veltman checks, conformal γ = 5/7 |
| `Topics/Lean_3_1__WhyI` | why-i/lean/WhyI.lean | 21 theorems, first compile Nov 25: the twist (order gap) is antisymmetric and equals (k − k₂)·a·b between two dials, dial-k elements on the line λ = 1 + k·s, the quarter turn J squares to −1 and turns the dot product into the area form, a mirror flips J to −J, symmetric matrices have antisymmetric commutators, weighted-circle chains multiply as ∏(1 + k·aⱼ), a path's accumulated twist is its shoelace area |
| `Topics/Lean_3_1_2__Checkerboard` | why-i/checkerboard/lean/Checkerboard.lean | 4 theorems, first compile Nov 25 (one type annotation fixed): on non-commuting 2×2 integer matrices 1 + k(x ∘ₖ y) = (1 + kx)(1 + ky), three steps expand into the 7 ordered sub-chains, the swap and a diagonal move do not commute, checkerboard path counts match the Feynman–Hibbs formula at N = 5 |
| `Topics/Lean_3_1_3__CheckerboardPotential` | why-i/checkerboard-potential/lean/CheckerboardPotential.lean | 3 theorems, first compile Nov 25: a scalar potential commutes with every turn element so each tick factors, and summing k^|S|∏v over every subset of ticks gives ∏(1 + k·vⱼ) |
| `Topics/Lean_3_1_5_1_1__BeyondOneLoop` | why-i/e-i-pi/asymptotic-safety/beyond-one-loop/lean/BeyondOneLoop.lean | 9 theorems, first compile Nov 25 (no changes): plane-law flows are generated by 1 + kx + dx² with opposite exponents at the two walls, the Litim λ = 0 exponents 1/2 and 11/23 differ by 1/46, the large-N flow is two decoupled circle-operation flows, the one extra term in the perturbative Λ/G flow, the Gaussian point's stability matrix squares to 4 |
| `Topics/Lean_4_1_3__Precession` | precession/lean/Precession.lean | 23 theorems, first compile Nov 25 (DRAFT topic): swap = turn for the circle operation on quaternions, Rodrigues, gyroscope torque at 90°, Larmor keeps length and tilt, spinning-BTZ drag speeds stack by multiplying temperature ratios |
| `Topics/Lean_2_1_3__Hypersphere` | hypersphere/lean/Hypersphere.lean | 33 theorems, first compile Nov 26 (DRAFT topic): quaternion units, Fock's map, Kepler's tilt, n² states, orbit = gyroscope for the electric case, Dirac's defect, PPN coefficients, the exact split of 1 − 6M/r, the double copy's 2 + 2²; Rat evaluations moved from `decide` to `unfold; grind`, names updated to 1.0 |
| `Topics/Lean_3_4_2__QuantumAction` | quantum-action/lean/QuantumAction.lean | 18 theorems + 2 ext lemmas, first compile Nov 26 (DRAFT topic): phase-space moves (Heisenberg group), swap costs the parallelogram area, closed loops give enclosed area, one boost dial for Fermat/Newton/Einstein, the k part as a change of ruler, 2D Regge deficits; `mul_one` and `one_mul` needed a closing `grind` |
| `Topics/Lean_4_5_4__HoloGluing` | holographic-entropy-cube/lean/HoloGluing.lean | 11 theorems, first compile Nov 26 (DRAFT topic): Ptolemy's relation, the shadow numerator, the AdS₃ gluing law with denominators cleared, complements multiply under ∘₋₁, odds glue by ∘₁, the height-flow identity, conformal factors cancel, the monogamy step on Rat; names updated to 1.0 |
| `Topics/Lean_4_5_4__HoloGluingField` | holographic-entropy-cube/lean/HoloGluingField.lean | 3 theorems, first compile Nov 26 (DRAFT topic): the shadow lemma, the gluing law and the flip to ∘₁ with division on any field; `gluing` splits the divisions into inverses before `grind` |
| `Topics/Lean_4_5_4__FuzzyFrame` | holographic-entropy-cube/lean/FuzzyFrame.lean | 5 theorems, first compile Nov 26 (DRAFT topic): the finite facts of the fuzzy-cut monogamy proof (orthogonal odd frame, the copy-4 flip, nonnegative moments up to exponent 3, pinned terminals); `moments_nonneg` by `decide +kernel` |
| `Topics/Lean_3_4_2_1__CutIndependence` | quantum-action/cut-independence/lean/CutIndependence.lean | 14 theorems, first compile Nov 26 (DRAFT topic): the swap rule's q exponents agree for either bracketing, the symmetry respects the swap rule exactly when p = q, Cassini's identity for the dial sequence, quantum dimensions and vertex weights at [2] = 1 and [2] = 0, the step matrix closing (M³ = −1, M² = −1), and 4 − k² = (2 − k)(2 + k) |
| `Topics/Lean_5_1_2__ForceReach` | force-reach/lean/ForceReach.lean (6 of 8; the file is stated against Mathlib) | 6 theorems, first compile Nov 26 (DRAFT topic): Δ as the squared spread, drift removal (m² = Δ/4), double root iff Δ = 0, Raychaudhuri as the operation, the k = 0 curvature reading, Yukawa's effective dimension; `rung_mass` and `yukawa_reduced` need Mathlib and are left out |
| `Topics/Lean_5_1_2_1__FluxTubeDial` | force-reach/flux-tube-dial/lean/FluxTubeDial.lean (8 of 9; the file is stated against Mathlib) | 8 theorems, first compile Nov 26 (DRAFT topic): the effective dimension from the field's exponent, Maxwell (s = 2) keeps D and a flux tube (s = 1) gives 1, the confinement threshold s = D/(D − 1) and its 3/2 in three dimensions, the Pagels–Tomboulis power δ = 1/4 lands on 3/2 and the map δ ↦ (2 + 4δ)/(1 + 4δ), confinement below the threshold; `gilbert_s1` needs Mathlib and is left out |
| `Topics/Lean_3_5_3__Tunnelling` | tunnelling/lean/Tunnelling.lean | 10 theorems, first compile Nov 26 (DRAFT topic, no changes): the mean law at curvature K is ∘ with k = −2K, the piling-up lemma, the pair identity, the paths on the sphere, the direct path wins on the hyperbolic side, and the uniqueness of the continuum mean and log laws; the rewind adds the exact ∘ₖ rewind identity and the second rung's k = ±6 for barrier and mixer |
| `Topics/Lean_5_1_2_2__NewForce` | force-reach/new-force/lean/NewForce.lean (all 14; the file is stated against Mathlib) | 14 theorems, first compile Nov 26 (DRAFT topic): the rung tower sums to coth and its far Yukawa term, the MOND dual exponent and Hölder pair, the SU(3) and SU(2) asymptotic-freedom flavour bounds, the closed direction's split (vector 4 and scalar 3 times the tensor, like charges cancel), Klein's strength α = 4/R², one circle's scalar at 1/3 and γ = 1/(n + 1) |
| `Topics/Lean_4_2_1__GeneralRelativity` | general-relativity/lean/GeneralRelativity.lean | first compiled here; one false statement (infall_light) corrected before merge |
| `Topics/Lean_4_2_2__GRBridges` | gr-bridges/lean/GRBridges.lean | 22 theorems: Clifford boosts, sandwich the circle operation for matrix weights, Schur factor, Raychaudhuri area terms, river constraint, Brans-Dicke; first compile, one witness fixed |
| `Topics/Lean_4_6_1__WarpWormhole` | warp-bubble/lean/WarpWormhole.lean | 6 theorems, first compile Nov 26 (DRAFT topic): warp-bubble energy as a cross term, shear term, river light, the wormhole cross-ratio split and cocycle, gluing as the union rule; two pre-1.0 names fixed |
| `Topics/Lean_5_1_1__Electromagnetism` | electromagnetism/lean/Electromagnetism.lean | 41 theorems, first compile Nov 25: the wave equation sets the dial d = −1/c², light-cone parts of E and B scale by D and 1/D, D² − 1 composes by the circle operation, invariants and null fields, unit phases as a ✳ ā = 0, plaquettes and discrete Stokes, Born–Infeld cap |
| `Topics/Lean_3_5_1__QuantumNoise` | quantum-noise/QuantumNoise.lean | |
