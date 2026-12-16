# Does space curve from the axioms alone?

**Tree [4.4.29.20-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 1, 2026, 21:05: "So the curvature I, I really need to know if the curvature falls out of the law or not." Earlier the same evening, on the net as springs: gravity "requires stretchiness".

**Result. No: curvature does not fall out of the axioms as they stand.** Space can only curve if lengths in it change in a way that can't be undone by sliding points around, and nothing in the axioms does that. The clocks (axioms 2 and 3) touch only time. The net's slack and springs (4.4.29.16) move points, and moving points never curves space: that is a theorem from 1864 (Saint-Venant), checked here on three very different ways of moving the net and proved in Lean. So the axioms give light half the bend it is measured to have, and Mercury a third of its turn (exact light paths and orbits, not formulas). **One added rule, picked to give γ = 1 (see Forced fit), gives both in full: a cell whose clock runs slow is stretched by the same factor** (rate × length = 1). Then light bends 1.751″ at the Sun's edge (measured 1.7512 ± 0.0016″) and Mercury turns 42.98″ per century. That rule is a choice made to hit those numbers, so it is a **forced fit**, and it is not added to the axioms without Brennan's yes. It earns its keep only through what else it says: a black hole's shadow 4.6% wider than general relativity's, which the Event Horizon Telescope does not yet rule out, and no horizon at all.

**Since then (Dec 1, 22:05).** Brennan widened axiom 2 so that each point's clock is a whole frame, a clock and three rulers synced as one piece ("Make it a frame"). Then the stretch is derived, not added: frame sync gives γ = 1 with nothing tuned, and with the lift's clock rate e^(−U) Mercury turns in full ([4.4.29.21](../4_4_29_21__sync-stretch/README.md)). This page's "no" still stands for the axioms as they were, and the rule here is no longer needed for light or Mercury. Its exact form past first order, which is where its shadow and no-horizon predictions come from, stays a forced fit.

![Moving points leaves space flat; the ruler test; light bending and Mercury for the axioms as they stand, the one added rule, and general relativity; the shadow sizes](figures/sc1_space_curve.png)

## The question, in pictures

Curved space has one plain test, panel 2: draw two circles around the mass, one a little outside the other, and lay a ruler across the gap between them. In flat space the ruler reads exactly the gap the circumferences imply (the difference of the circumferences, over 2π). Near a mass, general relativity says the ruler reads more: there is extra room between the circles that the circles themselves don't show. That extra room is curvature, and light passing through it bends twice as much as it would from slow clocks alone. Mercury's orbit feels it too.

So the question is whether anything in the axioms makes that extra room.

## What the checks found (one-time run, saved)

| Test | Rule-it-out (written first) | Found | Verdict |
|---|---|---|---|
| S1: can moving the net's points curve space? | If any displacement leaves curvature, space curves from the net alone | Slack drawn in by a knot, a twist, a random wobble: curvature at most 6e−15 (rounding), against 8e−2 for the stretch general relativity needs, which falls off as 1/r³ (tidal) | **Flat, every time** |
| S2: exact light paths and orbits | The axioms as they stand must give the full values for curvature to fall out | Clocks only: 0.876″ (half) and 14.33″ per century (a third). One added rule: 1.751″ and 42.98″ | **Doesn't fall out**; one rule fixes both |
| S3: what the added rule says beyond | If it only matched the two numbers, it would explain nothing new | Shadow edge 5.44 against GR's 5.20 (in GM/c²): 4.6% wider. No horizon. Second-order bending 4π(M/b)² against GR's 3.75π(M/b)², a gap of 0.7 micro-arcseconds at the Sun's edge | Three new predictions, one testable soon |

The full printout is [checks_output.txt](checks_output.txt). Light paths and orbits are found by integrating the geodesics directly to 40 digits (mpmath), not by the textbook PPN formulas, and GR is run through the same code as a control: it lands on 4M/b and 6πM/a(1 − e²) to five digits.

## Why moving points can't curve space

When the net's knots draw in slack or its springs stretch, points move. The lengths that change are then exactly what you get by taking flat space and relabelling where everything sits, and relabelling can't change shape. Saint-Venant found the precise condition in 1864 for elastic solids: a change of lengths hᵢⱼ comes from moving points if and only if its curvature is zero. Lean proves the "only if" half in Fourier form, for any wave, over any numbers (`strain_flat`), and that no displacement can give the stretch general relativity needs, 2U in every direction (`no_displacement_gives_gr`), whose curvature is not zero (`gr_space_curved`).

That sharpens Brennan's "requires stretchiness". A spring that is pulled longer does not curve space; a spring whose own natural length changes, more in some places than others, does. Engineers know this as heat: warm a plate unevenly and it can no longer lie flat, because its rest lengths have changed in a way no amount of pushing undoes (thermal stress; incompatible strain). The stretch gravity needs is that kind: the net's rest lengths have to grow near a mass, by 1 + U, the same amount its clocks slow.

## The smallest added rule

**A cell's rest length is the inverse of its clock's rate: rate × length = 1.** A clock running at e^(−U) sits in a cell e^(+U) long, in every direction. In the language of a metric: ds² = −e^(−2U)dt² + e^(2U)(dx² + dy² + dz²), with U = GM/(c²r).

- It sits well with axiom 1. Rates compose by the lift (they multiply), and so do the lengths, and the product stays 1 (`reciprocal_composes`). The rate fixes the length uniquely (`length_fixed_by_rate`), so nothing new is tuned.
- To first order a rate 1 − U gives a length 1 + U (`first_order_stretch`), which is exactly γ = 1 in the standard PPN bookkeeping. β = 1 already came from the axioms (4.4.29.18: rate = e^(−U) from the lift).
- With γ = β = 1, the other classic tests come along: the radar echo delay Cassini measured (γ = 1 to 2 parts in 100 000) and Gravity Probe B's geodetic turn. Those all share the one number γ, so they confirm the choice rather than test something new.

## What it predicts beyond the two numbers

General relativity and the added rule agree to first order and part ways after. This metric is known: it is the exponential metric (Yilmaz, 1958).

- **No horizon.** The clock rate e^(−U) slows but never stops, so nothing is ever cut off. Close in, the shape is a wormhole throat, not a black hole (Boonserm, Ngampitipan, Simpson and Visser, 2018).
- **A wider shadow.** The ring where light can circle sits at 2 GM/c² (isotropic), and the shadow's edge at 2e·GM/c² ≈ 5.44, against general relativity's 3√3 ≈ 5.20: **4.6% wider** (panel 4). The Event Horizon Telescope's images of Sgr A* and M87* match general relativity to about 10%, so this is not ruled out yet; a sharper image would settle it.
- **Second-order bending.** 4π(M/b)² against general relativity's 3.75π(M/b)²: a 0.7 micro-arcsecond gap at the Sun's edge, below today's reach.
- **Gravitational waves: untested.** The rule fixes the static field only; it has no field equations, so it says nothing yet about waves or how fast gravity travels.

## Forced fit

- **Tuned:** the rule rate × length = 1 was picked so that space stretches by exactly as much as clocks slow (γ = 1). A rule with length = rate^(−γ) would give any γ; only γ = 1 matches. Nothing else was set by hand.
- **Against:** light bending at the Sun (VLBI, γ to 2 parts in 10 000) and Cassini's echo delay (2 parts in 100 000).
- **Where it broke:** nowhere yet. It parts from general relativity at second order and close to a black hole (no horizon, a 4.6% wider shadow), which are the places it could fail. It is derived from nothing in the axioms: the log's rule that one cell per tick is the speed of light (C53) holds in every metric, so it doesn't force this one. Since Dec 1, 22:05, frame sync (4.4.29.21) derives its first-order part (γ = 1); what stays tuned is its exact form past first order.

## What it means for the hunt

- The answer to Brennan's question is no, and the reason is clean: clocks and moving points can't make the extra room; only rest lengths that change can.
- The added rule is one line and ties the stretch to the clock, so it reads naturally as "the cell is the clock's own size". If it is ever derived, the place to look is the knot: why a cell holding a slower clock would hold more rope. Until then it is unproven.
- Whether to add it to the axioms is Brennan's call (his rule, Dec 1, 19:36). [docs/AXIOMS.md](../../../../../docs/AXIOMS.md) lists it under open questions, not in the axioms.

## Assumptions

- Static, weak or strong fields of one point mass, U = GM/(c²r); no rotation (4.2.4 and 4.4.29.16 cover dragging).
- "The axioms as they stand" means the clock field of 4.4.29.18 (rate e^(−U)) with lengths changed only by moving points (the slack and springs of 4.4.29.16). S1 covers any smooth displacement, by Saint-Venant; it does not cover defects such as dislocations spread through space, which are a different kind of added rule.
- S1 is a finite-difference grid (40³, spacing 0.41), checked numerically; the Lean theorems are its exact version in Fourier form, linearised (small strains).
- S2 and S3 are numerical (geodesic quadrature to 40 digits), scaled from small M/r to the Sun and Mercury. The shadow uses a static, non-spinning mass.
- PPN bookkeeping is used only to name results (γ, β); the numbers come from exact geodesics.

## Lean

`FusedAlgebra/Topics/Lean_4_4_29_20__SpaceCurve.lean` (core Lean, no mathlib): `strain_flat`, `gr_space_curved`, `no_displacement_gives_gr`, `reciprocal_composes`, `length_fixed_by_rate`, `first_order_stretch`.

## Known vs new

- **Known:** Saint-Venant's compatibility condition (1864); curvature as incompatible strain, in defect theory (Kröner; Kleinert) and in non-Euclidean plates (Efrati, Sharon and Kupferman, 2009); thermal stress from uneven heating; that a clock field alone gives γ = 0 and half the bending (Nordström's scalar gravity, 1913); the exponential metric (Yilmaz, 1958) and its wormhole throat and shadow (Boonserm et al., 2018); PPN tests (Will, *Living Reviews in Relativity*, 2014).
- **Reframing:** reading the PPN γ as "the net's rest lengths must change with its clocks", and the rule rate × length = 1 as the operation's lift applied to cells.
- **New (to the theory, small):** the negative result that the axioms as they stand leave space flat, with the Lean form; the pairing of the reciprocal-cell rule with the lift.

## Files

- [checks.py](checks.py) → [checks_output.txt](checks_output.txt), [results.json](results.json): the one-time run (about 5 seconds; numpy, mpmath).
- [figure.py](figure.py) → [figures/sc1_space_curve.png](figures/sc1_space_curve.png).
