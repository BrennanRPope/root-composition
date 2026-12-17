# Local clocks that tend to agree: is the sync pull gravity, and what is each rung of its jet?

**Tree [4.4.29.18-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 1, 2026, 20:08: "I feel like this is key to figuring out how everything works, and that I, even that sync process might be gravity at work." Then, folding it into the law: "let's move it to local turns. And no shared clocks. But a synchronization process that tends for them to be shared," and "it tends for them to be the same, not shared." 20:11: "treating these strings as if they're real particles with all of this different derivatives all the way up the chain." 20:13: "both jets would have to be ... able to model both sides of this interaction between one knot on one side and another knot on the other even though the fabric of it all is literally just this thread."

**Result.** The sync pull behaves like Newton's gravity, and Brennan's choice of no shared clock is what lets it reach far. A shared clock would screen the pull down to a short range. With clocks that only compare with their neighbours, the slope of the clock offset around a knot falls as 1/r²; two knots whose clocks are slowed the same way attract, in proportion to the product; a crowd adds up; and the forces on the two knots are equal and opposite. The next rung, the slope of the slope, is tidal: 1/r³, stretching two along the line and squeezing one across, as Newton's tides do. The operation's own ladder gets the second-order term right as well: rates multiply, so the rate is the exponential of the offset, which gives the measured PPN β = 1. But clocks alone are not all of gravity. They leave space flat, so light bends half as much as measured and Mercury's orbit turns a third as much, the same wall Nordström's scalar gravity hit in 1913. Space has to stretch along with the clocks (γ = 1), and the slack field of 4.4.29.16 is the lead for that. Two more misses are kept: rungs above two add nothing new in a linear net, and phase sync (Kuramoto) locks every clock to one rate, so no clock runs slow near a knot. Only a soft sync of rates gives time dilation.

![Rung 1 is a 1/r² pull, rung 2 is tidal; two knots with their own jets; the tidal shape; scorecard](figures/cs1_clock_sync.png)

## The model

Each point of the net keeps its own clock, its own zero of turn (the local-turn fold, Dec 1). There is no shared clock. Neighbouring clocks tend to agree: a mismatch costs K(θ_y − θ_x − a)²/2, where a is the link turn between them, and the link turn itself is pulled toward zero with stiffness s ("tends to be the same"). A heavy knot is a clock that runs off the sea's rate by an amount q, the rule-it-out version of "a knot holding many turns runs its own clock". Whether every mass slows its clock the same way is an input, not derived.

**Springs in series (exact, Lean `series_springs`).** Minimising over the link turn leaves the sync stiffness K_eff = K·s/(K + s), two springs in series. If links are fully free (s = 0), the link eats every offset and nothing syncs: with local turns alone there is no sync and no pull. The sync process is what makes clock offsets physical. A held turn around a loop is different: re-zeroing the clocks can't change it (`loop_invariant`), while any single link can be synced to 1 (`link_syncs_away`). So syncing removes every offset except the turns that knots hold. Those stay as charge.

## What the checks found (one-time run, saved)

`checks.py` runs Z0 to Z8 in about 25 s (3D box 47³, edge held at the sea's clock). All nine pass. Numerical checks are one-time runs, not CI (Brennan, Dec 1).

| | Question | What came out |
|---|---|---|
| Z0 | Free link turns between clocks? | Effective stiffness K·s/(K + s) to machine precision for four (K, s) pairs; s → 0 leaves nothing. |
| Z1 | **Rule-it-out:** a shared clock? | Pulling every clock toward one absolute rate (k0) screens the pull: E(14)/E(6) = 0.263, 0.179, 0.071 for k0 = 0, 0.01, 0.05. Yukawa, range 1/√k0. Long range needs clocks that compare only with neighbours. |
| Z2 | Rung 1, one knot | Offset field a/r + b, a·4π/q = 1.018, misfit 0.001; its slope falls as r^−2.06. |
| Z3 | Two knots | Like offsets attract, V = −A/d + c, A = 0.0805 against 1/4π = 0.0796; opposite offsets repel; doubling one knot doubles the pull (1.995). |
| Z4 | Rung 2, tidal | Along the line −2.00 times across; trace 0.000 outside the knot; falls as r^−3.07. |
| Z5 | Rungs 3 and 4 | All rungs follow one curve a/r (lattice over continuum 0.999, 1.016, 1.059, 1.113). No blow-up, and nothing new: every rung is set by rung 1. |
| Z6 | Clocks running slow? | Kuramoto phase sync locks every clock to the sea (largest rate anywhere 0 to rounding): no redshift. A soft rate sync gives a rate field −1.43/r + c, the shape of time dilation. A knot 60 times further off can't be locked (its core slips at rate −1.70). |
| Z7 | Second order, the operation's ladder | Rates multiply (the lift), so offsets add in the flat coordinate and the rate is exp(−U): β = 1, as measured (MESSENGER: β − 1 = (−2.7 ± 3.9)×10⁻⁵). A linear rate 1 − U gives β = 1/2. A clock field alone leaves space flat (γ = 0): light bending (1 + γ)/2 = 0.5 of measured, Mercury (2 + 2γ − β)/3 = 0.33 of measured. Cassini puts γ − 1 within 2×10⁻⁵. |
| Z8 | **Network view** (Brennan, 20:13): two knots, each with its own jet, through the thread | Forces equal and opposite (0.00252, −0.00252, knots of size 1 and 2); three knots: energy is the sum of the pairs to 3×10⁻¹⁶; a crowd of 1, 2, 4 knots pulls a far knot 1×, 2×, 4×. |

## What it means for the hunt

- **The no-shared-clock choice passes its first test.** A shared clock screens; neighbour-only sync reaches far. That is the same split as the loose coil's own spring in 4.4.29.16 (K2d): anything that ties a point to an absolute reference makes the pull short range.
- **Brennan's "the pull is the slope of the clock" is right at rung 1 and rung 2.** Rung 1 is Newton's pull, rung 2 is the tidal stretch. This is how weak-field gravity works in GR too (gravitational time dilation, and its slope): known physics, here produced by the net.
- **The network view and the field view agree** in a linear net. Reading the pull from the two knots' jets through the thread gives the same 1/r, equal and opposite forces, and a crowd that adds. A many-body (crowd) effect beyond the sum of pairs would need the net to be nonlinear, for example near saturation, where the Kuramoto knot stops locking.
- **Higher rungs need a nonlinear net or a second field.** In a linear net rungs 3 and up are fixed by rung 1. The operation's ladder (rate = exp of the offset) is the natural nonlinear rule and gets β right. It first differs from GR at U³ (−4/3 against −3/2 in isotropic coordinates, Lean `schwarzschild_g00`), which isn't measured yet.
- **Space must stretch too.** A clock field alone is a scalar, so it fails light bending and Mercury, as Nordström's theory did. The next test: does the slack field (the net drawn in, 4.4.29.16) stretch space by the same amount as the clocks slow (γ = 1)? If it does, the two together are the weak-field metric.
- **Coils and supercoils as rungs (lead, untested).** A coil's turn per length is a first derivative of the frame; a supercoil (writhe) is set by how the axis curves, a second derivative of position (Frenet–Serret). So the first two supercoiling levels map onto the first two jet rungs. That is known differential geometry; whether it carries the pull's rungs is for the yarn test.

## Why one sign (Dec 17, 2026)

> Brennan, Dec 17, 2026: "Let's fix the physics models so they don't use axioms chosen so known physics comes out",
> then "Keep pushing on all open threads". This page's forced fit (below) is that every mass slows its clock the same
> way. The ledger on [PHYSICS-WITHOUT-TUNING.md](../../../../../docs/PHYSICS-WITHOUT-TUNING.md) proposed the kept-turn
> rule, *a cheapest state can't decay*, as the plain principle that could replace it.

**Result. If every set of kept counts has a cheapest state, no kind can carry negative mass. A pair of negative rest
energy could be added without touching any kept count and would lower the energy every time, with no floor. Proved in
core Lean. With 4.4.29.25's Bondi cycle (energy is what slows clocks), every mass then slows its clock the same way.**

![Energy against particle–antiparticle pairs added with the kept counts unchanged: positive mass climbs from a floor,
zero mass stays level, negative mass falls with no floor](figures/cs_one_sign.png)

**1. The runaway.** Adding a pair keeps every kept count and moves the energy by the pair's rest energy. If that is
below zero, n pairs push the energy below any bound you name
([`OneSignMass.negative_pair_runs_away`](../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_18__OneSignMass.lean)). Nothing could be the cheapest state with those counts.

**2. One sign.** So a cheapest state for every set of kept counts forces every pair's rest energy to be at least zero
(`pair_energy_nonneg`). If the antiparticle has the particle's rest energy (its mirror twin), every kind's rest energy
is at least zero (`mass_nonneg`). Read through the Bondi cycle, every source of clock slowing then has one sign, which is
the forced fit, now a consequence.

**The miss, kept.** The rule only bounds the sign. A world whose pairs cost any nonnegative amount has a cheapest state
(`countingWorld_hasCheapest`), so the rule picks no mass. It also leans on three things it doesn't prove: that a
cheapest state exists for every set of kept counts (stability, which `KeptTurns.cheapest_cannot_decay` only uses), that
the antiparticle weighs what the particle does, and that energy has weight (4.4.29.25). The forced-fit flag stays on
this page until those are settled.

**Second pass: can finitely many states give "a cheapest state exists"? (Dec 17, 2026.)** Brennan's rule for the
physics pieces is one job each, and "several assumptions holding up one result is a code smell". The first of the three
assumptions looked derivable from the repo's finite counts (axioms 1a and 2a), since a finite set always has a
cheapest member. It is, but not the way hoped, and the miss is the useful part.

![Three panels: in a finite world where pairs never run out, the energy can't leave a band, so pairs are free; with room
for N pairs, a cheapest state exists for either sign; as the room grows, the cheapest energy keeps one floor only if a
pair costs at least zero](figures/cs_finite_floor.png)

1. *Finitely many states and pairs that never run out: pairs are free.* With N states the energies lie in a band
   (`OneSignMass.finite_energies_bounded`), and adding 2B + 1 pairs would leave any band of width 2B unless a pair costs
   nothing (`bounded_world_free_pairs`, `finite_world_free_pairs`). So a finite world must run out of room for pairs.
2. *With room for N pairs, a cheapest state exists for either sign* (`packed_world_has_cheapest`): the empty state if
   pairs cost something, the packed one if they pay. Finiteness gives a cheapest state for free, so on its own it
   can't fix the sign.
3. *The sign comes back from one floor for every size.* As the room grows, the cheapest energy stays above one bound
   for every size of world exactly when a pair costs at least zero (`uniform_floor_iff`).

So the assumption changes shape rather than going away: "a cheapest state exists" in an endless world becomes **"one
energy floor for every size of world"**, a statement about finite worlds only. It is one job, and it is the stability of
matter in its plainest form (known: Dyson and Lenard 1967, Lieb and Thirring 1975, for real matter). What it would take
to derive it: a bound on a world's energy per point that comes from axiom 3 (zeros pull toward their neighbours) rather
than from a choice.

## Forced fit

- **Tuned:** Every mass slows its clock the same way (a lag of the same sign), put in so every pair attracts.
- **Against:** Gravity, which always attracts.
- **Where it broke:** Opposite clock offsets repel; a clock field alone leaves space flat, so light bends half as much as measured (γ = 0) and Mercury's perihelion shifts a third as much. (Fixed since: once each point's clock is a whole frame, frame sync gives the full bending and, with the lift, Mercury's full turn: 4.4.29.21.)

## Assumptions

- The net is a 3D cubic lattice with a held edge (the sea's clock fixed at the box edge). Fits stay inside r = 4 to 12 to keep away from the knot's core and the edge.
- A knot is a soft source: a clock offset q spread over a ball of radius 1.5. "Every mass slows its clock the same way" is assumed, not derived; without it, opposite offsets repel (Z3).
- The pull is read as the drop in the sync cost when a knot moves (a static, quasi-steady reading). For Kuramoto this cost is the Lyapunov function of the phase dynamics, not a mechanical energy.
- Z6's soft rate sync is the linear diffusion of rates; its steady state is the same Laplace problem as Z2, read as a rate. Kuramoto uses sin coupling with K = 1 on a 20³ box.
- Z7 uses the standard PPN formulas (light bending ∝ (1 + γ)/2, perihelion ∝ (2 + 2γ − β)/3) and the measured bounds from 4.4.29.17. It does not run orbits or light rays.
- Strength: the pull's size is set by the offset q against K_eff; the ratio of gravity to the charge force is not fixed by the net and stays unproven.

## Lean

`lean-library/FusedAlgebra/Topics/Lean_4_4_29_18__ClockSync.lean` (core Lean, no `sorry`). It makes the local-turn assumption explicit as a structure, `LocalClocks` (each point its own clock and inverse, no shared clock), and proves `relink_covariant`, `loop_invariant`, `link_syncs_away`, `series_springs`, `tidal_trace`, `tidal_axis_along`, `tidal_axis_across` and `schwarzschild_g00`. `Lean_4_4_29_18__OneSignMass.lean` (Dec 17): `negative_pair_runs_away`, `pair_energy_nonneg`, `mass_nonneg` and `countingWorld_hasCheapest`, and, for finite worlds, `finite_world_free_pairs`, `packed_world_has_cheapest` and `uniform_floor_iff`. Everything else on this page is numerical.

## Known vs new

- **Known:** gravitational time dilation and its slope as the weak-field pull, tides as its second derivative (Einstein 1911; any GR text); the tidal tensor (3xᵢxⱼ − r²δᵢⱼ)/r⁵; Kuramoto synchronization (Kuramoto 1975); gauge invariance making a uniform phase offset pure gauge, and Stueckelberg masses (Ruegg and Ruiz-Altaba 2004); Yukawa screening from an on-site term; spin-0 exchange attracting like sources; Nordström's scalar gravity and why it fails (Deruelle 2011); the PPN framework and bounds (Will 2014; Bertotti et al. 2003; Park et al. 2017); the exponential metric (Yilmaz; Misner 1995 on its field equations).
- **Reframing (ours):** reading Newton's pull and tides as rungs 1 and 2 of a net of local clocks that tend to agree; the shared-clock-screens result as a test of the no-shared-clock fold; the operation's lift as the rule that gives β = 1.
- **Known (Dec 17):** positive energy and vacuum stability (Bondi 1957 on negative mass); the antiparticle's equal mass (CPT); stability of matter as one floor for every size (Dyson and Lenard 1967, Lieb and Thirring 1975). **Ours:** the statement on the repo's kept counts, in core Lean, and the chain to one sign of clock slowing.
- **Possibly new, small:** the series-spring sync stiffness K·s/(K + s) is elementary, but the literature check found no source stating it in these words.

## Files

`checks.py`, `checks_output.txt`, `results.json`, `figure_data.json`, `figures.py`, `figures/cs1_clock_sync.png`, `SHA256SUMS`. The literature is on [4.4.29.17](../4_4_29_17__literature/README.md).
