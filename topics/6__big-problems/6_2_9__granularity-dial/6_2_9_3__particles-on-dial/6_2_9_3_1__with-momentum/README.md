# With momentum: particles move only while the net is warm

**Tree [6.2.9.3.1-O](../../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial › 6.2.9.3 Particles on the dial · follows [6.2.9.3](../README.md) · also at 4.4 (the hunt's clock net) · **forced fit**

> **Since then:** Axiom 5, which this page uses, was folded into axiom 6 on Dec 4, 2026 (a frame's tick is one of axiom 6's turns, C113), so read "axiom 5" below as axiom 6's tick. The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../../docs/AXIOMS.md).

> **Names:** "kept turn", "stuck" and "sync alone" as on [6.2.9.3](../README.md). "Momentum" here means each clock
> keeps a rate of turning, and sync pulls on that rate; "loss" is how fast the rates fade (γ); "motion" is the mean
> squared rate per cell. See [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

**open (Dec 2, 2026).** Written as the journey, misses included. A test first; afterwards Brennan added "the log reads its last x entries" to the axioms as **axiom 5, flagged** as a patch (Dec 2, 01:05; [AXIOMS.md](../../../../../docs/AXIOMS.md)), so momentum (x = 2) is now unproven, not derived.

Asked for by Brennan (Dec 2, after 6.2.9.3 found that sync alone sticks particles to the grain): "Add momentum". Then:
"this may be another thing we need to add to the axioms", and "before you just add it, I just was saying maybe."

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** in under a second (they
read the saved runs, plus one live check). Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), about
8 minutes on four cores. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Tools:
[`momentum.py`](momentum.py), on top of 6.2.9.3's [`particles.py`](../particles.py).

## Result first

**Momentum alone does not free the stuck particles. What moves them is motion stored in the net. With no loss the
net never cools and boils with thousands of particles. With a little loss it cools slowly, sweeps out five in six of the
particles plain sync leaves, and then freezes all the same.**

1. **A stuck pair stays stuck (the rule-it-out test).** Give a pair stuck 14 cells apart momentum
   but no push: after 1000 time units it has not moved a cell, and the total cost is kept to 2 parts in 10¹¹ (check M0).
   This has to be so: a resting state at the bottom of a dip in the cost stays put under any rule that only follows the
   cost downhill or rolls in it.
2. **Let go from rest, the reach grows from 11 cells to 18, then stops (figure b).** Started from a smooth field instead
   of a settled one, the pair's own settling gives it a run-up: pairs up to 18 cells apart meet, and pairs 20 or 24 apart
   had not met by t = 1500 (M1).
3. **A push carries a particle only a few cells (figure a).** Pushed toward each other from 60 cells apart, even at 0.9
   of the clock waves' speed, the +1 moves 1 to 6 cells in 150 time units and stops (M2). The push mostly leaves as waves.
4. **No loss: the net boils (figures c, d).** From a random start the motion never fades (1.46 to 1.52 per cell), and the
   net holds 7,150 to 7,500 kept turns the whole time, made and unmade, sixty times what sync alone leaves
   (G1). That is a hot phase-field, not a set of particles.
5. **Light loss: anneals, then freezes (figures c, d).** With loss 0.02 the net cools over a few hundred time units.
   While warm, its particles wander and meet, and it ends with 20 kept turns, frozen from t = 320 on, against 114 for
   sync alone (G2). **Heavy loss** (0.2) cools fast and freezes with 104, within 9% of plain sync (G3).

![Momentum: pushes, reach, count and motion](figures/1-momentum.png)

So the floor found on 6.2.9.3 is not lifted by momentum, only moved. Particles go far only while the net carries enough
motion to shake them over the grain, and that motion has to come from somewhere and fade slowly. Once it fades, every
version freezes with its particles stuck.

## Is it friction? (Dec 2)

Brennan, Dec 2: "Let's check the friction hunch." (On the call before it: "The particles freezing really disturbed
me.") The hunch: with x = 1 the sync rule averages, so it runs down by design; with x = 2 (momentum, axiom 5) it should
ripple like a wave and keep moving, so the freeze might be friction hiding in the code.

**There is no hidden friction. With no loss the code keeps every bit of motion and runs backwards exactly. What stops a
particle is the grid itself: moving, it shakes off ripples as it crosses each cell, the way a boat leaves a wake; at rest,
it sits in a dip between cells.** Checked in four steps ([`friction.py`](friction.py) →
[`friction_output.txt`](friction_output.txt), about a minute; checks F1 to F3):

1. **The code.** The only loss is γ, written in on purpose and applied as e^(−γΔt/2) on each half kick. There is no cap
   on rates, no clipping, no rounding, and no first-order step mixed in; the turns are not even wrapped during a run.
   Points 1 to 3 above (the stuck pair, the released pairs, the pushes) were all run with γ = 0. The freezing in point 5
   is the loss we chose; with γ = 0 (point 4) the net never freezes, it boils.
2. **The cost, step by step, with no loss.** A calm net with long smooth waves keeps its total cost to 2 parts in 10⁵,
   a released pair 20 cells apart to 1 part in 10³, a random start to 2 in 10³. Halving the step cuts that four times,
   so it is the step's usual wobble around the true value, not a leak (F1). The pair 20 apart still does not meet.
3. **Counting particles** reads the turns and changes nothing (F2).
4. **Running it backwards (figure 2).** A +1 pushed from 60 cells at 0.8 moves 3 cells, and the share of all motion
   within 8 cells of the particles falls from 45% to 0.1% by t = 40: the push leaves as ripples (F3). Near t = 110 the
   ripples come back round the closed box and nudge it two more cells. Then every rate is flipped and the net run back
   for the same time: every turn returns to its start to 1 part in 10¹⁴, and the +1 walks home to cell 82 (F2). The
   motion was never destroyed, only handed to the ripples; run backwards, the ripples gather and push the particle home.
   Since nothing leaked, there was no lossy step to replace with a reversible one: the code already is reversible.

![Friction check: the pushed particle forward and backward, and the share of motion near it](figures/2-friction.png)

So the hunch is half right. Momentum does keep everything moving, but as ripples spread over the net, not as the
particle's own motion. In this closed box the ripples stay, which is why the lossless net boils (point 4); in an open
world they would leave, and the net would cool by radiating, much as the lossy runs do. The freeze is the grid's bumps
(the Peierls–Nabarro barrier) plus that radiation, both known for particles on lattices (Peyrard and Kruskal 1984 for
kinks; Eckern and Schmid 1989 for vortices). On this net a particle's core is about one cell wide, so it always feels the
grid. **A lead, untested here:** for kinks, the barrier and the radiation both fall off exponentially as the particle
spans more cells (Ishimori and Munakata 1982; Peyrard and Kruskal 1984), so a particle many cells wide glides almost
freely. Nothing in the clock net sets a particle's width; what in the axioms would make particles many cells wide is the
open question this check leaves.

## Can momentum come out of what is already there?

**Dec 3:** [6.2.9.3.1.1](6_2_9_3_1_1__two-entries/README.md) finds that no time direction (C35) forces two entries and no loss (μ = 1), in Lean (C113).

Partly, as a reading, not a derivation. Written out step by step, the momentum rule is

> θ_next = θ + μ·(θ − θ_prev) + Δt²·pull(θ), with μ = e^{−γΔt}

exactly (check L1 reproduces the momentum run to 3 × 10⁻¹¹). That is the log reading its last **two** entries: the
step it just took is carried forward, scaled by μ. Plain sync is μ = 0, the log reading only its last entry. So momentum
is a memory dial on the log, from forgetting the last step (μ = 0, plain sync) to keeping it whole (μ = 1, no loss). The
append-only log already holds the last step, so the question for Brennan is whether the update should read one entry or
two. Nothing here derives that choice from the operation. Brennan's answer (Dec 2): "Yes please add the read the
last x entries as flagged axiom". It is now axiom 5, flagged as a patch: x = 1 is plain sync, x = 2 is momentum, and
what x = 3 or more would add is an open question on [AXIOMS.md](../../../../../docs/AXIOMS.md) (section 5), untested.

The same addition turned up missing twice before, for other reasons: frame sync on a chain rings like a plucked string
(1 : 2 : 3) only if a clock's rate carries momentum, which the Hulse–Taylor pulsar's decay requires
([4.4.29.23](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_23__whole-jet/README.md)), and prices
reach Newton's 1/r behind a light-speed front only with momentum
([4.4.29.25](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md)). One memory
dial would serve all three. Here it helps particles only with a small loss, not none.

## The journey

- **First try: a push.** The plan was to kick a stuck particle and see how far it went. The first kick built the moving
  field wrongly (it moved both particles the same way, so they never closed). Fixed, a pair 30 apart pushed at 0.8
  met; from 60 apart nothing met. Pushes radiate.
- **Second: from rest.** A settled stuck pair given momentum did nothing at all, which on reflection had to be so. That
  became the rule-it-out check.
- **Third: the whole net.** With no loss, the random start's cost has nowhere to go: the net stays hot and keeps making
  kept turns. That was a surprise worth keeping: momentum with nothing to carry motion away gives a boiling field, not
  particles. A small loss gave the best sweep of all three, which is ordinary annealing.

## Forced fit

- **Tuned:** momentum itself (the log reading its last two entries, now flagged axiom 5) was added because sync alone
  left particles stuck, not derived from the operation; the loss γ was set by hand to three values (0, 0.02, 0.2).
- **Against:** particles that travel on the net, as real ones do.
- **Where it broke:** a stuck pair stays stuck, the reach grows only to 18 cells, and every lossy net still freezes once
  its motion fades; with no loss it boils instead. Not from friction in the code: with no loss the run keeps its cost
  and reverses exactly (Dec 2 check).

## Assumptions

- Same net as 6.2.9.3: 2D, square, periodic, 225 × 225, cos sync cost, wave speed 1. Momentum runs update every cell at
  once (leapfrog, Δt = 0.1); 6.2.9.3 found own turns and a shared tick give the same counts under sync, and that was not
  rechecked here.
- Loss is a plain drag on each rate. Three losses, four random starts each; one lone pair per test distance; six push
  speeds, one geometry, and the push is a first-order moving field, not an exact moving particle. The pushed run's
  second jump near t = 110 is waves coming back round the periodic box.
- The friction check uses the same step with γ = 0, one push (60 cells, speed 0.8), one released pair (20 cells) and one
  random start; "near the particles" means within 8 cells.
- "Never meets" for released pairs means not by t = 1500. All results are numerical. Nothing here is proved in Lean.

## Known vs new

| Statement | Status |
|---|---|
| Underdamped lattice vortices have mass, radiate when they move over the lattice, and need driving or heat to cross its barrier | known (Eckern and Schmid 1989; van der Zant et al. 1991 on vortex motion in Josephson arrays) |
| A conservative lattice field from a random start stays hot, above the vortex-unbinding temperature | known (Kosterlitz and Thouless 1973; equipartition) |
| Slow cooling (annealing) removes more defects than a fast quench | known (Kirkpatrick, Gelatt and Vecchi 1983 for annealing in general) |
| A particle moving over a lattice radiates ripples and is held by the lattice's bumps; both fall off exponentially as the particle spans more cells (for kinks) | known (Ishimori and Munakata 1982; Peyrard and Kruskal 1984) |
| The lossless leapfrog step is time-reversible and keeps the cost to a wobble of order Δt² | known (Verlet 1967; Hairer, Lubich and Wanner 2003) |
| The clock net's freeze is not friction in the code: with no loss a pushed run reverses to 10⁻¹⁴, and the push's motion leaves as ripples | ours, measured |
| Verlet's step is θ_next = 2θ − θ_prev + Δt²·force | known (Verlet 1967) |
| Momentum alone leaves the clock net's stuck pairs stuck; it stretches a released pair's reach only from 11 to 18 cells | ours, measured |
| With light loss the net ends with 20 kept turns against 114 for sync alone, and still freezes | ours, measured |
| Reading momentum as the log reading its last two entries (a memory dial μ from plain sync to no loss) | ours (a reframing, not a derivation) |

## Open

- Axiom 5 (the log reads its last x entries) is flagged: derive why x = 2, so the flag can come off. What x = 3 or more
  would add is untested.
- What in the axioms would make a particle many cells wide, so the grid's bumps and wake fade (Dec 2 friction check).
- A steady source of motion (a jiggle that does not fade) and whether particles then move freely at a set rate.
- Exact moving particles (a solved travelling profile) instead of first-order pushes; and 3D.

## Files

- `momentum.py`: the momentum rule (leapfrog with loss), the settle, the push, the meet test, the log-memory form.
- `runs.py` → `runs_results.json`; `checks.py` → `checks_output.txt`; `figures.py` → `figures/1-momentum.png` and `figures/2-friction.png`.
- `friction.py` → `friction_results.json`, `friction_output.txt`: the friction check (no loss, cost kept, run reversed).

## Sources

Verlet, L. (1967) Phys. Rev. 159, 98; Eckern, U. and Schmid, A. (1989) Phys. Rev. B 39, 6441; van der Zant, H. S. J.,
Fritschy, F. C., Orlando, T. P. and Mooij, J. E. (1991) Phys. Rev. Lett. 66, 2531; Kosterlitz, J. M. and Thouless, D. J.
(1973) J. Phys. C 6, 1181; Ishimori, Y. and Munakata, T. (1982) J. Phys. Soc. Jpn. 51, 3367; Peyrard, M. and Kruskal,
M. D. (1984) Physica D 14, 88; Hairer, E., Lubich, C. and Wanner, G. (2003) Acta Numerica 12, 399; Kirkpatrick, S., Gelatt, C. D. and Vecchi, M. P. (1983) Science 220, 671.
