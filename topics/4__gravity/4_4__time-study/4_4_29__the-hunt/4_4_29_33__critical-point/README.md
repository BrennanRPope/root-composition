# The clock net's critical point, found fresh from the axioms

**Tree [4.4.29.33-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 6.2 (the granularity dial)

> Brennan, Dec 2, 2026, answering "Should I look for where your clock net's flow has its critical point?": "Yeah, I wanna just start over completely fresh, though. I don't even wanna look at the old stuff that we did because it was probably based on completely different assumptions." Background: the coarse-lattice reading ([4.4.29.31](../4_4_29_31__lovelock-assumptions/README.md), Dec 2) found that both open questions, fairness to sliding points and why particles span many cells, point at a critical point of the coarse-graining flow. So nothing here reuses earlier flow work: the net is built from docs/AXIOMS.md as it stood at 05:48 and nothing else.

**Result. The clock net built from the axioms has exactly one critical point. Below it, growing the net drives every clock into agreement; above it, agreement dies out; at it, the coarse-graining flow stands still and agreement spans the whole net, however big. It sits at a temperature of about 2.23 (cost per cell about 3.1), within about 1% of the known critical point of the three-dimensional XY model, which is what the axioms turn out to build. Nothing was tuned and no heat bath was added: the net settles by itself, and its temperature is read off the clocks' own rates. Two things it does not give: the net would have to sit at that one cost per cell, and nothing yet puts it there; and in three dimensions the kept turns are lines, whose core stays one cell wide, so this gives wide correlations, not wide particles yet.**

![Three panels for nets of 8³, 12³ and 16³ cells. 1: the clocks' agreement falls to zero near temperature 2.2. 2: the shape of the agreement runs to 1 (all agree) below and toward 2 (none agree) above, and the three sizes cross at one point, temperature 2.23, ratio 1.13. 3: the temperature read from the rates against the temperature read from the turns alone, on the diagonal](figures/cp1_critical_point.png)

## The journey

**1. Building the net from the axioms, and only them.** Each cell holds a clock: a unit complex value e^(iθ) (axiom 2; complex values from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, C82). Complex values give three space directions (C82), so the cells sit on a three-dimensional grid. Frames tend to agree with their neighbours (axiom 3), and the cost of a link has to stay the same when every clock is turned by the same amount (axiom 2: no shared zero; axiom 6: turns are multiplications). The one such cost for unit values is |e^(ia) − e^(ib)|²/2 = 1 − cos(a − b). The log reads its last two entries (axiom 5, x = 2), with no loss, so each clock keeps a rate and the total cost, links plus rates, is kept. There is no heat bath and no random number after the start. The only free number is how much cost per cell the net starts with.

**2. The rule-it-out test: does it settle by itself (K1, K2)?** A net that never forgets could stay stuck in its starting pattern, and then "temperature" would mean nothing. It doesn't. Started with the clocks almost agreeing and all the cost in the rates, every run spread its cost out. The temperature read from the rates (mean squared rate) matched the temperature read from the turns alone (configurational) within 5% across all 36 runs, and the total cost stayed put to 0.24%, the step's own wobble. So the net makes its own temperature, set by the cost it starts with.

**3. The flow (K3).** The coarse-graining question is what a bigger net looks like. Watch the shape of the overall agreement, ⟨m⁴⟩/⟨m²⟩², which is 1 when all clocks agree and 2 when the agreement is only noise. At low cost the ratio is 1.008, 1.004 and 1.002 for 8³, 12³ and 16³ cells: bigger nets agree more fully. At high cost it is 1.90 to 1.98: bigger nets lose it. That is a flow with two ends, and a flow with two ends has a point between them where it stands still.

**4. The fixed point (K4).** The sizes cross. 8³ and 12³ cross at temperature 2.243, 12³ and 16³ at 2.209; mean 2.226. At that point a bigger net looks the same as a smaller one: nothing sets a size there, so agreement and disagreement come in patches of every size, up to the whole net. This is the known critical point of the three-dimensional XY model, 2.2017 (Campostrini et al. 2001), within 1.1%. The ratio there came out 1.13 against the known 1.243; small nets and short runs, without a heat bath to speed things up, are the likely reason, and it is the weakest number on the page.

**5. What it gives, and what it doesn't (the misses).**
- *Wide, yes, but correlations.* Near the critical point, regions that agree span many cells, as many as you like the closer you get. That is the textbook route by which a lattice looks smooth from far away (Wilson and Kogut 1974).
- *It needs a setting.* The net has to sit at one cost per cell. The axioms don't put it there. Something would have to: a net that cools through it, or one that drives itself to it.
- *Not wide particles yet.* In three dimensions a kept turn around a loop is a line, a vortex string, not a point. With clocks held at unit size its core is one cell wide at every temperature. A core can widen only if a clock's size can shrink toward zero there, which unit clocks forbid.

## What it means

- The axioms fix the clock net's universality class: it is the three-dimensional XY model, whose critical behaviour is among the best known in physics. So the critical point is not a new number, but it is now ours: built from the axioms with nothing tuned.
- The coarse-graining flow is the right tool this time: it has one fixed point, and that is where both open questions point.
- Two leads, each one step: (1) let each clock's size move as well as its turn (axiom 6 allows multiplication by any value, not only unit ones) and see whether particle cores widen near the critical point, as they do in the known complex-field picture (Wilson and Fisher 1972); (2) see whether the grid's square grain fades from the correlations at the critical point, which would be fairness to turning space returning, the cheap cousin of the point-sliding question.
- This page changes no axiom and no core result.
- Set beside the earlier 2D runs on [4.4.29.33.3](4_4_29_33_3__old-and-new/README.md): their boil and freeze were the two sides of this kind of critical point.

## Raw or unproven

No observations are used. The comparison is with known lattice mathematics (the 3D XY critical point and its ratio), not with data read through another theory.

## Assumptions

- The axioms as on docs/AXIOMS.md at Dec 2, read as in step 1: clocks are unit complex values; the link cost is 1 − cos; x = 2 with no loss.
- The cells form a cubic grid with periodic edges. The axioms give three directions, not this grid; the critical temperature depends on the grid, the shape of the flow does not (universality).
- Nets of 8³, 12³ and 16³ cells; runs of 500 time units to settle and 1000 to measure, one or two per point; time step 0.05.
- Nothing here is proved in Lean; every number is from the runs.

## Known vs new

- **Known:** the 3D XY model and its critical point (Campostrini, Hasenbusch, Pelissetto, Rossi and Vicari 2001); that a closed Hamiltonian lattice can find its own temperature and show the transition (for the 2D case, Leoncini, Verga and Ruffo 1998); the renormalisation picture of critical points (Wilson 1971; Wilson and Kogut 1974); vortex lines in 3D XY.
- **Ours (reframing):** that these axioms build exactly this model, with no heat bath and nothing tuned, so the clock net's one critical point is the 3D XY one; the reading of what it does and doesn't give for the particle-width question.
- Row C84 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 runs.py` in this folder (about nine minutes on one core) writes `runs_results.json`; `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/checks.py` (under a second) reads it and writes `checks_output.txt` and `results.json`; `python3 figure.py` redraws the picture.

## Sources

- M. Campostrini, M. Hasenbusch, A. Pelissetto, P. Rossi and E. Vicari, Phys. Rev. B 63, 214503 (2001).
- X. Leoncini, A. D. Verga and S. Ruffo, Phys. Rev. E 57, 6377 (1998).
- K. G. Wilson, Phys. Rev. B 4, 3174 (1971); K. G. Wilson and M. E. Fisher, Phys. Rev. Lett. 28, 240 (1972); K. G. Wilson and J. Kogut, Phys. Rep. 12, 75 (1974).
