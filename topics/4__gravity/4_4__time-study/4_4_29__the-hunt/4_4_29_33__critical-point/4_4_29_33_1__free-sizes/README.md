# Free clock sizes: do particles widen near the critical point?

**Tree [4.4.29.33.1-O](../../../../../../docs/TREE.md)** · open · **forced fit** · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.33 the critical point](../README.md) · also at 6.2 (the granularity dial)

> Brennan, Dec 2, 2026, 07:53 his time, answering "Should I let each clock's size change as well as its turn, to see whether particles widen near that point?": "Yes". Background: the critical-point page ([4.4.29.33](../README.md)) found the clock net's one critical point, but with every clock held at unit size a kept turn's core stays one cell wide at every temperature. Axiom 6 lets a turn multiply by any value, not only a unit one, so a clock's size could move too.

**Result. No. Freeing the clocks' sizes does not widen particles near the critical point, and the axioms alone give no width at all. With the cost the axioms already use, free sizes make the net linear: energy put into long waves never reaches short ones, so the net never settles, has no critical point, and nothing binds. A cost fair to every shared multiplication keeps sizes uniform around a kept turn, so its core stays a point. A width appears only when a size-holding cost is unproven (the (w² − 1)² shape already listed as unproven), and then the knob alone sets it: the core radius is 1.51 divided by the knob's square root. Near the critical point, even with that unproven cost, kept turns don't widen: they multiply, until they touch most of the cells, and size ripples reach only two or three cells.**

![Four panels. 1: with the sync cost alone and sizes free, the share of energy reaching short waves stays at 10⁻²⁷ (the net never settles); with a size-holding cost it reaches 28%. 2: core radius against the knob of the unproven size-holding cost on log-log axes, on the line 1.51/√knob, dropping under one cell for knobs of 2 and up. 3: the share of cells touching a kept turn rises from 7% at temperature 0.6 to about 85% above the critical point near 1.1. 4: how far a size ripple reaches, for 12³, 16³ and 24³ cells: two to three cells at most, just below the critical point, growing a little with the box, and under one cell above it](figures/fs1_free_sizes.png)

## The journey

**1. What changes when sizes are free.** A clock becomes any complex value ψ = r·e^(iθ), not only a unit one (axiom 6: turns are multiplications by values). Everything else is as on the critical-point page: a three-dimensional grid, frames tending to agree (axiom 3), the log reading its last two entries (axiom 5, x = 2). The open question is which cost a link now carries, so the page tries the ones the axioms allow first and borrows only after they fail.

**2. Rule-it-out: the cost the axioms already use (F1).** With unit clocks the link cost is |e^(ia) − e^(ib)|²/2. Letting the sizes go, the same cost is |ψᵢ − ψⱼ|²/2. Then the update is linear: waves pass through each other and never trade energy. Put all the energy into long waves and run for 400 time units: the share in short waves goes from 10⁻³¹ to 10⁻²⁷, which is rounding. A net that never shares its energy never reaches a temperature, so it has no critical point, and since nothing interacts, nothing binds into a particle either. With any size-holding cost added, the same start spreads 28% of its energy to short waves. **Ruled out.**

**3. Rule-it-out: a cost fair to every shared multiplication (F2).** The critical-point page asked the cost to stay the same when every clock is turned by the same amount. Asking more, that it stay the same when every clock is multiplied by the same value, size included, forces it to depend only on ratios ψⱼ/ψᵢ. Two such costs were tried. The log-ratio cost splits exactly into a size part and a turn part (checked to rounding), so sizes feel nothing from the turns. The symmetric ratio cost |ψⱼ/ψᵢ − 1|² + |ψᵢ/ψⱼ − 1|² does couple them, but around a kept turn it still relaxes a dipped core back to a uniform size (a spread of 1.46 in log size goes to 10⁻¹⁵). And a ratio cost can't let a size reach zero at all, since zero is infinitely far in ratios. The core stays a point. **Ruled out.**

**4. Borrowing a size-holding cost (F3, forced fit).** The textbook way to give a vortex a core is a cost that holds each size near one, λ/4·(|ψ|² − 1)² (Ginzburg and Landau). It is already on the axioms page's list of unproven pieces, as "the width cost's shape (w² − 1)²". With it, a single straight kept turn relaxes to a core with a definite radius: where |ψ|² climbs back to one half, it is 10.8 cells for λ = 0.02, 4.7 for 0.1, 2.0 for 0.5, and under one cell for λ of 2 and up. Radius times √λ stays at 1.50 to 1.53 for the small knobs, which is the known continuum answer (the healing length). So a width now exists, but it is the knob's, not the axioms'.

**5. Near the critical point, with the unproven cost (F4, F5).** With λ = 0.5 the net still has one critical point, now near temperature 1.1 (the agreement ratio runs from about 1 at 0.6 to 1.7 at 1.3 for every box size). A heat bath is used here only as a measuring tool, because with free sizes the closed net settles too slowly to measure: started all-agreeing, its single all-cell wave keeps its starting energy far longer than the runs (a miss, kept). Two readings:
- *Kept turns multiply.* The share of cells touching a kept turn is 7% at temperature 0.6, 43% at 0.9, 64% at 1.0 and about 85% above the critical point. Below it, a core is clear: the size there is 0.67 of the mean, back to 0.93 one cell out. Near it, there is no room for a wide core: the turns crowd the net.
- *Size ripples stay short.* How far a size disturbance reaches peaks just below the critical point, at 1.6 cells for 12³, 2.1 for 16³ and 2.7 for 24³, and drops under one cell above it. It does grow with the box there: that is the critical point's wide correlations (4.4.29.33) showing up in the sizes, not a wider core, since at those temperatures the cores already touch most cells.

## What it means

- The particle-width question is now sharper. The axioms' own costs give no width, with sizes held or free. The only width found anywhere comes from the unproven size-holding cost, and its knob sets it. So width is an unproven piece until something derives the knob, for instance from the slope's own size |1 + k·a|², which the axioms page lists as untested.
- The critical point is not where particles widen. It is where kept turns become so many that they touch most of the net. Wide correlations there (4.4.29.33), crowded turns, no wide particle.
- This page changes no axiom and no core result.

## Forced fit

- **Tuned:** the size-holding cost's shape, (|ψ|² − 1)², and its knob λ, chosen because they are the textbook way to give a vortex a core, not derived from the axioms.
- **Against:** the axioms' own costs, tried first (steps 2 and 3), and the healing-length law, radius ∝ 1/√λ.
- **Where it broke:** the width comes out as the knob says (1.51/√λ), so it explains nothing; near the critical point it gives crowded turns, not wide ones; and with it the closed net still settled too slowly to measure without a heat bath.

## Raw or unproven

No observations are used. The comparisons are with known lattice and continuum mathematics (linear waves, the Ginzburg–Landau healing length, the 3D XY class), not with data read through another theory.

## Assumptions

- The axioms as on docs/AXIOMS.md at Dec 2, read as on the critical-point page, with one change: a clock may be any complex value, not only a unit one (axiom 6).
- Link costs tried: |ψᵢ − ψⱼ|²/2 (F1); the log-ratio and symmetric ratio costs (F2); |ψᵢ − ψⱼ|²/2 plus the unproven λ/4·(|ψ|² − 1)² (F3 to F5).
- F1: lossless x = 2 dynamics on 12³ cells, time step 0.05, 400 time units, energy started in waves with squared lattice wave number below 0.6, "short waves" above 3.
- F2: fairness and the split checked on a random 6³ net; the relaxation on a 41 × 41 slice with the turn pattern of one kept turn held fixed.
- F3: one straight kept turn relaxed on a 101 × 101 slice with free edges; core radius read where the ring-averaged |ψ|² = 1/2.
- F4, F5: Metropolis heat bath as a measuring tool only (an assumption: the closed net with free sizes did not settle in the time available, step 5); λ = 0.5; F4 on 12³, 16³, 24³ cells, three runs each, 1000 sweeps to settle and 5000 to measure; F5 on 16³ cells, one run per temperature.
- Nothing here is proved in Lean; every number is from the runs.

## Known vs new

- **Known:** that a free complex field with quadratic cost is linear and never thermalises; the Ginzburg–Landau vortex core and its healing length (Ginzburg and Landau 1950; Abrikosov 1957); the lattice Ginzburg–Landau model without a gauge field belongs to the 3D XY class, with vortex lines proliferating at its critical point (Kleinert 1989).
- **Ours (reframing, a bound):** that within these axioms freeing the sizes gives no width without an unproven size-holding cost, and that near the clock net's critical point the turns crowd rather than widen.
- Row C86 in [CLAIMS.md](../../../../../../docs/CLAIMS.md).

## Checks

`python3 runs.py` in this folder (about twelve minutes on one core) writes `runs_results.json`; `python3 vortex_profile.py` (about a minute) writes `vortex_profile.json`; `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_1__free-sizes/checks.py` (under a second) reads both and writes `checks_output.txt` and `results.json`; `python3 figure.py` redraws the picture.

## Sources

- V. L. Ginzburg and L. D. Landau, Zh. Eksp. Teor. Fiz. 20, 1064 (1950); A. A. Abrikosov, Sov. Phys. JETP 5, 1174 (1957).
- H. Kleinert, Gauge Fields in Condensed Matter, vol. 1 (World Scientific, 1989).
- M. Campostrini, M. Hasenbusch, A. Pelissetto, P. Rossi and E. Vicari, Phys. Rev. B 63, 214503 (2001).
