# A scale between one cell and the whole net: does anything in the axioms set one?

**Tree [4.4.29.34.1-O](../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.34 masses](../README.md) · also at 6.2 (the granularity dial)

> Brennan, Dec 2, 2026, answering "Should I look for something in the axioms that could set a scale between one cell and the whole net?": "Yes". Background: the masses page ([4.4.29.34](../README.md), C89) found that every mass so far is set by the size of the net, by a distance, or by the unproven size-holding knob. A mass prediction needs something in between: a length much bigger than a cell and much smaller than the net.

**Result. One thing in the axioms' own net sets such a scale: how close the net sits to its critical point. Just above it the clock waves get a mass, and the mass runs to zero as the net nears the critical point, so a wave can be any width from one cell up. But how close the net sits is a cost per cell, which the axioms don't set, so it is one unproven knob for every mass. Near it, mass ratios no longer depend on that knob, but the only one found is 2: the lightest heavier state is two clock waves side by side, not a new particle. The dial k and axiom 5's memory dial set no mass at all.**

![Four panels. 1: how much two planes of clocks still agree against their distance, on a log scale, for temperatures 2.30 to 3.20: straight lines, falling more slowly nearer the critical point. 2: the clock wave's mass against the distance above the critical point, on log axes: four points on a line falling as that distance to the power 0.63, from 1.1 (under a cell wide) down to 0.25 (four cells wide), heading for zero. 3: frequency against wave number with axiom 5's memory dial fading: long waves stop at zero frequency below a wave number of 0.1, with no gap, beside an unproven knob's size waves that start at 0.45. 4: the lightest charge-2 state's mass in units of the charge-1 mass, read at distances 1 to 5 cells: about 2.1 falling to 1.9, on the line at 2; the leptons would need 16.8 or 206.8](figures/sc1_a_scale.png)

## The journey

**1. What could set a scale?** The net has a cell (one length) and a link's cost (one energy). A third number is needed to make a length in between. Reading the axioms page again, three candidates: the dial k (axiom 1), the memory dial μ = e^(−γΔt) that axiom 5 brings with x = 2, and the temperature of the clock net, which the critical-point page found the net settles to by itself ([4.4.29.33](../../4_4_29_33__critical-point/README.md), C84).

**2. The dial k (A1).** Change k to c·k and every a to a/c: every slope 1 + k·a stays exactly the same, and so does every composed slope (checked to rounding). Anything written in slopes can't see k, so k sets no length and no mass (as in C87). **Ruled out.**

**3. The memory dial (A2).** With fading, a clock wave obeys θ'' + γ·θ' = ∇²θ. Short waves still ring; long waves, below a wave number of γ/2, stop ringing and just fade. That gives a length (2/γ, 10 cells for γ = 0.2), but it is a fading length, not a rest mass: the frequency still runs down to zero. And γ is a dial the axioms leave free. **Not a mass.**

**4. Closeness to the critical point (A3).** Above the critical point the clocks stop agreeing over long distances. The agreement between two planes of clocks falls off as e^(−m·distance), and m is a mass: the clock wave's rest mass, its inverse the wave's width. On a 16 × 16 × 48 net (a heat bath as the measuring tool only, as on 4.4.29.33.1), m is 1.11 at temperature 3.20, 0.81 at 2.80, 0.56 at 2.55, 0.42 at 2.40 and 0.25 at 2.30, a width of four cells. It falls as the distance above the critical point to the power 0.63 (the known 3D XY value is 0.67, from bigger nets nearer the point), so it runs to zero there: closer still, a wave is as light and as wide as you like. **That is a scale between the cell and the net.** But it is set by the temperature, a cost per cell, which the axioms don't fix. Below the critical point the waves are massless again (C89). So this gives one knob, unproven, shared by every mass.

**5. A ratio the knob can't change (A4).** Near a critical point, ratios of masses stop depending on how close you are: they are fixed numbers of the net's kind (universality). So this is where a knob-free mass ratio could come from. The heavier charge-2 state (clocks turned twice) was read at temperature 2.30 by starting two charge-1 waves together: its mass is 1.92 charge-1 masses, and far out its signal is what two waves that ignore each other would give (0.92 to 1.01 of it). So the lightest heavier state is two waves side by side, any binding under about 10%, not a new particle. The leptons would need 16.8 or 206.8. At 2.40 the two-wave signal sank into the noise past four cells, so that run is kept as a miss, not read. **No lepton ratio.**

## What it means

- There is a scale in the axioms' own net: the distance to its critical point. It can make a clock wave far wider than a cell, so masses far below the cell's own scale are possible in principle. That's the standard way a large gap between two scales can come from a net sitting near its critical point (a known idea, not ours).
- It needs one number the axioms don't give: how hot the net is, a cost per cell. The open question on the axioms page ("What puts the clock net at its critical point?") now matters for masses too.
- Near the critical point the knob-free ratios are counts of waves (2 for the charge-2 state), not the measured ratios.
- This page changes no axiom and no core result.

## Raw or unproven

No measured masses are fitted. The comparison with the lepton ratios uses the same numbers as 4.4.29.34 (tau raw, muon and electron read through quantum electrodynamics, unproven); nothing turns on them, since 2 is far from both.

## Assumptions

- The axioms as on docs/AXIOMS.md at Dec 2, read as on the critical-point pages: unit clocks, cost 1 − cos per link, a cubic grid with periodic edges.
- A3, A4: a heat bath (checkerboard Metropolis plus cost-keeping reflections) as a measuring tool only, 1000 sweeps to settle and 6000 to measure at each temperature; one run per temperature; masses read from the decay of plane-summed correlators at distances 1 to 4 (charge 1) and 2 to 6 (charge 2); Tc = 2.2018, the literature value for this grid.
- A2: the continuum-in-time form of the x = 2 update with fading, on the lattice's wave term.
- That the temperature is the net's only knob near its critical point is an assumption about which costs the axioms allow; other costs could add knobs.
- Nothing here is proved in Lean; every number is from the checks.

## Known vs new

- **Known:** the correlation length of the 3D XY model diverges at its critical point as t^(−ν), ν = 0.6717 (Campostrini et al. 2001); universal amplitude ratios near critical points (Privman, Hohenberg and Aharony 1991); a damped wave has no gap; small masses from closeness to a critical point (Wilson 1971).
- **Ours (reframing, a bound):** that within these axioms the only scale between a cell and the net is closeness to the critical point, set by a cost per cell they don't fix, and that its knob-free ratio for the charge-2 state is two waves, not a lepton ratio.
- Row C90 in [CLAIMS.md](../../../../../../docs/CLAIMS.md).

## Checks

`python3 runs.py` (about 11 minutes) writes `runs_results.json`; `python3 runs_pair.py` (about 5 minutes) writes `runs_pair_results.json`; `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_34__masses/4_4_29_34_1__a-scale/checks.py` (under a second) reads both and writes `checks_output.txt` and `results.json`; `python3 figure.py` redraws the picture.

## Sources

- M. Campostrini, M. Hasenbusch, A. Pelissetto, P. Rossi and E. Vicari, Phys. Rev. B 63, 214503 (2001).
- V. Privman, P. C. Hohenberg and A. Aharony, in Phase Transitions and Critical Phenomena, vol. 14 (Academic Press, 1991).
- K. G. Wilson, Phys. Rev. B 4, 3174 (1971).
