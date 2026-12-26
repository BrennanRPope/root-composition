# Why the held electron lasts, and what a decay looks like

**Tree [4.4.29.14-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md)

> **Questions (Dec 1, 2026).** Is radioactivity an orbit leaking out of its happy valley, with the half-life set by the edge's height? And does the electron last not because of a knot lock but because its charge is kept and nothing lighter carries it?

**Result.** The held electron lasts for the same reason the real one does: what it carries can't be thrown away, and nothing cheaper carries it. The rope keeps two whole-number counts, the turns in each coil, through splits and noise. Among every arrangement with the electron's counts (3, 3), the held electron is the cheapest, so it has nowhere to go. Heavier tangles do have a way down with the same counts, and they take it: a (2,2) left alone splits into two (1,1). Of the two ways out of the electron, losing a whole strand levels off, while splitting a strand and pulling half away keeps costing more, the same holding-in we saw for the quark. Under a small steady jiggle, the point model of the held electron decays like a radioactive atom: escape times follow a straight line on a log scale (one fixed half-life), and the half-life grows exponentially with the edge's height over the jiggle. Two misses are kept: there is no single "twist flip" path (beta decay), and the decay is thermal hopping over the edge, not quantum tunnelling.

![Price list for the electron's counts, the open channels, the two ways out, and survival curves under a jiggle](figures/sd1_stability_and_decay.png)

## What we measured

The rope is 4.4.29.13's suspect on the 61 x 61 grid of 4.4.29.10/11: two coils per point, ψ₁ stiff (λ = 8) and ψ₂ stretchy (λ = 1/4), one shared turn per link. A tangle is labelled by its turns (n1, n2). `checks.py` runs S1 to S6 (about 60 s).

| | Question | What came out |
|---|---|---|
| S1 | Are the turn counts kept? | Read on a circle of radius 11, the counts stayed (1, −1) while a (1, −1) split into (1,0) + (0,−1), and (2, 2) while a (2,2) split into two (1,1), with noise kicks every 500 steps. The pieces always add up to the counts. |
| S2 | Is the electron the cheapest state with its counts? | Yes. Held electron 18.23; three (1,1) far apart 19.01; (2,2) + (1,1) 20.39; one merged (3,3) 20.39; six half tangles 39.37. |
| S3 | Do heavier states have a way down? | Yes: (2,2) → (1,1) + (1,1) drops 1.38; (1,−1) → (1,0) + (0,−1) drops 3.55; a merged (3,3) → held electron drops 2.16. A (2,2) left alone really splits. |
| S4 | What does it cost to get out? | Losing a whole (1,1) strand: 0.36 at distance 10, levelling off (0.017 per unit at the end). Splitting a strand and pulling the half away: 1.62 and still rising 0.10 per unit. |
| S5 | Is there a half-life? | In the point model (4.4.29.12: three bodies in the tangles' fitted pull) under a heat-bath jiggle T, survival is exponential after a short lag: half-lives 872, 318, 139 at T = 0.04, 0.05, 0.065 (fit p = 0.98, 0.15, 0.12). In a separate scan, at T = 0.06 and 0.08, where the jiggle is close to the edge, the fit fails: escape is no longer a rare event. |
| S6 | Does the half-life grow with the edge? | Yes, exponentially: log half-life against 1/T has slope 0.19, against an energy edge of 0.288. The slope is lower than the edge because a body leaving has more room to move than one held (an entropy discount); that is standard in rate theory. |

## What it means for the hunt

- **The stability idea works.** In the rope the electron's "charge" is its pair of turn counts. Nothing with the same counts is cheaper, so it cannot decay, with no lock needed. This matches the textbook reason the real electron is stable: it is the lightest particle with its charge.
- **Radioactivity has a shape.** A held cluster with more energy than its edge leaks out at a fixed rate. The half-life is set by how high the edge sits above the jiggle. Heavier tangles that share counts with lighter pieces (S3) are the unstable ones.
- **The quark picture holds up.** Pulling half a strand out keeps costing more, so a lone odd strand can't be emitted. This is confinement-like, as in 4.4.29.11.
- **Beta decay is missing.** One strand can't flip a single twist, because that would change a count. In the real world a W boson carries the change away. The rope has no such carrier yet, so a beta-decay analogue would need a new piece.

## Forced fit

- **Tuned:** The point model's pull, the Morse curve fitted on 4.4.29.12, and the held electron's chosen stiffness pair.
- **Against:** A held electron that is the cheapest state with its counts and decays at a rate.
- **Where it broke:** At T = 0.06 and 0.08 the half-life fit fails, because escape is no longer a rare event.

## Assumptions

- The grid is finite and its edge is held fixed, which keeps the counts by construction at the box's rim. S1 checks that a circle well inside the box keeps them too. In infinite space the same holds because finite energy forces each coil's width to 1 far away, so its winding can't change. That is the standard topological argument.
- Energies use the relaxed, static rope. Tangles in S2 to S4 are held by pinning their cores, which adds about 0.2 compared with a free relax (18.41 pinned against 18.23 free for the held electron). So S2 and S4 compare pinned states with pinned states, and the held electron is checked free as well.
- "Three far apart" uses three times one tangle alone. A direct far-apart relax in the box gave 18.96 and was still drifting apart.
- S5 and S6 use the point model, not the field: three equal bodies in a Morse pull fitted to 4.4.29.10's pair energies. The jiggle is a classical heat bath with damping 0.05. Escape means one body is more than 12 from the centre.
- All of these are numerical checks. Nothing here is proved in Lean.

## Known vs new

- **Known:** stability from a conserved charge plus being the lightest state that carries it (the electron); topological winding numbers kept by vortices (Nielsen and Olesen 1973; the abelian Higgs model); exponential escape over a barrier with an Arrhenius rate (Arrhenius 1889; Kramers 1940); confinement of fractional pieces (flux tubes in QCD). Real radioactive decay is quantum tunnelling (Gamow 1928) or a weak-force change, not thermal hopping.
- **New (here):** that the suspect rope, built from the operation's coils, shows all four of these at once in one small model. That is a check on the suspect, not new physics.

## Files

`checks.py`, `checks_output.txt`, `results.json`, `figure_data.json`, `figures.py`, `figures/sd1_stability_and_decay.png`, `SHA256SUMS`.
