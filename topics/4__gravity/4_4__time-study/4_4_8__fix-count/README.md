# Does anything in the theory force the number of states per step? (Nov 28, 2026)

**Tree [4.4.8-X](../../../../docs/TREE.md)** · dead end, kept · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_11__ligo-check/`. The black-hole lines become the theory's own
prediction only if something in the theory fixes D, the number of states per step. This page tests for such a fix. Nothing here is tuned
to 2 or 3.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (numpy). Numbers in
[`results.json`](results.json). Picture: [`figures/fc1_structures.png`](figures/fc1_structures.png). Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Nothing in the theory forces one count. Three structures allow any count, one allows none, and the two that do give a number
disagree: i in each step gives 4, the d-flip gives 2.** Picking either would be a choice, not a derivation.

| Structure | What it says about D | Check |
|---|---|---|
| −1/k point | swallows everything; in count terms it is D = 0, the end of information | M1 |
| k = 0 additivity | entropy ln D adds for every D | M2 |
| d = +1 circle | closes for any number of steps | M3 |
| the circle on a lattice | a menu, 1, 2, 3, 4, 6 (2D and 3D alike) | M3 |
| i in each step | comes back after 4: gives 4 | M4 |
| the d-flip (i turns d into −d) | comes back after 2: gives 2 | M4 |
| Klein bottle / torus | ground states N² or N·gcd(2, N) for a chosen group Z_N: follows the choice | M5 |

All the specific counts (2, 3, 4, 6) give area steps 2.8 to 7.2 Planck areas, inside today's LIGO–Virgo range (M6), so the
data can't choose either.

## What would force it, and would it earn its place?

The missing ingredient is a **rule tying a step's number of states to a symmetry of the step**, for example "a step holds as
many states as it takes its own phase to come back around". With i that rule gives D = 4 and an area step of 4 ln 4 ≈ 5.5
Planck areas, one number checked against every black hole. It isn't a dial (it has no setting to turn); it's a new postulate.
It would earn its place only if it came with a reason to prefer i's orbit over the d-flip's, and today it doesn't. Loop quantum
gravity hit exactly this ambiguity (spin ½ giving 2 states versus Dreyer's spin 1 giving 3), so this is a known kind of fork.

## Does it open a lead?

Not yet. It narrows the question to one sharp item: find a principle in the axioms that makes i's orbit, or the d-flip's, the count
of states per step. Until then the black-hole lines stay the known Bekenstein–Mukhanov form rather than the theory's own prediction.

![Structures](figures/fc1_structures.png)

*Figure 1. Each structure and the counts it allows, placed on the area-step axis (α = 4 ln D). Grey bars: any count. Magenta:
specific counts. Red cross: no positive count. Blue band: today's LIGO–Virgo range.*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Crystallographic restriction 1, 2, 3, 4, 6 | known | classical |
| Ground-state count |H1(M; Z_N)| on torus and Klein bottle | known | Kitaev 2003 (toric code); standard topology |
| The spin-½ vs spin-1 fork for black-hole entropy | known | Ashtekar et al. 1998; Dreyer 2003 |
| Testing the theory's own structures for a forced count | **new here; reading not lit-checked** | tally U24 |

Not a unification. No new dial; the candidate rule is a postulate, not one of the seven.
