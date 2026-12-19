# Masses: does the clock net give anything a definite mass?

**Tree [4.4.29.34-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 6.2 (the granularity dial)

> Brennan, Dec 2, 2026, answering "Start on masses next?": "Start masses". Background: the hunt has a particle list from the operation's tangles (charges and colours, [4.4.29.7](../4_4_29_7__particle-list/README.md)) and found that their widths are unproven ([4.4.29.33.1](../4_4_29_33__critical-point/4_4_29_33_1__free-sizes/README.md), [4.4.29.33.2](../4_4_29_33__critical-point/4_4_29_33_2__size-knob/README.md)). A mass is rest energy, and its price at a place is that place's clock rate (C70), so the first question is whether the axioms fix any rest energy at all.

**Result. No. Nothing in the axioms gives anything a definite mass yet. A lone kept turn (a charge) costs more the bigger the box it sits in, without limit, so it has no mass of its own. A turn with its opposite has a finite cost, but any cost at all, set only by how far apart they sit. The clock's own waves are massless: they have no lowest frequency. A rest mass for waves, and a width for particles, both come only from the unproven size-holding knob. The only numbers the axioms fix without a knob are squared turn counts, and the measured lepton ratios aren't squares: both miss by about 5%. So there are no mass predictions to compare with experiment yet.**

![Four panels. 1: a lone kept turn's cost against the size of its box, from 16 to 256 cells, on the line π times the log of the box: it never levels off. 2: a turn and its opposite turn, their cost against their distance, on the line 2π times the log of the distance: every cost is possible. 3: frequency against wave number: turn waves start at zero frequency; size waves start at 0.45 or 1.0, set by the unproven knob 0.1 or 0.5. 4: on a log line of mass ratios, the squared counts 1, 4, 9 and up, with the measured muon over electron ratio 206.77 between 196 and 225 and the tau over muon ratio 16.82 just above 16](figures/ms1_masses.png)

## The journey

**1. What a mass is here.** A mass is energy that stays put. The axioms' energy is the cost of clocks that don't agree with their neighbours (axiom 3), and its price at a place is the clock rate there (C70). So a particle's mass is the agreement cost it carries, and a wave's mass is its lowest frequency (a wave with a rest mass can't oscillate slower than that). The page asks of each: does anything in the axioms fix it? The net is the critical-point page's: unit clocks, cost 1 − cos of each neighbour's turn difference, lossless motion (the log reading its last two entries, axiom 5).

**2. A lone charge (M1).** A kept turn is the hunt's charge: going round it, the clocks turn once. On a slice through a straight kept turn, relaxed in boxes of 16 to 256 cells, the cost grows by 2.18 to 2.19 every time the box doubles, which is π·ln 2: the cost is π times the log of the box. It never levels off, so a lone charge has no mass of its own. Its cost belongs to the whole net, out to the nearest opposite charge. **No definite mass.**

**3. A charge and its opposite (M2).** With an opposite turn nearby, the far clocks agree again and the cost is finite: 11.7 at a distance of 2 cells, 16.5 at 4, 21.0 at 8, 25.5 at 16, 29.6 at 32, on the line 2π·ln(distance). Every distance is allowed, so every cost is: a continuum, with no preferred mass. (Left alone, the pair pulls together and unwinds; it was held here to read its cost.) **No preferred mass.**

**4. Wave masses (M3).** Small waves on a ring of 256 clocks, run with the lossless motion. Turn waves have frequency 0.0245, 0.0489 and 0.0981 at the three longest wavelengths, falling to zero: no lowest frequency, so they are massless. Size waves exist only once clock sizes are free and the unproven size-holding cost is added (4.4.29.33.1), and then their lowest frequency is √(2·knob): 0.447 for knob 0.1 and 1.000 for 0.5, as measured. If the clock's size is its rate, as gravity reads it, the knob must be zero (4.4.29.33.2), and then nothing has a gap at all. **A rest mass only from the unproven knob.**

**5. The only knob-free numbers (M4).** The net has one length (the cell) and one energy (a link's cost). Distances and box sizes are free, and the dial k scales out of every cost written in slopes (C87). What is left is whole counts: n turns round the same place cost n² times one turn far out (box growth 2.18, 8.72, 19.62 for n = 1, 2, 3, ratios 4.000 and 8.999). So if heavier particles were more turns, their mass ratios would be squares. The measured ratios aren't: the muon is 206.77 electrons, between 14² = 196 (5.2% low) and 15² = 225; the tau is 16.82 muons, near 4² = 16 (4.9% low). And more than one turn in one place splits anyway (4.4.29.14). **Ruled out.**

## What it means

- The axioms fix no mass. Charges' costs belong to the whole net, pairs can have any cost, the clock's waves are massless, and every gap or width found so far is the unproven knob's.
- This is the same wall as the width question, seen from the energy side: something has to set a scale between the cell and the box, and nothing in the axioms does.
- There is nothing yet to test against measured masses. The page lists the measured ratios with how each was read, ready for when something does predict one.
- This page changes no axiom and no core result.

## Raw or unproven

- **Tau mass (1776.86 MeV, PDG 2022):** from where electron–positron collisions start making tau pairs, read with kinematics: raw enough to use.
- **Muon mass (CODATA 2018):** from muonium spectroscopy, read through quantum electrodynamics: **unproven**.
- **Electron mass (CODATA 2018):** from bound-electron g-factors in Penning traps, with a quantum electrodynamics correction: **unproven** (lightly).
- No ratio here depended on the borrowing: squared counts miss both lepton ratios by about 5%, far more than any of these uncertainties.

## Assumptions

- The axioms as on docs/AXIOMS.md at Dec 2, read as on the critical-point pages: unit clocks, cost 1 − cos(turn difference) per link, lossless motion.
- M1, M2, M4: slices through straight kept turns, square boxes with their edge clocks held at the turns' own pattern; relaxed by L-BFGS; in M2 the four clocks round each core are also held, or the pair unwinds.
- M3: a ring of 256 clocks, waves of amplitude 10⁻⁴; size waves use the unproven λ/4·(|ψ|² − 1)² of 4.4.29.33.1; lowest frequency read by taking the lattice wave term 4 sin²(q/2) off ω² at the three longest waves.
- M4: "heavier particles are more turns" is one reading among others; the measured ratios are CODATA 2018 and PDG 2022.
- Nothing here is proved in Lean; every number is from the checks.

## Known vs new

- **Known:** a 2D vortex's energy grows as π·ln(size) and a vortex pair's as 2π·ln(distance) (Kosterlitz and Thouless 1973); the phase mode of a broken U(1) is massless and the amplitude mode has mass √(2λ) (Goldstone 1961; the Higgs mode); far-field energy of winding n goes as n².
- **Ours (reframing, a bound):** that within these axioms no mass is fixed, every gap and width so far coming from the unproven knob, and that the axioms' only knob-free mass numbers, squared counts, miss the measured lepton ratios.
- Row C89 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_34__masses/checks.py` (about half a minute) writes `checks_output.txt` and `results.json`; `python3 figure.py` redraws the picture.

## Sources

- J. M. Kosterlitz and D. J. Thouless, J. Phys. C 6, 1181 (1973).
- J. Goldstone, Nuovo Cimento 19, 154 (1961).
- E. Tiesinga, P. J. Mohr, D. B. Newell and B. N. Taylor, CODATA 2018, Rev. Mod. Phys. 93, 025010 (2021).
- R. L. Workman et al. (Particle Data Group), Prog. Theor. Exp. Phys. 2022, 083C01 (2022).
