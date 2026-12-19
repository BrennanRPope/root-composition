# Does the operation fix how many states each step holds? (Nov 28, 2026)

**Tree [4.4.14-X](../../../../docs/TREE.md)** · dead end, kept · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_9__g-dial/`, which found no dial fixes the entropy per area
and that a step length only fits G. Question: does the operation fix D, the number of states each step holds, the piece
that would turn this into a prediction of G?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **7 of 7 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) st1 to st3. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**No, the operation doesn't fix D, and even a fixed D wouldn't predict G. But D wouldn't be invisible: it would show up in how black
holes ring, at frequencies that need no step length at all.** That's a lead worth following on its own merits, because it turns
the chain's count into something a gravitational-wave detector could in principle see.

1. **The operation's counting picks nothing (H1).** At k = 1 the operation multiplies state counts, (D₁ − 1)∘(D₂ − 1) = D₁D₂ − 1, and
   its unlift adds the entropies ln D. That works for every D, so no count is special.
2. **The turn chain gives a menu, not a number (H2).** The d = +1 chain closes for any number of steps. Only if the steps sit
   on a regular lattice are the turns limited, to 1, 2, 3, 4 or 6 (the crystallographic restriction). The other dials
   (t, s, q, r, p) are continuous settings and pick no count.
3. **A fixed D sets the step, not G (H3, H4).** With entropy = area/4G (made automatic by counting fields, `../4_4_9__g-dial` F4),
   D states per step means each step covers 4 ln D Planck areas. Every D from 2 to 10 matches G exactly with its own step,
   1.7 to 3.0 Planck lengths. Two unknowns, one measured number: G stays the unit.
4. **Where D would show (H5, H7).** A non-spinning black hole's area could only change in jumps of 4 ln D Planck areas, so it
   could only take in or give out energy in evenly spaced lines, ωM = n·ln D/8π (Bekenstein–Mukhanov 1995). For D = 2 the
   first line is at 0.028 and for D = 3 at 0.044, well below the main ringing tone at 0.374 that LIGO sees. The step length
   drops out entirely.
5. **Hod's hint (H6).** Very high overtones of a non-spinning black hole's ringing tend to ωM = ln 3/8π (Hod 2000; Motl 2003),
   exactly the D = 3 line. 3 is on the lattice menu, but nothing in the axioms picks it over 2, 4 or 6, and the match fails for
   spinning black holes, so treat it as a hint, not support.

**Is D a new dial?** It's a count, not one of the seven. The nearest is s (height), but s counts how many times the operation is
applied, not states per step. Left free, D doesn't earn its place through G. It would earn it through black holes: one D fixes
a whole ladder of lines, so fitting it to one line predicts all the rest.

## Pictures

![No pick](figures/st1_no_pick.png)

*Figure 1. a: the operation's counting at k = 1 works for every number of states D; no bar is special. b: the turn chain closes for
every number of steps N (grey and magenta); on a lattice only 2, 3, 4 and 6 fit (magenta).*

![Every D fits](figures/st2_every_D_fits.png)

*Figure 2. Every count D matches G exactly, each with its own step length in Planck units, so a count alone can't predict G.*

![Black hole lines](figures/st3_black_hole_lines.png)

*Figure 3. Where the count would show: a non-spinning black hole could only take in or give out energy in evenly spaced lines
ωM = n ln D/8π (green for D = 2, magenta for D = 3), below its main ringing tone (blue). Red star: Hod's high-overtone limit,
ln 3/8π, which lands on the first D = 3 line.*

## Checks

| # | Check | Result |
|---|---|---|
| H1 | k = 1 multiplies counts and adds ln D for all D from 2 to 20 | pass |
| H2 | turn chain closes for every N; lattice allows only 1, 2, 3, 4, 6 | pass |
| H3 | with S = A/4G, a step's area is 4 ln D Planck areas | pass |
| H4 | every D from 2 to 10 fits G with its own step (1.67 to 3.03 ℓ_P) | pass |
| H5 | black-hole lines at ωM = n ln D/8π | pass |
| H6 | ln 3/8π = 0.0437 is the D = 3 line | pass |
| H7 | lines sit below the main tone 0.374; they meet only at D ≈ 1.2 × 10⁴ | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Black-hole area in equal steps, lines at ωM = n·α/32π | known | Bekenstein 1974; Bekenstein–Mukhanov 1995 |
| High-overtone ringing tends to ln 3/8π | known | Hod 2000 (proposed); Motl 2003 (proved) |
| ln 3 doesn't carry over to spinning black holes | known | Berti, Cardoso and others, 2003–04 |
| Testing area steps with LIGO–Virgo ringdowns | known | Foit–Kleban 2019; Agullo et al. 2021; Laghi et al. 2021 (no sign so far; not re-read here) |
| Crystallographic restriction 1, 2, 3, 4, 6 | known | classical (Barlow, 19th century) |
| Reading the operation at k = 1 as counting states | known math, the repo's framing | Tsallis composition; `../../4_5_1__bridges-study/` |
| The chain's states per step set black-hole lines, not G | **new here; this reading not lit-checked** | tally U21 |

Not a unification. D was checked against the seven dials: it is none of them.

## What would fix D

Something in the axioms that makes one count the only consistent one, for example a requirement that the chain's steps tile
space (which gives the menu 2, 3, 4, 6) plus one more condition that picks a single entry. Nothing found here does that.
