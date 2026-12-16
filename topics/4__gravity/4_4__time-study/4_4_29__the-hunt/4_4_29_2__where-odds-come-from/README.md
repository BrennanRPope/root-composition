# Where quantum probability comes from, and why information would share the root

**Tree [4.4.29.2-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 16:13: "How does probability work at its core? ... I'm trying to figure out a physical reason
> for probability", and "probability and information would be from that same physical reason". Kept short on purpose.
> No new claims: everything here is known physics, plus our reading of how it fits.

## The result first

Of the main accounts, the one that fits what we already have is the **pilot wave**. A real particle is steered by
its wave along the probability current, which is our "pull of probability". There:

- **The odds are not knowing where the particle started.**
- **The particle's own motion mixes that ignorance until it spreads like |ψ|².**
- **The same mixing wipes out what was known about the start, so information comes from the same root.**

It is deterministic underneath, as Brennan wants. Its costs are kept below: it is nonlocal, it needs a preferred way of
slicing time, and it still assumes a smooth start.

And Brennan's hunch that "we're starting to sound like the dials in our law" holds. At k = i the operation has two dials:

- **the width:** it sets the odds (width²) and the information (−2 × log of the width);
- **the angle:** it only matters when two arrows are added (interference).

The Bloch helix of a qubit can be drawn with the operation on the complex dial.

![Odds from not knowing where it started](figures/wo1_odds_from_the_start.png)

## The main accounts

| Account | The physical root of the odds | How information comes from the same root | Fit with what we have |
|---|---|---|---|
| **Pilot wave** (de Broglie 1927; Bohm 1952; Dürr, Goldstein, Zanghì 1992; Valentini 1991) | A real particle we can't know the start of; its wave steers it | Information is the gap between what we know and \|ψ\|²; the same steering mixes it away (Valentini's H-theorem). Erasing a record costs kT ln 2 (Landauer) | **Best.** Its steering velocity is our pull (C65; check P3). It is deterministic, and collapse is a record written, as on 4.4.28 |
| **Collapse** (Ghirardi, Rimini, Weber 1986; Pearle 1989; Diósi–Penrose) | Truly random collapse events, from noise or gravity | Each collapse writes a record and gives off a little heat | Matches collapse as a log write (4.4.28), but the randomness is basic, not deterministic, and a collapse on one cell is ruled out (C64) |
| **Many worlds** (Everett 1957; Deutsch 1999; Wallace 2012) | No randomness; branch weights \|ψ\|² | Branch entropy, entanglement | Deterministic but has no single log. Brennan sets it aside |
| **Envariance / quantum Darwinism** (Zurek 2003–2005) | The symmetry of a system entangled with its surroundings fixes equal odds | Records copied many times into the surroundings | Good on "information is records", but still needs the branching |
| **Ignorance, classical** (Laplace; Gibbs) | Not knowing the exact start | Shannon/Gibbs entropy of what we don't know | Right root, but it can't make interference: it has no angles |
| **QBism** (Fuchs, Caves, Schack 2002) | An agent's degrees of belief | Belief updates | No physical root, so it fails the hunt's noun rule |

## What we checked (checks.py, 5 of 5, about 45 s)

**P1. The odds are where it started.** Two slits. We started 300 particles spread like |ψ|² and steered each along
the current (velocity = current ÷ density). Each landed spread like |ψ|² later, to within 3e-4 of a particle's share,
and no two paths crossed. So which band a particle lands in was set by where it began (panel a above).

**P2. The same flow makes the odds and wipes out the information.** In a box whose wave has 16 modes, we started
4,000 particles spread evenly, which is the wrong spread. The same steering mixed them toward |ψ|² (panel b). The
information gap H, what the crowd still "knows" beyond the Born odds, fell from 0.33 to 0.07 by time 4π (panel c).
The floor for this many particles is 0.008, so mixing wasn't finished.
**Miss, kept:** plain Shannon entropy fell here rather than rose, because an even start already has the most. The
right measure is the gap from |ψ|², which is what Valentini uses.

**P3. The steering is our pull.** For two readings, the flow of odds is W|a||b| sin(phase gap), the same formula as
4.4.28.1 (error 4e-12).

**P4–P5. The operation's two dials** ([wo2](figures/wo2_law_dials.png)). Under u = 1 + k·a the operation is multiplication; at
k = i the lift is an arrow.

- **Along one path,** widths multiply and angles add (error 1e-15). The odds are width². The information
  log(1/p) = −2 × log(width) adds step by step.
- **Composing one step with itself over and over** traces each reading's coil. With width exactly 1 it is a pure
  turn. With width below 1 it spirals in, and the information climbs by the same amount every step.
- **Two readings built this way make the Bloch helix.** Their angle gap climbs at the energy gap (1.3) while the
  height stays fixed.

**What the coordinator told Brennan, corrected.** For one reading's arrow, "the width sets the odds" is right. For
the Bloch helix of the whole qubit it is not:

- the Bloch helix's **height** carries the odds (0.64 against 0.36 here);
- its **width**, 2|a||b|, carries the size of the pull (the same quantity as the triangle's area on 4.4.29.1).

Angles matter only when two arrows are added. The interference term is 2|a||b| cos(gap) (error 0), and there
information doesn't simply add.

![The operation's two dials](figures/wo2_law_dials.png)

## The clue this adds

**Clue 10: its odds are not knowing where it started; its own motion mixes them into |ψ|², and that same mixing
erases what is known about the start.** Known physics (pilot wave, Valentini). As a property of the elephant it is
open, and the suspects haven't been scored against it yet.

## Negative results, kept

- **Nonlocal.** In the pilot wave, one particle's steering depends on distant ones at once. Bell's theorem says any
  deterministic account must be.
- **A preferred slicing of time.** The steering needs one, which clashes with relativity's freedom to slice.
- **The odds still rest on the start.** Relaxation to |ψ|² assumes the start has no fine structure finer than the
  mixing can reach.
- **Shannon entropy can fall (P2).** Information has to be measured against |ψ|².

## Assumptions

- ħ = m = 1. One particle per wave (no interactions between the 4,000). Box modes have equal sizes and random
  phases, as in Valentini and Westman (2005).
- The pull of probability is put in as mixing at a set rate (as on 4.4.28.1).
- Checked numerically only. No Lean.

## Known vs new

All six accounts and their roots are known (sources in the table). Relaxation and equivariance are known (Valentini
1991; Valentini, Westman 2005; Dürr, Goldstein, Zanghì 1992). The operation's dials at k = i are ours: the lift as an arrow
was on 4.4.28; building the Bloch helix from it, and information as −2 log(width), are reframings of known facts. The
fit ranking is our judgment.

## Files

- `checks.py` (P1–P5; slow, about 45 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/wo1_odds_from_the_start.png`, `figures/wo2_law_dials.png`
- `SHA256SUMS`
