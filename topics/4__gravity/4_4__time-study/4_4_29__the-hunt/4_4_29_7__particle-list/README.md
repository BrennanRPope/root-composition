# The particle list: do the operation's tangles give Bilson-Thompson's particles?

**Tree [4.4.29.7-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 17:55: "wow. I would actually want to try all three." This is the third: do tangles of the
> law's coils give the ribbon model's particles ([4.4.29.3](../4_4_29_3__braided-ribbons/README.md))? It uses the flat
> crowd ([4.4.29.4](../4_4_29_4__crowd-of-coils/README.md)) and the 3D result
> ([4.4.29.6](../4_4_29_6__tangles-in-3d/README.md)). No new claims; one candidate is noted below.

## The result first

**The charges and the rule come out; the binding doesn't.**

- **The list comes out, with its rule explained.** Read each helon's twist as a tangle of the operation's coils (one turn,
  charge 1/3). Opposite tangles attract and annihilate in the crowd. So a triplet that mixes + and − turns decays,
  keeping its charge, and what survives is exactly Bilson-Thompson's 15 states: the first generation, charges in
  thirds, quarks in three colours. The 2005 paper had to assume that "no mixing" rule; here the crowd's own pull
  gives it.
- **Colour and the electron's twist are one turn of the triplet.** Turning the joined ends by a third is the colour
  turn, and three colour turns add one turn to every strand: the electron's whole charge. The operation's moving dial
  (C68) reads that as −1.
- **Miss: nothing holds a particle together.** An electron's three helons turn the same way, and like tangles push
  apart. In the ribbon model the triplet is held by its joined ends, and the operation's crowd has nothing that joins them.
  This is the size problem of 4.4.29.6 again: the operation gives charge and colour, but not what binds or sizes a
  particle.

![The particle list](figures/pl1_the_particle_list.png)

## The steps (checks.py, 5 of 5, about 1 s)

**L1. The bookkeeping.** Three strands, each turning −1, 0 or +1 whole times, make 27 triplets, 12 of them mixed.
Cancel opposite turns in pairs and every mixed triplet lands on an unmixed one with the same charge, while the
unmixed ones can't change. The 15 survivors carry charges −1 (1 state), −2/3 (3), −1/3 (3), 0 (1), +1/3 (3),
+2/3 (3), +1 (1). In the ribbon model these are the electron, the anti-up, the down, the neutrino, the anti-down, the
up and the positron, with the quarks in three colours (panel a).

**L2. Opposite tangles do annihilate.** A +1 and a −1 tangle started 8 apart in the crowd attracted and were both
gone within 250 steps.

**L3. So a mixed triplet decays.** A +1, −1, +1 row lost the −1 and one +1 together. One +1 was left: charge 1/3
kept, mixing gone (panel b).

**L4. Miss: an electron's tangles fly apart.** Three −1 tangles started 3 apart spread out steadily, from a spread of
2.9 to 32.8, until the held edge stopped them (panel c). Nothing in the crowd binds like tangles.

**L5. Colour and the electron's twist, through the operation's moving dial.** On Burau's dial, where each crossing is a law
step on the passed strand's dial (C68), take t = e^(iπ/3). The colour turn s₁s₂ acts as e^(−iπ/3) on one mode and −1
on the other. Three colour turns, the full twist, give exactly −1 on both. Turning the joined ends once is the full
twist plus one turn on every strand, a known fact about framed braids. So the electron's whole twist (charge ±1) is
the triplet turned once, and the operation reads it as the sign −1.

## What this says to a follow-up question

**Do the operation's tangles give the particles?** The labels, yes:

- **charge** is the tangles' turn count, in thirds;
- **colour** is a third of a turn of the triplet;
- **the 15 states** are what survives once opposites annihilate.

The objects, no. The operation's tangles don't hold three strands together, and (4.4.29.6) a tangle of one coil can't keep
a braid or a knot. A particle would need at least the pair of coils from 4.4.29.6, plus something that joins and
sizes it.

**Candidate, not filed as a claim:** "if helons are tangles of one coil, the ribbon model's no-mixing rule follows
from opposite tangles annihilating." It rests on the reading in the first assumption below, which is ours and loose.

## Negative results, kept

- **No binding** (L4): like tangles repel, so an electron's helons fly apart.
- **No braid protection:** one coil lets strands swap (4.4.29.6), so a fermion's braid wouldn't last.
- **Neutrino and antineutrino look alike** to the turn count (both 0). In the ribbon model the braid tells them apart.
- **No mass, no generations:** nothing here sets a size or a crossing number.

## Forced fit

- **Tuned:** The Ginzburg–Landau width cost for the annihilation runs, put in by hand.
- **Against:** Tangles that annihilate in pairs, as particles and antiparticles do.
- **Where it broke:** Nothing holds a particle together: an electron's three like tangles fly apart (L4).

## Assumptions

- A helon's twist is read as a tangle of the operation's coils: one whole turn per 2π twist (charge 1/3). In the ribbon
  model a twist of 0 is still a ribbon. Here a cancelled twist leaves no tangle at all. This reading is ours and loose.
- Annihilation is shown in the flat crowd (81 × 81, Ginzburg–Landau width cost put in by hand, edge held), not in a
  joined triplet.
- L5 uses the reduced Burau matrices (C68's setting). The framed-braid relation (end turn = full twist plus one turn
  per strand) is known and is not re-derived here.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Helons, triplets, 15 states, charges in thirds, colours; "no mixing" assumed | known: Bilson-Thompson 2005; Bilson-Thompson, Markopoulou, Smolin 2006 |
| Opposite vortices attract and annihilate; like ones repel | known: XY and Ginzburg–Landau vortices |
| Full twist Δ² = (s₁s₂)³, and turning the end disc adds framing | known: braid and framed-braid groups |
| Burau's full twist t³ | known: Burau 1936 |
| The no-mixing rule as opposite tangles annihilating | reframing (ours), loose, see Assumptions |
| The electron's whole twist as one turn of the triplet, read as −1 on the operation's moving dial | reframing (ours), with C68 |

## Files

- `checks.py` (L1–L5, about 1 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/pl1_the_particle_list.png`
- `SHA256SUMS`
