# Gravity from a tangle's energy: a pull that ignores sign, but no field

**Tree [4.4.29.5-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 17:55: "wow. I would actually want to try all three." This is the first of the three: can a
> tangle's energy pull everything alike, never cancelling, the way gravity does? It follows the crowd test
> ([4.4.29.4](../4_4_29_4__crowd-of-coils/README.md)), where the pull came out charge-like. No new claims: the physics
> is known (Ginzburg–Landau vortices). Reading it as a test of gravity from the operation's coils is ours.

## The result first

**Half yes, half miss.**

- **Yes: there is a pull that never depends on sign.** Every tangle thins the coils around it, by the same amount for
  a +1 or a −1 tangle. Every tangle is also cheaper where the coils are thin. So every tangle draws every other in,
  whatever their signs.
- **Miss: it isn't gravity.** The pull fades fast, about as 1/d² in energy where gravity's flat version would hold
  up as ln d. Worse, the thinning follows the coils' turning, not the tangles' energy. A +1 and a −1 together have
  positive energy (mass), but their thinning cancels far away.

So the operation's crowd gives matter mass, but that mass doesn't source a field. Gravity needs a field whose source is
energy itself, which is what general relativity's equation does and what Verlinde and Jacobson try to derive.

![A pull that ignores sign](figures/ge1_sign_blind_pull.png)

## The steps (checks.py, 5 of 5, about 8 s)

The crowd is 4.4.29.4's: the operation's coils u = width × e^(iθ) on a flat grid, neighbours paying the operation's misfit, and
widths away from 1 paying the Ginzburg–Landau cost with healing length ξ = 3.

**E1. Every tangle thins the coils round it, as ξ²/r², whatever its sign.** After relaxing, the thinning 1 − width²
at radii 10, 14, 20, 28 is 0.123, 0.055, 0.024, 0.0118, against ξ²/r² = 0.090, 0.046, 0.0225, 0.0115. The gap
shrinks from 37% to 2.4% (near the core the next term, about ξ⁴/r⁴, still shows). The +1 and −1 numbers agree to
every digit. The thinning is just the misfit energy around the tangle, scaled by ξ², so it is a property every tangle
has, like mass.

**E2. A tangle costs width² as much.** In coils of width 0.9 a tangle costs 0.81 of its full price, and at width
0.8 it costs 0.64. So a tangle is cheaper sitting in another tangle's thin patch.

**E3. So every tangle draws every other in.** Putting a second tangle's cost on top of the first one's thinning, the
energy drops as they near: −0.41 at distance 32, −4.5 at distance 8. It is the same for either sign. It falls as
d^−1.75, so the force goes about as 1/d³. In panel (c) the charge-like pull of 4.4.29.4 (2π ln d, for scale) is far
stronger and longer-ranged.

**E4. Miss: a neutral pair's thinning cancels far away.** Two +1 tangles thin the far coils as r^−2.00, like one
tangle of double turn. A +1 and a −1 thin them as r^−4.00: their turnings cancel from afar. But the pair's energy is
still positive (2π ln d, 4.4.29.4). The mass stays and the field that would carry its pull goes.

**E5. The crowd has mass but no field from it.** Fifty +1/−1 pairs, all pointing the same way (the worst case for
cancelling), have energy about 345. At distance 60 they thin the coils by 0.015, an eighth of fifty single tangles'
worth (0.125), and the thinning keeps falling as 1/r⁴. Newton's pull would be set by the clump's energy and add for
every pair.

## a follow-up question, answered as far as this goes

**Can a tangle's energy pull everything alike?** Each tangle's surroundings do pull every other tangle alike, by sign
(E1–E3). But the pull comes from the turning, not from the energy, so it cancels in a neutral crowd and fades fast
(E4–E5). It is closer to the van der Waals pull between neutral atoms than to gravity: always attractive, never
long-ranged.

**What would make it gravity.** The coils would need a second field, sourced by energy and spreading freely, with a
Poisson-type equation of its own (in 3D: 1/r² from spreading over a sphere, Brennan's clue 7). The operation's misfit doesn't
supply one. Three known places it could come from, none tested here:

- **The flow of the coils as a metric.** Sound in a flowing fluid moves as if in a curved spacetime (Unruh 1981;
  Visser 1998). Tangles in the crowd would feel that metric. But the flow round a tangle is first-order in the turning
  and has a sign, so it would bend paths by sign too.
- **Thermodynamics of the log.** Jacobson (1995) gets Einstein's equation from entropy carried by horizons. Verlinde
  (2011) gets Newton's pull from entropy on screens. Both need a count of the cells' states, which the hunt's log
  (4.4.25) could supply.
- **A spin-2 ripple.** In Volovik's helium picture, gravity comes from a different part of the medium than charge.
  The operation's coils would need a second kind of ripple.

## Negative results, kept

- **Short-ranged.** Energy ~ d^−1.75 (E3), against gravity's ln d in 2D.
- **Cancels in a neutral crowd.** The thinning tracks the total turning, so +1 with −1 fades as 1/r⁴ (E4, E5).
- **Mass without a field.** The crowd's energy is positive, but nothing in the axioms makes energy a source.
- **Flat only.** As on 4.4.29.4, a single angle in 3D makes lines, not points (that is the next round, tangles in 3D).

## Forced fit

- **Tuned:** The width cost (|u|² − 1)²/(2ξ²), put in by hand as on 4.4.29.4.
- **Against:** Coils that thin near a tangle and heal far away, so a tangle has a mass.
- **Where it broke:** The mass doesn't source gravity: the pull fades about as 1/d², and a neutral pair's thinning cancels far away (E4).

## Assumptions

- A flat square grid, nearest-neighbour misfit, and relaxation by steepest descent with the edge held fixed.
- The width cost (|u|² − 1)²/(2ξ²) is put in by hand, as on 4.4.29.4.
- E3 adds a test tangle's turning cost on top of a source tangle's relaxed thinning, rather than relaxing the two
  together. A full relaxation would also carry the charge-like 2π ln d pull, which is larger.
- E4 and E5 use the exact far-field turning of point tangles, not a relaxed crowd.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Width dips round a vortex as ξ²/r²; vortex energy scales with the density | known: Ginzburg–Landau; Gross–Pitaevskii; Pismen, *Vortices in Nonlinear Fields* (1999) |
| Vortices attracted to low-density spots (pinning) | known: vortex pinning in superconductors and superfluids |
| Sound in a flowing medium sees a curved metric | known: Unruh 1981; Visser 1998; Barceló, Liberati, Visser, *Analogue Gravity* (2005) |
| Gravity from thermodynamics or entropy | known: Jacobson 1995; Verlinde 2011 |
| Gravity and charge from different parts of an ordered medium | known: Volovik, *The Universe in a Helium Droplet* (2003) |
| Reading the sign-blind pull and its miss as a test of gravity from the operation's coils | reframing (ours) |

## Files

- `checks.py` (E1–E5, about 8 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/ge1_sign_blind_pull.png`
- `SHA256SUMS`
