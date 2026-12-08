# A crowd of coils: empty space, tangles, and the pull between them

**Tree [4.4.29.4-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 16:20–16:23 (call): "see if we can have these helices creating a pressure with the crowding
> effect"; "the way the coils fit together might describe the material"; "empty space might be just all the coils
> lining up in the same direction"; and, of cords tangling behind a desk, "I'm wondering if matter is tangles".
> No new claims: the physics is known (it is the XY model and Ginzburg–Landau). Reading the operation's coils as the medium
> is ours.

## The result first

Put a crowd of the operation's coils side by side and charge each neighbouring pair the operation's misfit.

- **Coils all lined up behave like empty space.** That state costs nothing, it is the same everywhere, and gentle
  ripples run through it freely.
- **A misaligned spot with no net turn just smooths away.**
- **A tangle stays.** Here a tangle means coils that turn once going round a point. It carries a whole-number count:
  the same turn count that was charge in Bilson-Thompson's ribbons. Its size is set by the width dial.
- **Two tangles pull or push, and the force falls off with distance.** Opposite tangles attract and like ones repel.
  In a flat crowd the force goes as 1/d, the flat version of 1/r².

So matter as tangles holds up in this toy. **But the pull is charge-like, not gravity-like.** It depends on the sign,
and a mixed crowd cancels. Gravity would need the tangles' energy itself to pull, which is what general relativity
says energy does.

![Empty space and a tangle](figures/cc1_empty_space_and_a_tangle.png)

## The steps (checks.py, 6 of 6, about 2 s)

**The setup.** Each coil is the operation's arrow at k = i, u = width × e^(iθ), one per site of a flat grid. Two
neighbours pay the operation's misfit, 1 − Re(u_i ū_j). That is the cost of composing one coil with the other's undo, and
it is zero only when they point the same way. With all widths 1 this is the XY model of magnets and superfluids.

**K1. Lined up = empty space.** All coils lined up cost exactly 0, and every random jiggle costs something. A long,
gentle ripple costs almost nothing: the cost goes as (wavenumber)², 3.99 and 3.96 for each doubling. So waves cross the
aligned crowd with no threshold, as light crosses empty space.

**K2. An untangled spot isn't matter.** A misaligned spot with no net turn smoothed away under relaxation: its cost
went from 9.7 to 0.0003.

**K3. A tangle is stuck.** Coils turning once round a point (a vortex) kept that turn under the same relaxation. Every
loop round it still counts exactly 1 turn, because a whole number can't change smoothly. It can only change if the core
crosses the loop. Its cost grows as π ln R with the crowd's size R (slope 3.156 against π = 3.142), so its misfit
reaches out a long way.

**K4. Two tangles: force 2π/d, and the sign decides.**

- A +1 and a −1 tangle cost 2π ln d (slope 6.25 against 2π = 6.28), so they attract with force 2π/d.
- Two +1 tangles cost less the farther apart they are, so they push apart.
- The pull spreads round a circle, so in a flat crowd it falls as 1/d. In 3D, spreading over a sphere would give
  1/r², if the tangle were a point.

**K5. Gravity test, kept as a miss.**

- A clump of 400 same-sign tangles 200 away pulls with 12.6.
- A clump of 400 mixed-sign tangles pulls with only 0.18: they cancel, as charges do. Gravity never cancels.
- What every tangle does share, whatever its sign, is a positive misfit energy around it, falling as 1/r² (ratio 4.02
  between radii 8 and 16). If that energy pulled, all tangles would attract alike. The operation's misfit alone doesn't
  make it pull.

**K6. The width dial sets the tangle's size.** We let the widths change, with a cost for widths away from 1 (the
Ginzburg–Landau form, with healing length ξ). At a tangle's centre a coil can't point anywhere, so its width drops
to 0 (0.21 and 0.10 here) and recovers over a distance ξ. Doubling ξ nearly doubled the core: 2.15 to 3.98, a ratio of
1.85. So the turn count gives a tangle its charge and its pull, and the width dial gives it its size.

![Pull and size](figures/cc2_pull_and_size.png)

## Brennan's questions, answered as far as this goes

- **A pressure from crowding?** Lining up isn't an outward push: the misfit pulls neighbours into line, like
  stiffness. An outward push could only come from the cost on the width (crowding the same width). The operation doesn't
  set that cost's size or sign, so it's an input here, and we didn't measure a pressure.
- **Width or density?** The width sets the size of matter (the tangle's core). The turn count carries its charge and
  its pull.
- **Aligned coils as empty space?** Yes, in this toy (K1).
- **Matter as a defect where the alignment breaks?** Only defects with a net turn last (K2 against K3). Those are
  stuck, carry a conserved whole number, have a core and pull their neighbours (Volovik's picture of the vacuum).
- **Sticky pinballs?** Opposite tangles do clump. Known physics, not run here: when they meet they cancel (the turns
  add to zero), and a hot crowd makes them in ± pairs on its own (Kosterlitz and Thouless 1973).
- **Do crowded coils tangle?** In a flat crowd, tangles are these vortices. In 3D they become lines that can knot and
  link (Kelvin's vortex atoms; Faddeev and Niemi's knotted solitons in fields with three components). Undoing a knot
  needs two lines to pass through each other at a core where the width is zero. **That is where strands swap,** which
  ties to Brennan's braided helices. Not tested yet.

## Negative results, kept

- **The pull is charge-like.** Mixed signs cancel (K5), so this is electromagnetism's pattern, not gravity's.
- **Flat only.** The force is 1/d. A true 1/r² needs a point tangle in 3D, which a single angle can't make (in 3D its
  tangles are lines). A three-component field can (a hedgehog), but that is not the operation's arrow.
- **No pressure measured.** The outward push needs an input the operation doesn't fix.

## Forced fit

- **Tuned:** The width cost (|u|² − 1)²/(2ξ²) in K6, put in by hand; the operation gives the misfit between coils, not this term.
- **Against:** Coils that keep width 1 far from a tangle, the standard Ginzburg–Landau choice.
- **Where it broke:** The crowd still gives no gravity (K5, kept as a miss) and no outward pressure, which needs an input the operation doesn't fix.

## Assumptions

- A flat square grid with nearest-neighbour misfit, and relaxation by steepest descent (no time evolution).
- In K3, K4 and K6 the crowd's edge is held fixed, standing in for the rest of the crowd. K4 uses the exact
  continuum two-tangle pattern in a large grid, without relaxation.
- In K6 the width cost (|u|² − 1)²/(2ξ²) is put in by hand; the operation gives the misfit, not this term.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Aligned phases, gapless ripples, vortices with cost π ln R, force 2π/d, ± pairs | known: XY model; Kosterlitz and Thouless 1973 |
| Width zero at a vortex core over the healing length | known: Ginzburg–Landau; Abrikosov 1957; Gross–Pitaevskii |
| Empty space as an ordered medium, particles as its defects | known: Volovik, *The Universe in a Helium Droplet* (2003) |
| Defects as curvature and torsion | known: Kleinert; Katanaev and Volovich 1992 (not tested here) |
| Knotted vortices and solitons | known: Kelvin 1867; Skyrme 1961; Faddeev and Niemi 1997 |
| Gravity from crowds | known: Jacobson 1995; Verlinde 2011 |
| The operation's misfit 1 − Re(u_i ū_j) as the crowd's cost; the vortex's turn count as Bilson-Thompson's charge | reframing (ours) |

## Files

- `checks.py` (K1–K6, about 2 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/cc1_empty_space_and_a_tangle.png`, `figures/cc2_pull_and_size.png`
- `SHA256SUMS`
