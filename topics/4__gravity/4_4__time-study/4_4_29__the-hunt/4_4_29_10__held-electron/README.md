# A held electron: can three like tangles stay close without merging?

**Tree [4.4.29.10-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 18:42: "Yes, try it", to the offer to keep an electron's three tangles close without merging,
> so colour survives. It follows the stretchy rope ([4.4.29.8](../4_4_29_8__stretchy-rope/README.md)), where the
> three either merged into one (stretchy) or flew apart (stiff). No new claims: the physics is known (two-component
> superconductors, "type 1.5"). Reading the pair of coils as the operation's is ours.

## The result first

**Yes, with a pair of coils: one stiff, one stretchy.** Then an electron's three tangles hold together at a fixed
size and stay three.

- **Close in they push apart, far off they pull together.** So two like tangles have a favourite distance, about 3 to 4
  here. With one coil, or two coils equally stiff or equally stretchy, they only ever push or only ever pull.
- **The three settle at the same size from either side.** Started close, they spread out; started wide, they drew
  in. Both runs ended at a spread of 2.05 to 2.08 (a triangle with sides about 3.6), with three cores the whole time.
- **What each coil does.** The stiff coil keeps three separate cores and is back to full width between them. The
  stretchy coil stays thin over the whole cluster, like one shared bag round all three. The field still carries
  exactly three whole turns.

So the strands keep their identities, which is what colour needs. The pair of coils isn't new to the hunt: it is the
qubit's two, and the pair that held a knot in 3D ([4.4.29.6](../4_4_29_6__tangles-in-3d/README.md)).

![A held electron](figures/he1_held_electron.png)

## The steps (checks.py, 4 of 4, about 25 s)

**The setup.** As on 4.4.29.8, but each site carries two of the operation's coils, ψ₁ and ψ₂, each with its own
stretchiness (stiffness λ₁ and λ₂). They share one turn on every link. A tangle turns both coils once round the
same point. We used λ₁ = 8 (stiff) and λ₂ = ¼ (stretchy).

**Why it might work (known).** Each piece reaches out a set distance: the stiff coil's dip very little, the link
turns' field further, and the stretchy coil's dip furthest. The stretchy coil pulls like tangles together, and the
other two push them apart. If the pull reaches furthest and the push is strongest up close, the pair has a favourite
distance. Babaev and Speight (2005) found this in two-component superconductors and called it type 1.5.

**H1. A favourite distance.** We held two like tangles' cores at a set distance and let everything else relax.

| Distance | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| One stiff + one stretchy | +1.10 | +0.18 | −0.17 | **−0.17** | −0.10 | −0.04 | 0 |
| Both stiff | +1.87 | +0.71 | +0.17 | +0.04 | +0.01 | 0.00 | 0 |
| Both stretchy | −0.85 | −0.81 | −0.67 | −0.41 | −0.11 | +0.01 | 0 |

These are energies relative to far apart (panel a). Only the mixed pair has a dip, between 3 and 4. Both stiff only
repel, and both stretchy only attract, all the way to merging.

**H2. An electron's three tangles.** We started three like tangles close (spread 0.58) and, separately, wide (spread
3.0), then relaxed them for 8,000 steps. Close ones pushed out to 2.08 within 1,000 steps; wide ones drew in to 2.08
by 3,000 (panel b). They ended at 2.05 and 2.08, with three cores throughout. The final triangle's sides were 3.54,
3.64 and 3.64: the pair's favourite distance.

**H3. What holds them.** The stiff coil has three zero-width cores and is back to width 0.99 at the centre between
them (panel c). The stretchy coil is down to 0.18 there, one shared dip round all three (panel d). The field holds
3.0001 whole turns.

**H4. Miss: the coils must differ.** With both coils at the balance point of 4.4.29.8 (λ = 1), three tangles started
wide merged into one by 4,000 steps. The shared link turns now weigh twice against two coils, so the pair acts like a
stretchy rope. H1's controls show the other two cases: both stiff fly apart, both stretchy merge.

## What this means for the hunt

- **Binding and size, now with three strands kept.** 4.4.29.8 could size a tangle and bind like ones, but only by
  merging them. Here the cluster has a size set by the two stretchinesses, and its three strands stay apart.
- **Colour has somewhere to live.** The three cores are distinct, so "which strand is the odd one out" can mean
  something. The electron's three are alike, so this run doesn't test colour itself. A quark (two twisted strands and
  one untwisted) would need a strand that is a different kind of tangle, which isn't tried here.
- **The bag picture is only a picture.** The stretchy coil's shared dip looks like the bag of the MIT bag model of
  hadrons. We note the likeness; nothing here is quark physics.

## Negative results, kept

- **Equal coils fail (H4).** One coil, or two equal ones, can't hold three like tangles apart.
- **The inputs are three.** Two different stretchinesses and the link turns are all put in by hand. The operation fixes the
  misfit, not these.
- **Grid-limited.** Cores sit on grid points 0.5 apart, so the favourite distance is known to about one step (3 to 4),
  and the spread to about ±0.1.
- **Flat only, and no motion.** This is relaxation in 2D. Whether a 3D cluster of knotted lines holds the same way,
  and how it moves, is untested.
- **Colour itself untested** (see above).

## Forced fit

- **Tuned:** Two stiffness values, λ₁ = 8 (stiff) and λ₂ = ¼ (stretchy), and the link turns, all put in by hand.
- **Against:** An electron of three tangles that holds one size from any start.
- **Where it broke:** With equal stiffness (λ = 1) the tangles don't hold (H4); 4.4.29.15 found the operation gives only one stiffness, so the pair stays unproven.

## Assumptions

- Flat square grid, 61 × 61, spacing 0.5; steepest descent; the edge held at the starting pattern.
- Width costs (λ_a/8)(|ψ_a|² − 1)² put in by hand, with λ₁ = 8 and λ₂ = ¼; both coils have width 1 far away.
- A shared turn on every link with field cost ½(h²B)² (charge e = 1), as on 4.4.29.8.
- H1 holds the two cores at zero width on grid points; every other value relaxes.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Two-component Ginzburg–Landau with one field | known (e.g. Babaev 2002) |
| Type 1.5: like vortices attract far off and repel close up, forming clusters | known: Babaev and Speight 2005; Carlström, Babaev and Speight 2011; reported in MgB₂ by Moshchalkov et al. 2009 (debated) |
| Single-component type I / II and the balance point | known: Abrikosov 1957; Bogomolny 1976; Jacobs and Rebbi 1979 |
| Bag model of hadrons | known: Chodos et al. 1974 (an analogy only here) |
| The pair of coils as the qubit's two, holding an electron's three tangles with their strands kept | reframing (ours) |

## Files

- `checks.py` (H1–H4, about 25 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/he1_held_electron.png`
- `SHA256SUMS`
