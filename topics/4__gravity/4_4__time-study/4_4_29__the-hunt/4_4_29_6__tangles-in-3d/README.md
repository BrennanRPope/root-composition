# Tangles in 3D: one coil can't hold a knot, two coils can

**Tree [4.4.29.6-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 1, 2026, 17:55: "wow. I would actually want to try all three." This is the second: in 3D, do the operation's
> coils make knotted tangles, and where must strands pass through each other? It follows his hunch "I'm wondering if
> matter is tangles" (16:23) and the crowd test ([4.4.29.4](../4_4_29_4__crowd-of-coils/README.md)). No new claims:
> vortex rings, reconnection and Hopf solitons are known. Reading them through the operation's coils is ours.

## The result first

- **One coil can't hold a knot.** In 3D a tangle of one coil is a line, and a closed line has tension and shrinks.
  Two linked rings can't shrink away without crossing. They meet at a spot where the width is zero, swap strands,
  and the link is gone. **That zero-width spot is where strands swap,** and in one coil nothing stops it.
- **Two coils together can hold a knot.** Pair two of the operation's coils, the same pair that built the qubit's Bloch
  helix on [4.4.29.2](../4_4_29_2__where-odds-come-from/README.md). The pair's width is never zero, so there is no
  spot where strands can swap. Its knot count (the Hopf count) is a whole number that survives smooth changes.
  Inside it, each coil's own zero line links the other's once.
- **Miss: the knot has no size of its own.** With only the operation's misfit, a knot's energy grows with its size, so it
  shrinks. Faddeev and Niemi hold it open with an extra term the operation doesn't give.

So "matter is tangles" needs at least two coils per point, and something that sets a tangle's size.

![One coil unties](figures/td1_one_coil_unties.png)

## The steps (checks.py, 5 of 5, about 4 s)

The crowd is 4.4.29.4's, now in 3D: the operation's coils u = width × e^(iθ) on a 48³ grid, neighbours paying the operation's
misfit, widths away from 1 paying the Ginzburg–Landau cost (healing length 1), relaxed by steepest descent with the
edge held.

**T1. A lone tangle ring shrinks.** In 3D, coils turning once round a line make a tangle line, and it closes into a
ring. The ring moves inward by its curvature, so R² should fall at rate 2. It fell at rate 2.29 (the extra is the
log correction near the core), and the ring was gone by time 21.5. A lone loop is not a lasting particle.

**T2. Linked rings have to pass through each other.** Two rings, each through the other (linking number −1.0000 by
Gauss's integral), stayed two loops while they shrank toward each other. At time 3.1 they met and became one loop.
That is a reconnection: at the meeting point the width is zero, the strands swap, and the link is gone. The one loop
then shrank away.

**T3. Control: unlinked rings never touch.** The same two rings unlinked and stacked on one axis, at the same closest
distance of 2.5, stayed two loops. The gap only grew (2.55 to 5.62) until both vanished.
**Kept:** two unlinked rings side by side in one plane did merge, because their near sides point opposite ways and
opposite strands attract. So a link forces the crossing, but opposite strands that come close cross anyway. In one
coil, nothing protects a tangle.

**T4. Two coils hold a knot.** Pair two coils z₁, z₂ by Hopf's map (the pair's width √(|z₁|² + |z₂|²) is 1
everywhere). Its knot count, H = (1/4π²)∫ a·(∇ × a) with a = Im(z†∇z), is −0.942 on this grid, short of −1 because
the grid is coarse. After a smooth deformation it is −0.943. The count can only jump where the pair's width is zero,
and it never is. Inside, coil 1 has width zero on a circle and coil 2 on the vertical axis, and those two lines are
linked once: the knot is the link between the two coils' tangles.

**T5. Miss: no size of its own.** Without anything else, the pair's misfit energy grows in proportion to the knot's
size: 74.2 at size 1.5 against 131.3 at size 3 (ratio 1.77, against 2 for exact scaling; the box clips the larger
knot). So the knot shrinks to a point. This is Derrick's theorem. Faddeev and Niemi add a term with four derivatives
that sets a size, and the operation doesn't supply one.

![Two coils hold a knot](figures/td2_two_coils_hold_a_knot.png)

## What this says to Brennan's questions

- **Is matter tangles?** Tangles of one coil can't last: they shrink, and any knot or link undoes itself through a
  zero-width spot. Tangles of a pair of coils can carry a knot that can't be undone smoothly. So if matter is
  tangles, it needs at least two coils per point (a qubit's worth), plus something that sets its size.
- **Where must strands pass through each other?** At a spot where the width is zero. In one coil every tangle line
  is such a spot, so strands swap freely when they meet. In the pair there is no such spot.
- **Braids (4.4.29.3).** Bilson-Thompson's braids last only if strands can't swap. One coil lets them swap. The pair
  stops it, and so do the 2006 paper's noiseless subsystems, by a different route.

## Negative results, kept

- **One coil can't hold a knot or link** (T2, T3).
- **No size** (T5): a pair's knot shrinks without an extra term.
- **No dynamics**: we relaxed rather than evolving in time. In a real fluid, knotted vortices also untie by
  reconnecting (Kleckner and Irvine 2013), so evolving in time probably wouldn't change T2.
- **The trefoil was tried and not scored.** A trefoil tangle stayed one loop and shrank away. We had no clean knot
  measure for a shrinking voxel line, so we don't say whether it untied first.

## Forced fit

- **Tuned:** The width cost, put in by hand, and a second coil so the pair can hold a knot in 3D.
- **Against:** A knot that holds in three dimensions.
- **Where it broke:** The knot has no size of its own and shrinks to a point (T5, Derrick's theorem); a size needs a four-derivative term the operation doesn't supply.

## Assumptions

- A 48³ grid, misfit between nearest neighbours, steepest descent, edge held fixed. The width cost is put in by hand,
  as on 4.4.29.4.
- Tangle lines are read off as sites where the width is below 0.35, grouped by touching.
- T4 and T5 use the standard Hopf map as the two-coil field, not a relaxed one.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Vortex lines move by curvature; rings shrink as R² = R₀² − 2t | known: Ginzburg–Landau gradient flow; Pismen (1999) |
| Vortex reconnection at a zero of the field; knotted vortices untie | known: Koplik and Levine 1993; Kleckner and Irvine 2013 |
| A two-component field's whole-number knot count; preimages linked | known: Hopf 1931; Whitehead 1947 |
| Knotted solitons held open by an extra term | known: Faddeev and Niemi 1997; Battye and Sutcliffe 1998 |
| No stable lump without an extra term | known: Derrick 1964 |
| Kelvin's vortex atoms (matter as knots) | known: Kelvin 1867 |
| One law coil can't hold a knot; a pair (the qubit's two coils) can; the strand swap as a zero-width spot | reframing (ours) |

## Files

- `checks.py` (T1–T5, about 4 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/td1_one_coil_unties.png`, `figures/td2_two_coils_hold_a_knot.png`
- `SHA256SUMS`
