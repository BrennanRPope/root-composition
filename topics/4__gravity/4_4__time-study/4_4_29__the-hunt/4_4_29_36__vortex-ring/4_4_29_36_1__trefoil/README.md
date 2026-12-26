# A knotted wave on the clock net: does a trefoil of kept turn hold together?

**Tree [4.4.29.36.1-O](../../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.36 smoke ring](../README.md) · follows [4.4.29.35](../../4_4_29_35__travelling-wave/README.md) and [4.4.29.36](../README.md) · also at 5.4 (waves and solitons)

> **Names:** the "knot" here is a **trefoil**, the simplest true knot: a closed line of kept turn in the 3D clock net
> that crosses over itself three times and can't be laid flat without cutting it. Walking once around the line's tube,
> the clocks turn once, as on [4.4.29.36](../README.md). "Strand passage" means two pieces of the line cross through each
> other. "Borrowed fluid net" is the Gross–Pitaevskii equation, put in by hand for contrast, as on 4.4.29.36. See
> [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md).

*Dec 3, 2026.* The conjecture is that particles are like waves on the lattice, perhaps knotted waves,
with plain solitons first. Plain solitons failed on one row
([4.4.29.35](../../4_4_29_35__travelling-wave/README.md), C100) and every smoke ring shrank away in 3D
([4.4.29.36](../README.md), C101). The next test is a knotted wave, starting with whether
anything in the axioms stops a 3D knot from shrinking away. A ring can shrink to a point without
crossing itself; a trefoil can't. So the question is whether being knotted is enough to stop the shrinking. It
changes no axiom.

Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), [`runs_output.txt`](runs_output.txt) (about
4 minutes), using the tools in [`../ring.py`](../ring.py). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **6 of 6 pass** (under a second). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/).

## Result first

**No. Being knotted doesn't save the line: the trefoil shrinks away, the same as the ring.**

- **With momentum** (flagged axiom 5) the knot pulls in at about light speed, breaks into four or five separate loops
  near the end, and is gone by t = 43 (size 8) and t = 48 (size 10).
- **With plain sync** it shrinks by its curvature and is gone by t = 124 and t = 192. The time grows as the size
  squared (192/124 = 1.55 against 1.56), the same rule a ring follows.
- **The knot can't vanish without crossing itself, so it crosses.** With plain sync the size-10 line stays one loop
  the whole way down, so it never split: pieces of the line passed through each other, which costs nothing on the net
  (the zero-cost slip seen on [4.4.29.35](../../4_4_29_35__travelling-wave/README.md) and 4.4.29.36).
- **The unproven fluid net keeps the line but not the knot.** Its line stays and even grows, but it breaks and rejoins
  into several loops, so the trefoil is gone there too. That matches what is known: knotted vortices in fluids untie
  themselves (Kleckner and Irvine 2013).

So a knot of a **single** line of turn is not protected by anything in the axioms. A knot that is protected needs two
values per cell, as [4.4.29.6](../../4_4_29_6__tangles-in-3d/README.md) already found, and even then something has to
set its size.

![The knot over time](figures/1-the-knot-over-time.png)

*Figure 1. The knot's line (the faces the turn passes through) at four times. Top: with momentum, it pulls in and
breaks up. Middle: plain sync, it shrinks as one loop and is gone. Bottom: unproven fluid net, the line stays but
breaks into pieces, so it is no longer a trefoil.*

## The journey

**Setting up the knot.** A trefoil of turn can be written down directly: Milnor's recipe f = u² − v³, with
u = (r² − 1 + 2iz)/(r² + 1) and v = 2(x + iy)/(r² + 1), is zero exactly on a trefoil, and arg f turns once around it.
Each cell's clock is set to arg f, at scale s (the knot's size in cells). On a 64³ box, size 12 reached the edges, so
the runs use sizes 8 and 10. The line is found the same way as on 4.4.29.36: a face of the net is pierced when the
clocks around it turn by a whole turn. At size 10 that is 324 faces, all joined in one loop. Lengths are counted in
faces, and loops by joining faces that touch.

**With momentum.** Axiom 5's patch gives the clocks inertia, so the turn can travel. The knot behaved like the ring:
its line has tension, nothing pushes back, and it pulls in at about light speed. Near the end the strands meet and the
line breaks into four or five small loops, which then shrink away too. The energy stayed constant to 4 parts in
10,000, so this isn't the stepping losing energy; the energy leaves as waves.

**With plain sync.** Without the patch the clocks just settle toward their neighbours, and the line shrinks by its
curvature. It took longer, and the time grew as the size squared, exactly as for a ring. The size-10 knot stayed one
loop at every sample until it was gone. A trefoil can't shrink to nothing without crossing itself, so at some point
two strands passed through each other. The loop counter can't see a crossing change (it only counts pieces), which is
why the line reads as one loop throughout. Figure 1 shows when: by t = 80 the three lobes already lie flat, with no strand over another, so the knot was undone early and what remained was a plain ring, which then shrank like the ones on 4.4.29.36. On the net a crossing costs nothing: where two strands meet, the clocks
between them just slip by a whole turn, the same slip that broke the bumps on the row.

**The unproven fluid net.** For contrast, the same knot was put on the Gross–Pitaevskii net, where each cell's value
has a size that can dip to zero at the line's core and recover. There the line didn't shrink; it grew, as the knot
stretched, and it broke and rejoined into several loops. The line of turn lasts in a fluid, but the knot doesn't: it
unties by reconnection, as in experiments with knotted vortices in water.

![Length and pieces](figures/2-length-and-pieces.png)

*Figure 2. Left: the line's length (faces pierced) over time, as a share of its start. Right: how many separate loops
it is in. The axioms' net loses the whole line; the fluid net keeps the line and loses the knot.*

## What it tells us

- **Knotting a single line of turn buys nothing.** The ring shrank because it has tension and nothing resists it.
  Tying it in a knot doesn't add resistance; it only means the line must cross itself on the way down, and on the net
  crossing is free.
- **This sharpens 4.4.29.6.** That page found, with a different setup (relaxed widths, linked rings), that one value
  per cell can't hold a knot and two can. Here the axioms' own clock net, with both its kinds of motion, gives the same
  answer for a true knot.
- **What's still missing is the same as for the ring.** A lasting knot needs a count that a crossing can't change
  (two values per cell give one, the Hopf count) and something that sets its size against Derrick's shrinking. The
  axioms give neither yet.

**Lead:** not a new lead. It closes "a knotted wave of one clock" as a bound and points back to the two-value knot of
4.4.29.6, which is still open because nothing sets its size.

## Negative results, kept

- The knot of one line doesn't last under either motion, at either size.
- The loop counter can't see a strand passage; it was read from the line staying one loop while a knot must cross.
- The unproven fluid net doesn't keep the trefoil either, so it isn't a model of a lasting knot, only of a lasting line.

## Forced fit

- **Tuned:** axiom 5 at x = 2 with μ = 1 (no loss), a flagged patch, so the momentum runs are a forced fit; the
  unproven fluid net is unproven for contrast, not tuned to a target.
- **Against:** a lasting knotted wave.
- **Where it broke:** with the patch the knot collapses at light speed and breaks up; without it, it shrinks by its
  curvature and passes through itself; the unproven fluid net keeps a line but unties the knot.

## Assumptions

- A periodic cubic net, 64³; one clock θ per cell (a unit complex number), link cost 1 − cos of the clock step, as on
  4.4.29.35 and 4.4.29.36.
- Motion: plain sync θ ← θ + Δt·pull with Δt = 0.4/6; or flagged axiom 5 at x = 2, μ = 1, θ̈ = pull, velocity Verlet at
  Δt = 0.05.
- Start: the clocks set to arg f from Milnor's trefoil recipe at sizes 8 and 10, centred slightly off the grid points;
  not a relaxed knot. The box seam is not exactly periodic.
- The line is the set of pierced faces; loops are faces within one cell of each other, joined. "Gone" is the first
  sample with no pierced face. Strand passage is inferred, not seen directly.
- Unproven for comparison: the Gross–Pitaevskii net i·ψ̇ = −½∇²ψ + g(|ψ|² − 1)ψ, RK4 at Δt = 0.05, core thickness
  ξ = 1, started from the same knot with a tanh core, not relaxed first.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| A trefoil is the zero line of Milnor's u² − v³ | known: Milnor 1968; used for knotted fields by Dennis et al. 2010 |
| A line of turn has tension and shrinks; loops of global string collapse | known: curve-shortening flow; Nambu–Goto loops (Kibble 1976); 4.4.29.36 |
| Knotted vortex lines untie by reconnection in fluids | known: Kleckner and Irvine 2013 (experiment); Proment, Onorato and Barenghi 2012 and Kleckner, Kauffman and Irvine 2016 (superfluid) |
| A knot of one value per cell isn't protected; two values give the Hopf count, which needs a size term | known: Faddeev and Niemi 1997; Derrick 1964; 4.4.29.6 |
| Reading: on the axioms' own 3D clock net, with either motion, a trefoil of turn shrinks away and passes through itself at no cost, so knotting a single line adds nothing | ours (a bound, claim C103) |
