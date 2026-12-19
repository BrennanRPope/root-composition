# A smoke ring on the clock net: does a ring-shaped wave hold together in 3D?

**Tree [4.4.29.36-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · follows [4.4.29.35](../4_4_29_35__travelling-wave/README.md) · also at 5.4 (waves and solitons)

> **Since then:** Axiom 5, which this page uses, was folded into axiom 6 on Dec 4, 2026 (a frame's tick is one of axiom 6's turns, C113), so read "axiom 5" below as axiom 6's tick. The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../../docs/AXIOMS.md).

> **Names:** a "ring" here is a **vortex ring**: a closed loop of kept turn in the 3D clock net, so that walking once
> around the loop's tube the clocks turn once (the kept turn of
> [4.4.29.18](../4_4_29_18__clock-sync/README.md), closed on itself). It is not a ring in the algebra sense (a set with +
> and ×), which the Lean library also uses. "Collapse" means the ring shrinks to nothing and leaves as waves. "Borrowed
> fluid net" is the Gross–Pitaevskii equation, put in by hand for contrast. See
> [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

*Dec 2, 2026.* Brennan after 4.4.29.35: "I was kind of wondering about the smoke ring maybe being ...
the most stable sort of soliton that might exist in 3D", then "Okay, well, let's go for that." 4.4.29.35 had ended on
the question this page tests: a wave can only keep a turn by holding it around a loop, so does a loop of turn, from the
axioms' own motion, hold together, shrink away, spread or travel? And does anything in the axioms resist the shrinking
that Derrick's theorem predicts? It changes no axiom. His hunch is logged in
[INTUITIONS.md](../../../../../docs/INTUITIONS.md).

Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), [`runs_output.txt`](runs_output.txt) (about
4 minutes on four cores), on the tools in [`ring.py`](ring.py). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **16 of 16 pass** (about 25 seconds). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). Round 2 (Dec 3): [`sized.py`](sized.py) → [`sized_results.json`](sized_results.json),
[`sized_output.txt`](sized_output.txt), [`sized_snaps.npz`](sized_snaps.npz) (about 10 minutes on four cores), pictures
from [`figures_sized.py`](figures_sized.py).

## Result first

**No. On the clock net, every ring of kept turn shrinks away. Nothing in the axioms resists the shrinking.** With
axiom 5's momentum a ring collapses at about the speed of light, like a loop of string pulled by its own tension, and
leaves as waves. Without momentum it shrinks more slowly, its area falling at a steady rate. This held for every size
tried (radius 2 to 28 cells), for a ring pushed along its axis, for a ring linked through a straight line of turn, and
for a ring with two turns wound in. The dial k drops out.

**A smoke ring lasts for a reason the axioms don't have.** I put the same ring on an unproven fluid net (the
Gross–Pitaevskii equation), and there it does what a smoke ring does: it travels at a steady speed and keeps its size for
as long as I ran it. The difference is the kind of motion. In a fluid a ring is carried by the flow it makes, and its
forward push (its impulse, which grows with its area) is conserved, so it can't shrink without losing push it has no way
to shed. That needs motion of the first order in time in which the clock reading and a *size* in each cell push on each
other, and a cost that gives the core a thickness. The clock net has neither: its cells are bare turns of fixed size, and
its motion either relaxes (plain sync) or rings like a wave (axiom 5).

**Is it a lead?** The ring itself is a dead end on the clock net, and that is worth keeping as a bound: the axioms'
motion can't hold a turn in a loop, any more than in a row. But it names, sharply, what a lasting ring would need, and
one half of it is close to the theory already: values are complex (axioms 6 and 7) and the path weight is the operation
at k = i (C61), which is first-order motion of exactly the fluid kind, if each cell's value is allowed a size. Whether
that can be argued from the axioms, rather than put in, is a real next question, and it is testable with the tools here.

**Round 2 (Dec 3): with a size in each cell, the ring travels, but the axioms' own size cost still lets it die.** Brennan:
"Let's check that." I gave each cell a size and moved it with the path weight's motion (C61), the sync pull turned a
quarter turn by i. Now the ring does what a smoke ring does: it moves forward along its axis. But whether it lasts
depends only on how thick its core can be. The size cost the lift itself gives (C87) makes an empty core infinitely
costly, so the core stays one cell thin, and the ring shrinks as it travels and dies (by t = 17.5 to 95). The unproven
width cost lets the core empty and spread over a cell or more, and then the ring travels at Kelvin's speed and lasts
(to t = 100, as long as I ran it). Even the unproven cost, tuned to a core half a cell thick, lets the ring die. So the smoke
ring's motion now comes from the theory, and the one missing piece is a size cost that lets a core empty and spread:
the same unproven width cost that gives particles a width (4.4.29.33.1, C86).

![Three panels. Left and middle: the ring seen from above at four times, shrinking from radius 12 to about 3, by t = 18 with momentum and by t = 60 with plain sync. Right: the unproven fluid ring seen side on at t = 0, 50 and 100, the same width each time and 11 to 12 cells lower each time.](figures/1-three-rings.png)

*Figure 1. Each dot is a face of the net that the ring passes through. Left: with momentum the ring falls in at
about light speed. Middle: with plain sync it shrinks slowly but just as surely. Right: on the unproven fluid net the ring
keeps its width and travels.*

## The journey

**1. Look first.** The repo had met rings twice. [4.4.29.6](../4_4_29_6__tangles-in-3d/README.md) put a ring of turn on
a 48³ grid and watched it shrink, but with a hand-built relaxation (steepest descent with a Ginzburg–Landau width cost),
not the axioms' motion, and it found that a knot of two coils also shrinks (Derrick). [4.4.29.8](../4_4_29_8__stretchy-rope/README.md)
argued that stretchiness doesn't size that knot. The clock net itself (own clocks, sync at cost 1 − cos) had only been
run in 2D and in thin 3D slabs with straight lines of turn, where far pairs freeze on the grain (C75, C99). So the open
question was what the axioms' own motion does to a closed loop.

**2. The net and the motion.** A periodic cube of cells, 40³ to 84³. Each cell has its own clock θ (axiom 2), a unit
complex number (axioms 1, 6 and 7); each of its six links costs 1 − cos(θ_j − θ_i), the sync cost of axiom 3, as on
C75, C99 and 4.4.29.35. Two motions, as on 4.4.29.35:

- **Plain sync (x = 1, axiom 5 off):** θ moves down the cost, θ ← θ + Δt·Σ sin(θ_j − θ_i).
- **Momentum (x = 2, flagged axiom 5, memory dial μ = 1, no loss):** θ̈ = Σ sin(θ_j − θ_i), stepped by velocity Verlet.
  This is the only way the axioms let anything travel, and axiom 5 is a flagged patch, so the page carries the forced-fit
  flag (below). It keeps energy to 6 parts in 10⁴ (T2) and runs backward exactly (T9).

**3. The ring.** The clock reading around a ring of radius R is half the solid angle the ring subtends, which on the net
I wrote as θ = atan2(z, ρ − R) − atan2(z, ρ + R) (the ring and its mirror image, so the field is smooth on the axis).
A ring passes through a face of the net wherever the four clock steps around that face add to a whole turn; I read the
ring's size and place from those faces (T10).

**4. With momentum: it falls in at light speed (figures 1, 2, 3).** Every ring at rest collapses. Plotted in units of
its own radius, every ring follows nearly one curve, the curve of a thin loop of string pulled by its own tension at light
speed (radius R₀·cos(t/R₀), the Nambu–Goto loop). Small rings fall a little faster than the string (R = 3: 0.76 of its
time to a quarter radius), big ones a little slower (R = 24: 1.26), because a ring of turn carries its spread-out field
with it (T1). At the end the core meets itself, a few small loops flicker in the splash, and everything leaves as waves
(figure 6). Energy is kept, so the ring's whole cost goes into waves.

![Left: radius over starting radius against time over starting radius for rings from 4 to 24 cells, all close to a dashed cosine falling to zero near 1.6. Middle: radius squared against time for rings of 6 to 28 cells, each a straight falling line of the same slope. Right: the fluid ring's radius for four runs, flat near 8 and 11 to 12 cells.](figures/2-radius-over-time.png)

*Figure 2. Left: with momentum every ring follows the collapsing string. Middle: with plain sync the area falls at a
steady rate, about 2.2 cells² per time unit, whatever the size. Right: the unproven fluid ring holds its radius
(wobbling by about a tenth).*

**5. Without momentum: it shrinks by its curvature (figure 2, middle).** Plain sync shrinks every ring too, more slowly:
the radius squared falls in a straight line at 2.17 to 2.28 cells² per unit time, so the time to vanish grows as the
radius squared (the fit gives R^2.03, T4). That is the classic shrinking of a curve by its own curvature, and the same
rate 4.4.29.6 found with its hand-built relaxation.

**6. A hope that didn't pan out: the grain.** On the 2D clock net and in 3D slabs, a +1 and a −1 line more than about 12
cells apart freeze on the grain (C75, C99). I expected big rings to freeze the same way, since the pull per length on a
big ring is weak. They don't: rings up to radius 28 shrank all the way (T3). A ring is curved, so it crosses the grain
at every angle and never sits in one dip; the straight lines of C75 lie along the grain. So the grain neither holds a
ring nor freezes it.

![Log-log plot of the time to shrink to a quarter of the radius against starting radius. Momentum points lie near a dashed line in step with the radius; plain-sync points lie on a steeper dotted line in step with the radius squared. Green arrows at radius 8 and 12 mark the unproven fluid ring, still full size at t = 100.](figures/3-lifetimes.png)

*Figure 3. Bigger rings last longer, in step with their size (momentum) or its square (plain sync), but none lasts.*

**7. Pushing it: the smoke ring's own trick, tried directly (figure 4).** A smoke ring lasts because it moves, so I
sent a ring along its axis, squeezed and given the rates of a ring moving at 0.6 and 0.9 of light speed. A free ring would
have travelled 17 and 29 cells. It moved 1 and 2.3, and collapsed on almost the same clock as a ring at rest (T5). This
was a miss of my expectation, so I checked it on a straight line of turn: pushed at 0.9, it moves 5 cells and stops. It is
the result already on [6.2.9.3.1](../../../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/README.md)
(C78): a kept turn's core is one cell thick, so the grain grabs it, and the push leaves as ripples.

![Left: how far the ring has moved against time, about 0.2 cells for the push at 0.6 and under 2.5 cells for the push at 0.9. Right: radius against time for the three rings, all falling from 12 to under 2 by t = 20 to 24.](figures/4-sent-moving.png)

*Figure 4. Pushed along its axis, the ring barely moves, and dies as fast as a ring at rest.*

**8. A whole-number twist, and a thicker ring (figure 5).** With one clock per cell, the only way to give a ring a
whole-number twist is to thread it with a straight line of turn, so that the clocks also turn once going around the ring
the long way. Linked like that, the ring shrank exactly as fast as a plain one (a quarter radius at t = 15 with momentum
and t = 42 without, the same as unlinked, T6), closed down onto the line and was gone: on the net the line and the ring
pass through each other at a cost of nothing, the whole-turn slip 4.4.29.35 saw on one row. A thicker core is not a dial
the net has: its cells have no size, so every core is one cell across. The nearest thing is winding two turns into one
ring. It splits into two rings that then die one after the other (gone by t = 41 with momentum, 92 without, T6).

![Left: a ring linked with a straight line of turn, seen side on; the line runs up the middle and the ring's two crossings move in from about 10 to 5 cells. Right: length of the ring against time for plain, linked and doubled rings, with and without momentum; every curve falls to zero.](figures/5-linked-and-doubled.png)

*Figure 5. Neither a link nor a second turn keeps the ring.*

**9. The dial k.** On the complex dial a cell is the element a with 1 + k·a = e^{iθ}, and the link cost written through
the lift, 1 − Re[(1 + k·a_j)/(1 + k·a_i)], contains no k (T8, five dials including k = i). This is C03 again: every
nonzero dial is the same net in other units. So there was no k sweep to run, as on 4.4.29.35.

**10. The unproven fluid net: what a smoke ring has (figures 1 to 3).** To see what is missing, I put the same ring on
the Gross–Pitaevskii net, i·ψ̇ = −½∇²ψ + g(|ψ|² − 1)ψ, where each cell holds a complex value whose size can change, and
g sets a core thickness ξ = 1/√(2g) cells. There the ring travels and holds: at R = 8 and 12 and core thickness 0.7, 1
and 1.5 cells it kept at least 0.87 of its radius for 100 time units and moved at a steady 0.18 to 0.26 cells per unit,
within 4 to 12 % of Kelvin's formula for such a ring, (ln(8R/ξ) − 0.615)/(2R) (T7). Thicker cores went slower, as the
formula says. This row is unproven for contrast and tuned to nothing; the formula is the unproven row's own known result,
used only to check the code, not as an observation.

**11. Why the fluid ring lasts and the clock ring doesn't.** In a fluid the clock reading (the phase) and the size of each
cell (the density) are a pair: a slope in the phase moves density, and density pushes on the phase. A vortex is then
carried along by the flow it makes (the Magnus effect), so the inward pull of its tension is turned sideways into forward
motion instead of shrinking. Put another way, the ring's impulse grows with its area and is conserved, so it can't
shrink. On the clock net the phase has no partner: the cells' size is fixed at one, so tension can only pull the ring in,
slowly (plain sync) or at light speed (momentum). Derrick's theorem is the static half of this; the missing pair is the
moving half.

![Four squares of colour, the clock readings on the plane through the ring's axis at t = 0, 6, 12 and 18. The two crossings of the ring, where all colours meet, move in toward the middle; by t = 18 they have nearly met and stripes of waves fill the square.](figures/6-ring-to-waves.png)

*Figure 6. The ring closing, seen as clock readings on a plane through its axis. Where all colours meet is the ring.
By t = 18 it has nearly closed and its cost is leaving as waves. The faint bands at top and bottom are a small wave
from the box's seam, where the starting field isn't quite periodic.*

## Round 2: give each cell a size that moves (Dec 3)

*Dec 3, 2026, 07:39 UTC.* Brennan, on round 1's lead: "Let's check that." Round 1 ended on what a lasting ring would need:
first-order motion in which a cell's clock and its size push on each other.

**12. The motion, from the theory.** A cell's value seen through the lift is z = 1 + k·a = r·e^{iθ}; round 1 held every
size r at 1. C61 reads Feynman's path weight as the operation at the dial k = i: on a net, multiplying lifts
1 + i·(−εH) step after step gives the motion e^{−iHt}. For H I took the sync cost written for cells of any size, the sum
over links of |z_j − z_i|², which is 2 − 2·cos of the clock step when every size is 1. The motion is then
i·ż = −Σ(z_j − z_i): **the sync pull, turned a quarter turn by i**. It is first order, and in it clock and size push on
each other (a slope in the clock readings moves size, and a difference in size turns the clocks), the pair round 1 said
was missing. Every run starts from round 1's ring with all sizes 1, radius 8 or 12, on a 48³ or 52³ net; it keeps
energy to a few parts in 10³ or better (T13 to T16).

**13. Sizes held at 1: the box scrambles (a quick miss).** With one clock per cell and sizes fixed, the turned pull leaves
θ̇ = Σ cos(θ_j − θ_i) − 6, which has no linear part at all: every small slope steepens. Within 20 time units the whole
box is a tangle of about 10⁵ windings (figure 7, right; T11). The i-motion needs the sizes.

**14. Sizes free, nothing holding them: lost among new loops.** The bare path-weight motion. The ring starts forward,
but with no cost on size, size piles up in some places and drains to nothing in others (figure 8, top). Loops of turn
open and close all over the box (up to 600 pierced faces, then none at all at t = 70, then new ones), and the ring is
not kept (T12). This is C86's finding, that free sizes with the sync cost never settle, seen in motion.

**15. Sizes free, with the lift's own size cost: it travels, then dies.** 4.4.29.33.2 (C87) found that the slope's own
size gives a cost λ·(ln|z|²)² per cell, fair to multiplying slopes, whose shape comes from the lift; only its strength λ
is a knob. With it the ring finally does the smoke ring's trick: it moves forward steadily, 13 to 55 cells (figure 7,
left). But it shrinks as it goes, and dies: at t = 17.5, 57.5 and 77.5 for λ = 1, 0.25 and 0.05 at radius 8, and at
t = 95 at radius 12 (T13). The stronger the cost, the sooner it dies. I first ran these at the step used elsewhere
(0.05) and lost a few per cent of the energy, so I reran them at a quarter of the step: energy kept to 10⁻⁴ and the
same deaths, so the shrinking is real, not the stepping.

![Left: ring radius against time. Three green lines (unproven width cost with cores 1.4 and 0.7 cells) stay near 7 to 8; the 0.5-cell core falls to zero by t = 37.5; three red lines (the lift's own size cost) fall to zero by t = 17.5, 57.5 and 77.5; a dotted purple line wanders and is lost. Right: all pierced faces in the box on a log scale: grey shoots up to 100 000, purple swings between 0 and 600, red falls to zero near t = 57, green stays at 64.](figures/7-sizes-free.png)

*Figure 7. Left: with cells free to change size, only the unproven width cost with a core over half a cell thick keeps
the ring. Right: the whole box. Sizes held at 1 scramble everything; free sizes with no cost make loops come and go;
the lift's own cost lets the ring go; the unproven cost keeps exactly the ring (64 faces).*

**16. The unproven width cost: it holds and travels.** The Ginzburg–Landau shape (g/2)(|z|² − 1)², already on the
unproven list in [AXIOMS.md](../../../../../docs/AXIOMS.md), is round 1's fluid row in these units. With g = 0.5 (core
about 1.4 cells) the ring keeps at least 0.89 of its radius for 100 time units at radius 8 and 12 and travels at 0.41 and 0.32
cells per unit time, within 4 and 7 % of Kelvin's formula for these units (T14). It even starts from round 1's coreless
clock ring and makes its own core.

**17. What decides it: the core's thickness.** The lift's cost is infinite at size zero, so a core can never empty: its
smallest size stayed 0.1 to 0.35, and the ring's core is pinned to one cell, the size at which the grain grabs a core
and a push leaves as ripples (C78, step 7). To test that reading I made the unproven cost stiffer. With g = 2 (core 0.7
cells) the ring still holds; with g = 4 (core 0.5 cells) it travels, shrinks and dies by t = 37.5, just like the lift's
cost (T15). So it is not where a cost comes from but how thick a core it allows: over about half a cell the ring lives,
thinner it bleeds into the grain and dies. The reading that the grain does the bleeding is inferred from this, not
measured directly. And C87's own reading of the lift, a slope applied every tick, puts the knob at infinity, the
thinnest core of all: the worst case for the ring.

![Twelve grey squares: each cell's size on a plane through the ring's axis, at t = 0, 30, 60 and 90. Top row (no size cost): big white and dark blobs slosh across the square. Middle row (the lift's own cost): two faint grey dots at t = 30, a faint arc at t = 60, nothing at t = 90. Bottom row (unproven width cost): two sharp black dots, the ring's crossings, at t = 30, near the top edge at t = 60 (it has wrapped round the box) and in the middle at t = 90.](figures/8-size-side-views.png)

*Figure 8. Each cell's size on the plane through the ring's axis (dark is small); the ring crosses the plane twice.
Without a size cost the sizes slosh; with the lift's cost the core never goes dark and the ring fades; with the unproven
cost the core goes black and the ring keeps travelling, round the box and back.*

## What it tells us

- **Nothing in the axioms resists shrinking.** The clock net's cost is built from neighbour differences only, so a loop
  of turn has tension and nothing else (Derrick's theorem in motion). The dial is only units (C03), the grain neither
  holds nor freezes a curved ring, and a link or a second turn changes nothing.
- **Axiom 5's momentum makes it worse, not better.** With momentum the ring falls in at light speed instead of creeping,
  and a push can't carry it, because the grain grabs a one-cell core (C78).
- **The smoke ring needs two things the clock net lacks:** first-order motion in which phase and cell size push on each
  other (the fluid kind), and a cost that gives the core a thickness. With both, on an unproven net, the ring travels and
  lasts.
- **Round 2: the motion is there.** C61's path weight, read as the sync pull turned by i, moves a ring with sized cells
  forward, as a smoke ring moves. That half of what was missing comes from the theory.
- **The missing piece is now one cost.** A ring lasts only if its core can empty and spread over about half a cell or
  more. The lift's own size cost (C87) forbids an empty core and the ring dies; the unproven width cost (w² − 1)², the
  same piece that gives particles a width (C86), holds it. So the open question is whether the theory gives a size cost
  that is finite at size zero, without adding it by hand. If it did, the smoke ring would last, and the same cost
  would give particles their width.

## Negative results, kept

- **Every ring from the axioms dies,** radius 2 to 28, with or without momentum (T1, T3).
- **The grain doesn't freeze big rings** (T3), though it freezes far straight pairs (C75): my expectation, not borne out.
- **A push doesn't carry the ring** (T5): the smoke ring's trick, tried directly on the axioms' motion, fails.
- **A link (a whole-number twist) doesn't protect it** (T6): the ring and the line pass through each other for free.
- **Two turns wound in split** and die (T6). A thicker core isn't available on the net.
- **The dial adds nothing** (T8).
- **Round 2:** with sizes held at 1 the path weight's motion scrambles the box (T11); with sizes free and no cost the
  ring is lost among new loops (T12); with the lift's own size cost it travels and still dies, at every strength tried
  (T13); an unproven cost tuned to a half-cell core dies too (T15).

## Forced fit

- **Tuned:** axiom 5 at x = 2 with μ = 1 (no loss), a flagged patch, so every momentum run is a forced fit; it is the
  only way the axioms let anything travel. The unproven fluid net is unproven for contrast, not tuned to a target.
  Round 2: the lift's size cost has an unproven strength λ (three values tried); the width cost (g/2)(|z|² − 1)² is
  unproven whole, and its g was varied to find where the ring stops living, not to match anything.
- **Against:** a lasting ring of turn, a smoke ring.
- **Where it broke:** with the patch the ring collapses at light speed and a push can't carry it; without it, it shrinks
  by its curvature. Only the unproven fluid net, with cells of changing size and first-order motion, holds a ring.
  Round 2: with the path weight's motion and the lift's own size cost the ring travels but dies; only the unproven width
  cost, at a core over half a cell, holds it.

## Assumptions

- A periodic cubic net, 40³ to 84³, sized to leave at least 14 cells around the ring; one clock θ per cell (a unit
  complex number), link cost 1 − cos of the clock step, as on C75, C99 and 4.4.29.35.
- Motion: plain sync θ ← θ + Δt·pull with Δt = 0.4/6; or flagged axiom 5 at x = 2, μ = 1, θ̈ = pull, velocity Verlet at
  Δt = 0.05.
- Start: the ring's solid-angle field with its mirror image, not a relaxed ring; the box seam is not quite periodic (a
  small wave, figure 6). The pushed rings were squeezed by γ along their axis and given the rates of a field moving at v.
- The linked ring's line has a partner of opposite turn half a box away. The ring is read from faces facing x and y,
  apart from the line.
- "Gone" is the first time no face shows the ring; "a quarter radius" is the first time its radius falls below a quarter
  of its start (it avoids counting the small loops that flicker in the splash).
- Unproven for comparison: the Gross–Pitaevskii net i·ψ̇ = −½∇²ψ + g(|ψ|² − 1)ψ, RK4 at Δt = 0.05, core thickness
  ξ = 1/√(2g) of 0.7, 1 and 1.5 cells.
- Round 2: each cell holds z = 1 + k·a = r·e^{iθ}; motion i·ż = ∂H/∂z̄ with H = Σ_links |z_j − z_i|² plus a size cost
  (none, λ(ln|z|²)², or (g/2)(|z|² − 1)²), RK4 at Δt = 0.05 (0.0125 for the lift's cost and g > 1). Reading this motion
  as the path weight's (C61) with H the sync cost written for sized cells is our reading, not a theorem. The ring is
  followed by its pierced faces within 3 cells of where it was last seen. Sizes held at 1 means projecting the motion
  onto unit clocks.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| A ring of turn shrinks by its curvature, area at a steady rate | known: curve-shortening flow; vortex rings in the relaxational XY model |
| A loop of global string collapses at light speed and radiates | known: Nambu–Goto loops (Kibble 1976; Vilenkin and Shellard 1994); global strings radiate Goldstone waves (Vilenkin and Vachaspati 1987) |
| A lattice core one cell thick is held by the grain; a push leaves as waves | known: Peierls–Nabarro barrier; lattice vortex barrier (Lobb, Abraham and Tinkham 1983); the repo's C78 |
| Vortex rings travel and keep their size in a superfluid; speed (ln(8R/ξ) − 0.615)/(2R) | known: Kelvin 1867; Roberts and Grant 1971; Jones and Roberts 1982 |
| No static lump from neighbour differences alone in 3D | known: Derrick 1964 |
| A whole-number twist needs a second field (vortons) or a knot of two coils (hopfions) | known: Davis and Shellard 1988; Faddeev and Niemi 1997; 4.4.29.6 |
| The dial drops out through the lift | follows from C02 and C03 |
| Free sizes with only neighbour costs never settle; a vortex core under about a cell is pinned and radiates on a lattice | known: linear lattice Schrödinger dispersion; lattice Peierls–Nabarro radiation of vortices; the repo's C86 and C78 |
| The lattice NLS with a logarithmic nonlinearity (here the lift's size cost) | known as an equation: logarithmic Schrödinger (Białynicki-Birula and Mycielski 1976) |
| Reading: on the axioms' 3D net every ring of turn dies, nothing resists shrinking, and a lasting ring needs first-order motion with a size per cell (C61's k = i is the nearest piece) | ours (a bound, claim C101) |
| Round 2 reading: the path weight's motion carries a ring, the lift's own size cost lets it die, and what decides it is whether the core can empty and spread over half a cell, so the one missing piece is a size cost finite at zero size | ours (a bound, claim C101) |
