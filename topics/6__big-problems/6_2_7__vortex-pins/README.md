# One polar pin per vortex: redoing the crowded polar view

**Tree [6.2.7-O](../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes · also at 2.3 (polar), 5.3 (fluid lens), 1.5 (a wall per map)

> **Names:** some words on this page (wall, pin, lift) also mean something else in standard math, physics or
> computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**open (Nov 30, 2026).** Written as the journey, in the order the work happened, misses included.

The question: "there was one thing we were looking at where when we switched to polar
coordinates it didn't help because we'd had a lot of vortexes right around the origin but if we had switched to polar
coordinates with um, 2 different maps, um in tandem then we could see or 3 different maps, you know, like, basically
just more than one then we could see a clearer picture of what's really happening." Then: "think it was part of the
Navier Stokes work." It came right after the call's point that giving each map its own k gives each map its own wall,
"its own pin" (the same finding as [fractals through the operation, 1.5.5](../../1__dials/1_5_5__fractals-through-the-operation/README.md)).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **28 of 28 pass** in about a second
(numpy). Helpers: [`pins.py`](pins.py). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) (matplotlib,
about 8 s). No Lean in this pass.

Plain names: the **dial** k, the **wall** −1/k, the **lift** 1 + k·a. A law element a acts as the straight-line map
y = m·x + b with **slope m = 1 + k·a** and **intercept b = a**. Numbers here are complex (points in the plane), so a
slope m = e^{iα} is a turn by the angle α. A **pin** is the centre a turn is about: the map's fixed point, which is its
wall.

## Result first

**One pin per vortex does what Brennan expected: each vortex becomes a pure turn in its own polar chart, and six pins,
one number each, describe the whole crowd exactly, even between the vortices, where the single origin's view can never
converge. But two or three pins placed at group centres are worse than one near the crowd, not better: the gain comes
from putting a pin on every vortex, not from having more charts.** In the operation's letters each vortex is a law element
on its own dial, k = −1/(its centre), so turns about one pin compose by a + b + k·ab and turns about different pins
don't commute: the gap is a shift (1 − m₁)(1 − m₂)(c₁ − c₂), zero exactly when the pins coincide.

What the pins make clearer, all known fluid mechanics read in the operation's letters:

1. **Why the old view failed.** Seen from one pin, every vortex radius is a seam. Six vortices cut the plane into seven
   rings, each needing its own series, and inside the crowd's band the series blows up as terms are added.
2. **Pairs.** Two same-spin vortices circle their shared mean pin. Two opposite spins leave no pin at all: their combined
   map has slope 1, the operation's k = 0 (plain adding), and the pair walks off in a straight line.
3. **The crowd's own pin.** The spin-weighted mean of all the pins (the centre of vorticity) never moves.
4. **Running the flow pin by pin.** Each pin turns a tracer about itself; doing the pins one after another misses by h²
   per step, and the order matters by exactly the bracket of their flows. The operation-letter gap from turns about two pins
   carries 97.5% of that order effect at the tracer tried; the rest is shear.

What the pins don't do: make the future simple. With six vortices a 10⁻⁹ nudge grows half a millionfold by t = 20
(chaos, known for four or more vortices). Pins describe each moment exactly; they don't tame the motion.

Is it new? No new fluid mechanics. Point vortices adding as separate turns is Helmholtz and Kirchhoff; a series per
centre instead of one about the origin is the fast multipole method's whole idea. What is ours is the reading: each
vortex is its own dial with its wall on the vortex, and the single-origin failure is the one-k law failing to hold
turns about other centres. It's a lead worth following only in one direction, the "field of walls" that 1.5.5 also
proposed (see Open).

---

## 1. Finding the earlier run

**Short answer: there is no committed run where polar coordinates were tried on a crowd of vortices. The closest is the
polar recast ([2.3.2](../../2__shapes/2_3_2__polar-recast/README.md), Nov 26), which put Navier–Stokes under
"Unchanged".**

I searched every page, script and test under the Navier–Stokes pages (6.2.1 to 6.2.6), the fluid substrate (5.3.1),
the fluid lens (5.3.2) and vortex temperature (1.9) for polar coordinates, origins and crowded vortices, then the past
sessions. What turned up:

- **2.3.2, section 7, "Fields and flows (unchanged)":** one origin for everything, and the verdict that "the polar view
  adds nothing: the hard part is the helix cross term, which no coordinate change removes". No vortices were run; the
  reason given was the 3D helix term, not a crowd at the origin.
- **The fluid lens (5.3.2), swirl layer:** a crowd of 2π vortices, whose `crowd_phase` already sums one angle per
  vortex, Σ arg(z − zⱼ). That is the multi-pin angle field, used there as a lift phase, never compared with a single
  origin.
- **The fluid substrate (5.3.1):** a single Clebsch vortex written with "the angle around the centre", one centre only.

So I took the closest match as the starting point: the single-origin polar view applied to a crowd of 2D vortices (2D
Navier–Stokes in its point-vortex limit, with viscous Lamb–Oseen blobs where data are needed), and redid it with one
pin per vortex. If Brennan remembers a different run, this page's tools apply to it directly.

## 2. The crowd, three ways

![The crowd three ways](figures/1-the-crowd-three-ways.png)

*Figure 1. Six vortices within radius 0.45 of the origin (four red, spinning one way; two blue, the other). (a) Plain
x, y: streamlines. (b) The old view, one pin at the origin: angle across, log distance up. The crowd smears into a
tangled band (orange) that runs across every angle. (c) A pin on vortex 1: below the band the streamlines go flat. Flat
lines in this chart mean a pure turn about vortex 1.*

The setup is deliberately the bad case: every vortex is close to the origin, at six different distances from it.

## 3. Why one pin fails: rings

![One pin makes rings](figures/2-one-pin-makes-rings.png)

*Figure 2. (a) Seen from the origin, every vortex radius is a seam. Six radii make seven rings. (b) The origin's series
(its multipole, or Laurent, series) against distance: outside the crowd more terms help (A1: error 2·10⁻⁹ at 64 terms,
r = 0.6); inside the crowd's band more terms make it worse (A2: 10⁶ at 64 terms, r = 0.35).*

This is the first thing I checked, and it explains the old miss exactly. A vortex at c looks, from the origin, like
1/(z − c) = Σ cⁿ/zⁿ⁺¹, which only converges where |z| > |c|. Nearer the origin than c it needs the other series,
−Σ zⁿ/cⁿ⁺¹ (A3). With six vortices at six distances there is a different two-sided series in each of seven rings (A4).
Near the origin itself, which is not a vortex, the flow is no turn about it: half its energy is turning, by chance
(A5).

## 4. One pin per vortex

![Every pin sees a pure turn](figures/3-every-pin-a-pure-turn.png)

*Figure 3. (a) Each vortex's own chart, angle across, log distance up. Every one goes flat at the bottom. (b) Share of
the flow that is a turn about the pin: each vortex about its own pin goes to 1; about the origin it sits at ½.*

- **Near its own pin, every vortex is a pure turn:** the turning share is above 0.98 at distance 0.02 and above 0.999 at
  0.005 (B1, B2).
- **Six pins, one number each (the spin), give the flow exactly everywhere,** inside the crowd included (B3). This is
  just how point vortices add, but it's the clean picture the old view missed.
- **The pins can be found from data.** For a viscous crowd (Lamb–Oseen blobs of radius 0.05, an exact Navier–Stokes
  vortex each) sampled on a grid, the vorticity peaks land on all six centres to within a grid step (B4), and the found
  pins with their measured spins rebuild the flow outside the cores to 7·10⁻⁵ (B5).

## 5. Two or three pins in tandem: the miss

![Two or three pins](figures/4-two-or-three-pins.png)

*Figure 4. (a) Four views. Each pin's series only works outside its orange disc (the disc that holds its group).
(b) Numbers needed for 0.1% error, in three viewing zones.*

the words were "2 different maps ... or 3 different maps ... basically just more than one". I tried it literally
first: split the crowd into two groups, then three, and give each group a pin at its centre.

| View | far away (r = 1.5) | just outside (r = 0.6) | between the vortices |
|---|---|---|---|
| 1 pin (the origin) | 6 | 33 | never |
| 2 pins (group centres) | 10 | 110 | never |
| 3 pins (group centres) | 12 | 66 | never |
| 6 pins (one per vortex) | 6 | 6 | 6 |

**The miss: two or three pins at group centres cost more than one just outside the crowd (C2), and none of the grouped
views ever converges between the vortices (C4).** Moving a pin off the origin brings the group's disc closer to some
viewing points, and a series converges only as fast as (disc radius ÷ distance). Only a pin on every vortex has discs of
size zero, so it converges after one term everywhere (C3).

So "more than one map" helps exactly when each map is centred on a vortex. That's the version the call pointed at
("give each map its own pin") and the version kept as the result. The grouped views are kept too: they bound the idea.

## 6. Pins in the operation's letters

![Pins in the axioms](figures/5-pins-in-the-law.png)

*Figure 5. (a) One pin: turns add in either order. (b) Two pins: the order matters; the dashed gap is a pure shift.
(c) The gap grows in a straight line with the distance between pins.*

A turn by α about the pin c is y = m·x + b with m = e^{iα} and b = c·(1 − m). Read as a law element:

- **The intercept is the element and the pin is the wall.** b = a and m = 1 + k·a hold with **k = −1/c**, so the wall
  −1/k is the pin c (D1).
- **Same pin, one law.** Two turns about one pin compose by a + b + k·ab, and their angles add (D2). One pin for
  everything is one k for everything.
- **Different pins, no single law.** Turns about c₁ and c₂ don't commute; the two orders differ by the shift
  (1 − m₁)(1 − m₂)(c₁ − c₂), which is zero exactly when the pins meet (D3). This is the full group of maps y = m·x + b
  (the ax + b group), where order matters.
- **Small turns about two pins make one turn about the angle-weighted mean pin** (D4).
- **Equal and opposite turns leave no pin:** slope 1, a pure shift, the operation's k = 0 (D5).

This is why the old view had to fail, in one line: the origin's chart treats every turn as a turn about the origin
(one k), and these turns are about six other centres.

## 7. Pairs and the crowd's own pin

![Pairs](figures/6-pairs-and-the-crowds-pin.png)

*Figure 6. (a) Same spins: the pair circles its mean pin. (b) Opposite spins: no pin left, the pair walks in a straight
line. (c) The six-vortex crowd's paths tangle, but its mean pin (+) never moves.*

D4 and D5 show up as the classical pair motions, run here with Kirchhoff's equations (each vortex moves in the others'
flow):

- **A same-spin pair** circles its mean pin and is back after 4π²d²/(Γ₁ + Γ₂) (E1).
- **An opposite-spin pair** travels straight at Γ/(2πd) (E2): pin at infinity, k = 0.
- **The whole crowd's spin-weighted mean pin** (the centre of vorticity) stays put to 3·10⁻¹⁵ while the vortices move
  (E3).

## 8. Running the flow pin by pin

![Pin by pin](figures/7-pin-by-pin-and-the-limit.png)

*Figure 7. (a) Doing one pin at a time (each turning the tracer exactly about itself) misses by h² per step; forward
then back through the pins misses by h³. (b) How much a 10⁻⁹ nudge to one vortex has grown: slowly for 2 or 3 vortices,
half a millionfold for 6.*

"In tandem" can also mean in time: let each pin act in turn. Each pin's own flow is exact (a turn about itself, faster
nearer it), so a step is a chain of turns about different pins:

- **One pin after another misses by h² per step** (F1); forward then back through them by h³ (F2). These are the Lie–
  Trotter and Strang orders of operator splitting.
- **Swapping two pins' order moves the tracer by h² times the bracket of their two flows** (F3, to 0.6%).
- **The operation-letter gap of section 6, with the angles frozen at the tracer, carries 97.5% of that swap** (F4). The rest
  is shear: a vortex turns near points faster than far ones, so its flow is a turn on each circle but not one turn
  overall.

## 9. Where pins stop helping

A pair's nudge grows about twentyfold by t = 20 (G1), the slow drift of two nearby circles. The six-vortex crowd's
grows more than half a millionfold (G2). That is the known chaos of four or more point vortices. The pins give every
moment exactly, but no choice of chart makes the motion itself simple.

## Assumptions

- **Two dimensions.** Everything here is 2D. The 3D difficulty in Navier–Stokes (stretching, the helix cross term that
  2.3.2 named) is untouched; pins don't reach it.
- **Point vortices and Lamb–Oseen blobs, not a full Navier–Stokes solve.** Point vortices are the inviscid limit of 2D
  flow; the blobs are exact Navier–Stokes vortices one at a time. A viscous crowd deforms its blobs as it moves, which
  this page does not model. The velocity of any snapshot is still exactly the sum over pins (the Biot–Savart law is
  linear).
- **The crowd is one chosen layout** (six vortices, `PINS` and `SPINS` in `pins.py`). The ring count, the far-zone
  numbers and the group results depend on it; the convergence rules behind them do not.
- **The tandem groupings are hand-picked** (left/right halves; three nearest pairs). A tree of groups, as the fast
  multipole method uses, would do better than these; one flat layer of group pins is what was tested.
- **Checked numerically only.** D1 to D5 are exact identities of maps y = m·x + b and could go into Lean; this pass did
  not add them.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Point vortices add; each is a pure turn about its own centre; a Lamb–Oseen vortex is an exact viscous solution | known | Helmholtz 1858; Kirchhoff 1876; Lamb 1932; Oseen 1912 |
| A Laurent series about one point converges only in an annulus free of singularities | known | Laurent 1843; any complex analysis text |
| One local series per source beats one global series; group expansions need well-separated groups | known | Greengard and Rokhlin, J. Comput. Phys. 73, 325 (1987) |
| Same-spin pair circles the centre of vorticity; opposite pair translates at Γ/(2πd); centre of vorticity conserved | known | Kirchhoff 1876; Aref, Annu. Rev. Fluid Mech. 15, 345 (1983) |
| Four or more point vortices move chaotically | known | Ziglin 1980; Aref 1983 |
| Lie–Trotter h², Strang h³; the order effect is the bracket of the flows | known | Trotter 1959; Strang 1968 |
| Turns about different centres don't commute; the gap is a shift | known | the Euclidean motion group; composition of plane rotations (Chasles) |
| A turn about c is the operation element a = c(1 − m) on dial k = −1/c, with the wall on the pin | ours (a reading) | this page, D1; same move as 1.5.5's k = (m − 1)/b |
| The single-origin polar failure is the one-k law failing to hold turns about other centres | ours (a reading) | this page, sections 3 and 6 |
| Pins at group centres cost more than one origin pin just outside this crowd; only one pin per vortex converges everywhere | ours (measured here; expected from FMM separation rules) | C2 to C4 |
| A dipole's combined map is the operation's k = 0 (plain adding) | ours (a reading) | D5, E2 |

## Open

- **A field of walls.** Here each vortex carries its own k = −1/c. 1.5.5 found the same thing for fractals (one wall
  per map). Both point to a law whose dial varies from place to place, with walls where the vortices (or the fractal's
  addresses) are. Whether that can be written as one rule, rather than a list of pins, is the open question, and the
  one way this page connects back to the core system.
  [6.2.8](../6_2_8__viscous-pins/README.md) carries the pins into viscous Navier–Stokes and turns this into a spec:
  walls that move by each other's charts, widen at 4ν, and fuse at the spin-weighted mean.
- **Pins that move.** Kirchhoff's equations move the pins; the operation-letter version (each step a chain of turns about the
  current pins) is section 8's splitting. A test that the splitting keeps Kirchhoff's other invariants (energy, angular
  impulse) would show how far the pin picture carries the dynamics.
- **3D.** Vortex lines instead of points: each line's own chart is a tube, not a disc. Untried.
- **Lean.** D1 to D5 are short identities and a natural first Lean file for this page.

## Files

| File | What |
|---|---|
| [`pins.py`](pins.py) | the crowd, velocities, the origin series, group series, turns as y = m·x + b, Kirchhoff runs, pin-by-pin steps |
| [`checks.py`](checks.py) | 28 checks in groups A to G |
| [`checks_output.txt`](checks_output.txt) | saved output |
| [`figures.py`](figures.py) | the seven figures |
