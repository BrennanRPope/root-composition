# Knock out the axioms one at a time: what freezes the particles, and what each result needs

**Tree [0.8-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.8 Knocking out axioms · also at 6.2.9.3 (particles on the granularity dial)

> **Since then:** This page walks the axioms as they stood on Dec 2, 2026. Since then axiom 4 was retired (Dec 2, C98), axiom 5 was folded into axiom 6's tick (Dec 4, C113), and axioms 6 and 7 now rest on new readings (Dec 4 and 5). The page is kept as it was written; the current axioms are only on [docs/AXIOMS.md](../../../docs/AXIOMS.md).

> **Names:** a "kept turn" is a turn held around a loop of the clock net, the particle of
> [4.4.29.18](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md) (charge +1 or −1);
> "stuck" means a pair that stops moving before it meets; "knock out" means running the same test with one axiom
> removed or swapped for its nearest alternative. The axioms are numbered as in [AXIOMS.md](../../../docs/AXIOMS.md).
> See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

*Dec 2, 2026.* The frozen particles of C75 are a troubling result, and the idea here is to knock out the axioms one
at a time to see which ones the freezing depends on. This page is that knock-out, run together with two other ideas. It changes no axiom.

Runs: [`knockout.py`](knockout.py) → [`runs_results.json`](runs_results.json) and
[`knockout_output.txt`](knockout_output.txt), 80 runs in about 5 minutes on four cores. Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** (a second; they read the saved
runs, plus three short live runs). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). The net and the pair
come from 6.2.9.3's [`particles.py`](../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/particles.py).

## Result first

**The freezing doesn't come from a patch. It comes from the core of the theory: each point's own clock (axiom 2), sync
(axiom 3) and complex values (axioms 6 and 7), on a grain of cells. Removing the patches (axiom 4's threads, axiom 5's
memory) leaves it frozen. The only knock-outs that unfreeze a far pair cost something the theory already rests on:**

1. **A shared clock (axiom 2 out) frees far pairs, but only by screening gravity.** Pulling every clock toward one zero
   ties a +1 and a −1 together with a string, and the string drags them over the cells' bump. The reach grows from
   11 cells to 12, 16 and past 24 as the pull h goes from 0.001 to 0.01. But a pull toward one zero gives sync waves a
   mass √h, so the clock net's long-range pull dies off past 1/√h cells: 10 cells at the strength that frees every pair
   tried. 4.4.29.18 already ruled the shared clock out for exactly that reason.
2. **Real or quaternion values (axioms 6 and 7 out) don't free the particles: they remove them.** With real values
   nothing wraps, so a turn isn't kept at all: both kept turns are gone by t = 1, before anything moves. With quaternion
   values the turn escapes into the two extra directions, the core widens, the bump goes, and the pair unwinds in about
   60 time units at every distance. Either way there are no lasting particles, and the derivation of complex values
   (C82), and with it the 1 + 3 of spacetime, breaks.
3. **No sync (axiom 3 out) freezes everything**, even a pair 4 cells apart: nothing pulls.
4. **The patches don't touch it.** Axiom 4's threads aren't used by the net at all (axiom 4 was retired later the same
   day, 19:36, as following from axioms 6 and 7, C98; that changes nothing here). Axiom 5 at x = 2 was tested in
   6.2.9.3.1 (C78): reach 11 → 18 cells, and stuck pairs stay stuck.
5. **It isn't the square grid.** On a random 3D net the pair, now two lines, sticks at the same distance (part 2,
   figure 4): they crawl a few cells closer, then snag on the randomness instead of the rows.

**What it tells us:** the same axioms that give the long-range pull (own clocks plus sync) and the particles themselves (complex values) are what pin the particles to the grain. So the cure can't be to drop an axiom. A page pushed the same afternoon, [4.4.29.33.3](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_3__old-and-new/README.md), shows the other route: the freeze needs a cold net, and the axioms as now read (a lossless log) keep the net warm, where kept turns are made and unmade and never freeze, but none lasts. Put together, the question moves from "why do particles freeze?" to "what makes a kept turn last?", and no single axiom removed answers it.

![A grid of outcomes: rows are the knock-outs, columns the starting distance from 4 to 24 cells. With all axioms in, pairs meet up to 11 cells and are stuck from 12. A shared clock frees pairs up to 12, 16 and 24 cells as its pull grows. No sync is stuck everywhere. Real and quaternion values come undone at every distance. A dashed row notes axiom 5's x = 2 from C78: reach 11 to 18, stuck pairs stay stuck.](figures/1-which-knockout-unfreezes.png)

*Figure 1. Every run, one cell each. Green: the pair meets (time shown). Red: the pair stops dead. Grey: not met by
t = 4000 (the cost is still creeping down, but the pair hasn't moved: the 20-cell pair sits on the same cells at t = 3000). Blue: the turn itself comes
undone, so there was never a lasting particle to free.*

## The journey

**1. What the freezing test uses.** C75's test is a +1 and a −1 kept turn started r cells apart on a 2D net, every cell
syncing toward its four neighbours at the cost 1 − cos of the clock difference. Reading that against
[AXIOMS.md](../../../docs/AXIOMS.md): each cell has its own clock (axiom 2), the clocks pull toward their neighbours
(axiom 3), a clock is a turn, a unit complex number, which is the operation at the complex level with slopes multiplying
(axioms 1, 6 and 7), and each step uses only the last state (axiom 5 at x = 1). Axiom 4's threads are not in it. So the
knock-outs to run were 2, 3, and 6 with 7; axiom 5 had already been run; axiom 4 is a no-op.

**2. First, reproduce the baseline (check B1).** On a 128 × 128 net (C75 used 225 × 225) the pair meets from 11 cells
(at t = 580, slowly) and is stuck from 12. The same net written as unit 2-vectors instead of angles gives the same
outcome at every distance (B2), which matters because the quaternion run uses the vector form.

**3. Axiom 2 out: a shared clock.** The nearest alternative to "each point its own clock, none shared" is a weak pull of
every clock toward one zero, of strength h. I expected it to free the pairs, because a pull toward one zero makes the
region between a +1 and a −1 cost a fixed amount per cell, a string with constant tension, which doesn't fade with
distance the way the plain pull (2π/r) does. It did, and the reach grows with h (A2). Two misses along the way:
at h = 0.001 the pairs from 14 cells on were still crawling at t = 4000, and at h = 0.003 the pairs at 20 and 24 cells
stopped dead after t ≈ 2500. So a weak shared clock only moves the floor; it takes h = 0.01 to free everything tried.
The price is in the same rule: a pull toward one zero gives every small clock wave a mass √h, and the clock net's
pull then falls off as a Yukawa pull with range 1/√h, 10 cells at h = 0.01. That is 4.4.29.18's rule-it-out Z1, which
found the same screening for a pull toward one absolute rate.

**4. Axiom 3 out: no sync.** Trivially, nothing moves (A3). Kept as the bound it is: the freezing is not the sync's
fault in the sense that without sync there is no motion at all.

**5. Axioms 6 and 7 out: other number systems.** Those two axioms are what pick complex values (C82). Without them the
clock could be a real number or a unit quaternion (octonions already fail the operation's grouping).
- **Real values.** A real clock doesn't wrap: going once around a +1 adds 2π instead of coming back. The pair's start
  then has a 2π step along the line between the two cores, which costs about eight times the complex pair's whole cost
  and smooths away at once (L1: no kept turn left by t = 1; figure 2's purple line). Nothing was ever kept.
- **Quaternion values.** A unit quaternion has two more directions to turn in. Started in the complex plane with a
  whisper (10⁻³) off it, the cores leave the plane by t = 10 (L2), slide toward each other, and the turn is gone near
  t = 60 for a 16-cell pair. Escaping into the extra directions makes the core wide, and a wide core no longer feels
  the cell's bump. Every distance tried comes undone, the farthest (24 cells) by t ≈ 355.

![Total cost of the net against time on log axes for a pair started 16 cells apart. All axioms: the cost falls a little and then stays flat. Shared clock at h = 0.001: flat. h = 0.003: flat until about 1600, then the pair meets. h = 0.01: meets near 140. Real values: starts about eight times higher and falls straight down. Quaternion values: falls steeply after about 30. No sync: a flat dotted line.](figures/2-cost-against-time.png)

*Figure 2. The 16-cell pair in each run. With every axiom in, the cost stalls: the pair is stuck. A strong enough
shared clock ends the stall (the line stops when the pair meets); real and quaternion values have no stall to end.*

**6. The other key results, read from their derivations (not rerun).** Rerunning every result with every axiom removed
would be a much bigger job, so for the rest I read off what each derivation uses, from its page and the claims table's
`depends` column. Figure 3 is that map. Three things stand out:
- **The gravity results all need axioms 1, 2 and 3 and nothing else of the axioms**, except 3D, which now comes through
  axioms 6 and 7 (C47 via C82) and would be unproven again without them. Gravity's waves alone also need axiom 5: a
  sync that only relaxes never rings (4.4.29.23).
- **Entanglement is the one result that needs axiom 4**, and needs nothing from 2, 3 or 5 for the 2√2 itself (C71
  shows the rest stop at Bell's 2). Axiom 3 comes in only through C95, which derives axiom 4's no-sync part. A page
  pushed the same afternoon ([3.3.3.2](../../3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md),
  C98) derives axiom 4's other two parts from axioms 6 and 7, and axiom 4 was retired on it at 19:36, so entanglement
  now needs 6 and 7 instead of 4; figure 3's entanglement row marks that.
- **The freezing row has the same needs as the gravity rows plus axioms 6 and 7.** That is the knot: the particles
  freeze for the same reasons gravity reaches far.

![A table. Rows: Newton's pull, light bending and Mercury, energy price equals clock rate, gravity waves, entanglement 2√2, complex values with one time and three space, particles freeze. Columns: axiom 1, 2, 3, 4, 5, and 6 with 7. The gravity rows need 1, 2 and 3, and 6 and 7 only via 3D; gravity waves also need 5. Entanglement needs 1 and 4, or 6 and 7 in place of 4 if 3.3.3.2 holds. Complex values need 1, 2, 3, 6 and 7. Particles freeze needs 1, 2, 3, 6 and 7.](figures/3-what-needs-what.png)

*Figure 3. What each key result needs. Dark: the result uses the axiom. Green: only through three space dimensions.
Gold: stands in for axiom 4 since 3.3.3.2 (C98) retired it. Light: not used. Every row but the last is read from the derivation, not rerun.*

## Part 2: is it the square grid? (Dec 2, 2026)

**No. A random 3D net pins the pair at the same distance.** This run followed part 1: the square grid's
bump (figure 1) is a lattice effect, and 4.4.29.34.2.1 had already found the cubic grid fooling us once, so the test
was whether a net with no rows and columns lets the pair through.

The pair here is the 3D form of C75's: two straight kept-turn lines along z, one turning each way, in a periodic box
64 × 64 × 4 at one clock per unit volume, every axiom in, sync only. Two nets: the simple cubic grid (6 links each,
the control) and two random draws of points joined by their Delaunay triangulation (about 15.5 links each, no knob,
the same net as 4.4.29.34.2.1). Script [`nets3d.py`](nets3d.py), saved runs in `nets3d_results.json`, about 5 minutes
on four cores.

- **Cubic grid:** the lines meet when started 10 cells apart or closer, and are stuck from 12. That is C75's floor
  again, as it should be: lines along z on a cubic grid are the square grid stacked.
- **Random nets:** the same. Both draws meet up to 10 and are stuck from 14; at 12, one draw meets and one sticks.
- **What changes is how they stick (figure 4b).** On the cubic grid the stuck lines barely move. On the random nets they
  crawl a few cells closer first (16 → 9 to 11) and then snag on a spot where the random links happen to make a trap.
  So the grain still pins them; randomness only moves where.

![Left: a grid of outcomes, rows cubic grid and two random 3D nets, columns starting distance 6 to 24 cells. All three meet at 6, 8 and 10 and are stuck from 14; at 12 the cubic grid and the first random net are stuck and the second meets. Right: distance between the lines at the end against the starting distance. The cubic grid's stuck lines end almost where they started; the random nets' lines end a few cells closer, then stop.](figures/4-random-3d-net.png)

*Figure 4. The frozen pair as two lines in 3D. Green: the lines meet. Red: stuck (the cost falls by less than 10⁻⁶
over 100 time units). Right: where the stuck lines end up, read from the peaks of the cost along the pair's row.*

**What it tells us:** the freezing is not a quirk of the square grid. Any grain of discrete clocks pins a kept turn
that is pulled weakly from far away, whether the grain is regular (the Peierls–Nabarro bump) or random (disorder
pinning, as in vortex glasses). This strengthens part 1's reading: the cure isn't a better net or a dropped axiom, it
is whatever makes a kept turn last and move, which part 1 and 4.4.29.33.3 left open.

## What it means

- **Kept as a bound:** within the axioms as they stand, no single knock-out unfreezes the particles without also
  losing long-range gravity (axiom 2) or the particles and the 1 + 3 of spacetime (axioms 6 and 7). So the freezing
  is a fact about the core, and its fix has to be an addition or a setting, not a removal.
- **Not a reason to bring back a shared clock.** Even the weakest shared pull tried (h = 0.001, gravity screened past
  32 cells) moved the floor by only one cell.
- **Next tests:** the random 3D net is done (part 2): it pins the pair at the same distance. Heat is covered by
  4.4.29.33.3: warm nets don't freeze, but no kept turn lasts there either, so the next knock-out worth running is on
  what makes a turn last, not on what frees it.

## Assumptions

- 2D, square, periodic net of 128 × 128 cells; one pair lined up along the net; the sync cost 1 − cos; plain sync with
  every cell every step (C75's pair test). The stuck distance (12 cells) matches C75's on a bigger net.
- "Knock out" means swapping an axiom for its nearest alternative: axiom 2 for a pull toward one shared zero of
  strength h (three strengths, scanned, not tuned to any target); axioms 6 and 7 for real or quaternion values (the
  other systems C82 weighs; octonions are ruled out by axiom 1 already). Other alternatives exist (a shared rate
  instead of a shared zero, as 4.4.29.18 used) and were not run.
- Axiom 1 is not knocked out: without the operation there is no clock to turn and no rule for composing turns, so the
  test can't be stated. Changing its level is what the axiom 6 and 7 knock-out does.
- Axiom 5's knock-in (x = 2) is cited from 6.2.9.3.1 (C78), not rerun here.
- Stopping rules: a pair "meets" when no kept turn is left (angle forms) or the cost falls below 1 (vector and real
  forms, under a fifth of any pair's cost here); "stuck" when the cost drops less than 10⁻⁹ over 2000 steps; runs end
  at t = 4000.
- The screening range 1/√h is the linearised mass of a pull toward one zero, a standard result, not measured here.
- Part 2: a periodic box 64 × 64 × 4 (lines only 4 cells long, so they can't bend much; longer, bendier lines were not
  run); one clock per unit volume; update θᵢ += dt·Σⱼ sin(θⱼ − θᵢ) with dt = 0.4 over the largest number of links, so
  each net runs at its own stable step; "meets" when the cost falls below 5% of its start, "stuck" when it falls by less
  than 10⁻⁶ over 100 time units, runs end at t = 3000. Two random draws only. The 64-cell box puts the far pairs (20
  and 24 cells) close to their periodic copies, so those two columns lean on the box as well as the net.
- Figure 3's rows other than the freezing are read from their pages and claims, not rerun. All results are numerical;
  nothing here is proved in Lean.

## Known vs new

| Statement | Status |
|---|---|
| A lattice vortex must climb a barrier to move one cell (Peierls–Nabarro), so weakly pulled vortices stay put | known (Lobb, Abraham and Tinkham 1983) |
| An XY field pulled toward one value (a symmetry-breaking field) binds a vortex pair with a string of constant tension | known (José, Kadanoff, Kirkpatrick and Nelson 1977) |
| A pull toward one value gives the phase waves a mass, so pulls carried by them are screened (Yukawa) | known (any field theory text; 4.4.29.18's Z1 found it here) |
| A real-valued field has no vortices; an O(3) or O(4) field's vortices unwind in 2D (escape into the extra directions) | known (Mermin 1979, the topological classification of defects; π₁ of a circle is the integers, of a 3-sphere nothing) |
| Disorder pins vortex lines too (random pinning, vortex glass) | known (Larkin and Ovchinnikov 1979; Fisher, Fisher and Huse 1991) |
| On a random 3D net (Delaunay) the frozen pair sticks at the same distance as on the cubic grid, after crawling a few cells | ours, measured (part 2) |
| Within these axioms the freezing needs axioms 2, 3, 6 and 7, and the patches 4 and 5 don't lift it | ours, measured |
| Every single knock-out that lifts it costs long-range gravity or the particles themselves | ours, the reading of the runs plus 4.4.29.18 and C82 |
| The map of which key results use which axioms (figure 3) | ours, read from the derivations |

## Checks

[`checks_output.txt`](checks_output.txt): B1 baseline reproduces C75, B2 the vector form agrees, A3 no sync freezes
everything, A67 real and quaternion pairs all come undone, A2 the shared clock's reach (11 → 12, 16, 24) and its
screening range at h = 0.01, and three live runs (L1 real turns gone by t = 1, L2 quaternion cores leave the plane, L3
a 6-cell pair meets with every axiom in). Part 2: N1 the cubic 3D grid's floor (meets to 10, stuck from 12), N2 both
random nets still stuck from 14, N3 their link counts. Run with `python3 tools/run_checks.py topics/0__trunk/0_8__knock-out/checks.py`.

## Sources

- Larkin, A. I. and Ovchinnikov, Yu. N. (1979). Pinning in type II superconductors. *J. Low Temp. Phys.* 34, 409–428.
- Fisher, D. S., Fisher, M. P. A. and Huse, D. A. (1991). Thermal fluctuations, quenched disorder, phase transitions,
  and transport in type-II superconductors. *Phys. Rev. B* 43, 130–159.

- Lobb, C. J., Abraham, D. W. and Tinkham, M. (1983). Theoretical interpretation of resistive transition data from
  arrays of superconducting weak links. *Physical Review B* 27, 150.
- José, J. V., Kadanoff, L. P., Kirkpatrick, S. and Nelson, D. R. (1977). Renormalization, vortices, and
  symmetry-breaking perturbations in the two-dimensional planar model. *Physical Review B* 16, 1217.
- Mermin, N. D. (1979). The topological theory of defects in ordered media. *Reviews of Modern Physics* 51, 591.
- In this repo: [4.4.29.33.3](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_3__old-and-new/README.md),
  [3.3.3.2](../../3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md) (C98),
  [6.2.9.3](../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/README.md) (C75),
  [6.2.9.3.1](../../6__big-problems/6_2_9__granularity-dial/6_2_9_3__particles-on-dial/6_2_9_3_1__with-momentum/README.md) (C78),
  [4.4.29.18](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md),
  [4.4.29.32](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md) (C82).
