# Can what is written set how fast space grows? A smallest rule that bends (Dec 25, 2026)

**Tree [4.4.35-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.34](../4_4_34__joined-wedges/README.md) (joined wedges)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/README.md), not a logarithm. A "strand" is a value
> on its way from one event to the next. A "start" is a new strand pair, made where one event splits into two neighbours. "Content" is a mark already
> written in the log that rides a strand and now and then turns round; each turn is an event. A "patch" is everything between two light rays
> out of one event and two into a later one. Its "bend" is the log of four corner counts, below. The "pull" is one number: what a turn takes off the
> starts at its place. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Two fans of lines rising. With nothing there the lines spread evenly; with a shaded clump in the middle, the lines on both sides curve towards each other](figures/cg1_fall_together.png)

**What this is.** In the expanding log of [4.4.33](../4_4_33__strands-and-frames/README.md) and 4.4.34, space grows because new strands start. Here the number that start
depends on what is written at that place. The page asks what that does to the geometry, read from order and counts alone. Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**11 of 11 pass** in about 15 s (Python and numpy); one records a miss and one a bound. Pictures: [`figures.py`](figures.py). No Lean yet.

**What it isn't.** It isn't Einstein's gravity. With one direction of space Einstein's equation says nothing, so this is a consistency test of an
idea in the one setting where it is easy to run. And **the rule is put in, not derived**: nothing in [the axioms](../../../../docs/AXIOMS.md) makes the
number of starts follow the content. Adopting it would be an addition, and it is not adopted here.

## The answer first

**The rule:** each turn of content takes a fixed amount off the starts at its place, for good.

**What it gives:** *the bend of a patch is minus two times the pull times the number of content turns inside it.* One statement for every patch,
in counts only. Nothing is fitted:

| History | Measured over expected |
|---|---|
| Nothing there, space growing evenly or unevenly | bend 0.000 on average, scatter 0.02 |
| Content everywhere | 0.99 ± 0.02 |
| On a clump | 1.00 ± 0.01 |
| Beside the clump | bend −0.002 on average: flat |
| Content moving at 3/5 of light speed, right and left | 0.99 ± 0.03 and 1.02 ± 0.03 |

So growth by itself is flat, *a change in growth* is curvature, and the curvature sits exactly where the content is. Two marks at rest on either side of a clump fall together.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| The patch statement | **Passes.** Order, counts and turns are the same for everyone, and content on the move obeys it with the same number | **Open.** Content here is a definite entry. What happens when it is in two places at once is not tried |
| How the starts are laid out | **Put in by hand.** They come in rows, and evenly over a place. Another observer sees other rows | **Open**, though two strands go in and out everywhere and it undoes exactly |
| Match with the known weight of energy in a tie | – | **Miss:** same middle, same zero at the edges, different shape between (step 6) |

**Is it a lead worth following? Yes.** One whole-number rule reproduces the known stand-in for gravity with one direction of space, and says plainly what a derivation would have to supply.

## The journey

### 1. Growth alone is flat

An event splits in two, and there is one more place in every later row.

![A net of strands without and with a split; the split adds one event to the row and two new red strands](figures/cg3_split.png)

If each place makes the same number of starts row after row, neighbours drift apart at a steady rate. *Shape:* straight lines fanning out on a flat sheet. The fan
grows, the sheet isn't curved. That holds even when some places grow faster than others (C3). So the thing for content to change isn't
the growth. It is the *change* of the growth.

### 2. The smallest rule

*Equation:* starts next row = starts this row − pull × content turns, at each place.

Written for the number n of events a place holds, this is **next − now = now − before − pull × turns**: carry on as you were, less a pull. It is the plainest tick
with a push in it, and here it is space that ticks. Two demands fix the rest of its form:

- *Local, and already written.* It looks only at entries in the log at that place, never at an average over what might be read. A growth that followed an average could be used
  to signal faster than light (a known trouble with gravity sourced by averages; [4.5.6.2](../../4_5_6__shared-records/4_5_6_2__part-ties/README.md) has the argument for this log).
- *The same for every observer.* That decides what "content" must mean, in step 4.

### 3. Reading the bend from counts

Take the light rays out of one event and into a later one. They cross in four corners. Count the events in a small corner patch at each: first, last, left and right.
*Equation:* bend = log(first × last / (left × right)). *Shape:* on a flat sheet, crossing two bundles of rays gives a times table, so first × last = left × right. Any curvature breaks
the table. Only order is needed to know which events lie between the rays (C2).

**On paper, for all patches at once.** In the smooth limit the bend is the curvature added up over the patch. In rows of equal steps, curvature at a place is the second difference of n, divided by n;
times the events there, the n cancels. Light moves half an event per row, which gives the 2. So bend = 2 × (all changes in starts inside) = −2 × pull × turns inside. There are no cases,
and it doesn't matter how fast the space grows.

![Dots for 84 patches along one straight line](figures/cg2_bend.png)

**A miss on the way.** The first runs scattered by 0.25 where the bends themselves were about 0.3. The rule was fine; the starts weren't. They had been placed by a repeating pattern
that lined up with the light rays, the same grain that split the ties on 4.4.34. Letting each place save up its starts and spreading them by the golden ratio cut the scatter to 0.02.
So *where* starts happen matters twice, for ties and for curvature.

### 4. What counts as content: turns

A mark at rest zigzags along strands, right then left, turning each time. A moving mark makes long runs one way and short runs the other. Say it runs p events right, then q left. Its
speed is (p − q)/(p + q) of light's, and it turns twice in every p + q rows. Holding pq fixed, *(p + q)² − (p − q)² = 4pq* says its turns per row
fall as √(1 − speed²) (C9). **Turns are the ticks of the mark's own clock.** So counting turns is counting the content's own time, which every observer agrees on, and the same pull works for moving content (C8).

One thing comes free. Light never turns, so **light doesn't pull**. That is what the known stand-in theory says as well: a universe of light alone, with one direction of space, is flat.

### 5. Against the known theory

With one direction of space there is a well-studied stand-in for Einstein's equation: curvature = strength × content (Mann and others, "R = T"). For matter at rest it says the size a of space obeys
a″ = −4πG × (matter per place), a constant. That is our rule in smooth form, with 4πG for the pull in matching units. The run follows its parabola: 84.8 events per place after 1,400 rows, against
84.8 (C5). And two marks at rest across a clump lag behind their free drift by the same 549 events whether they start 400, 800 or 1,200 events apart (C7). With one direction of space a pull doesn't
weaken with distance; Newton's doesn't either. These two follow from the rule by arithmetic, so they only check that the grown history keeps to it. The bend of step 3 is
the real test, since it never looks at places or rows.

### 6. Two edges of the result

**A bound (C10).** Content only uses up starts. A place that begins with s starts a row runs out after s ÷ (pull × turns per row) rows. To go on, and let space shrink, strands would have to *end*. In an append-only log
an ended strand's value stays written, but nothing reads it on. Whether that is allowed is a real question for the quantum side.

**A miss (C11).** There is a known answer, checked in a row of cells on [4.5.6.2](../../4_5_6__shared-records/4_5_6_2__part-ties/README.md), for how much a little energy adds to the *tie* of a stretch of half-length R: it weighs the energy at place x by (R² − x²)/(2R). Our rule changes the bend of that stretch's patch
with weight R − |x|. Both are largest in the middle and nothing at the edges; with the middles matched they differ by up to a factor of two near the edges. *Shape:* a tent against a dome. So this rule doesn't make up, stretch by stretch,
for what energy does to ties. That page shows on paper that no rule can, by losing cells: cells add up along a row, and a dome doesn't. The step it names as missing is still missing.

## What it could become

1. **Derive the pull rather than put it in.** The least that would do: a reason why a turn uses up a start. Both are events at one place, and both make one strand change its course, so a rule that shares out
   events between turning and starting is the first thing to try. If a place can hold only so many events, content would slow growth by crowding it out.
2. **Turn the tent into a dome.** In another known stand-in (Jackiw–Teitelboim) it isn't the number of cells that answers to energy, but how much an edge can carry. Let content change the values a strand holds, and compare weights again.
3. **Slowed clocks instead.** Rather than fewer starts, let fewer rows pass near content. That needs energy to have weight, and all masses to slow clocks alike; [the axioms page](../../../../docs/AXIOMS.md) lists what is unproven there.
4. **Two directions of space,** where Einstein's equation first says something.

## Assumptions

- One direction of space. The bend is read with corner patches a quarter of the side long; the paper argument is for the smooth limit.
- Put in by hand: the rule and its strength, a first row, the number of starts each place begins with, starts laid out in rows and evenly over each place, and the paths of the marks. **How content moves is not set by the rule.**
- "Place" is bookkeeping: a stretch of 40 events in the first row, and what grows out of it. The rule acts on whole places, so it is local down to that size and no finer.
- C1, C2 and C9 are exact. The rest are counts from histories of about ten million events, with the pull and the starts kept as decimals.
- No quantum state was run.

## Known vs new

| Piece | Status |
|---|---|
| Curvature = strength × content with one direction of space, its shrinking-growth parabola, light not pulling | Known (Mann 1991, 1992; Chan and Mann 1993) |
| Rows of equal steps: curvature is the second difference of size, divided by size | Known |
| A moving clock as counted turns of a zigzag | Known in this form (the checkerboard; here [3.1.2](../../../3__quantum/3_1__why-i/3_1_2__checkerboard/README.md)) |
| Gravity sourced by an average allows signalling | Known (Eppley and Hannah 1977; Gisin 1990) |
| Weight (R² − x²)/(2R) of energy in a tie | Known (Casini, Huerta and Myers 2011) |
| **The bend of a patch as minus two times the pull times the content turns inside, read from order and counts on a grown history** | The smooth statement is known geometry; the counted form was not found in a short search |
| **Content turns that use up strand starts, as the rule behind it** | Ours, put in by hand; not found in a short search |

## Sources

- K. C. K. Chan, R. B. Mann, "Cosmological models in two spacetime dimensions", Class. Quantum Grav. 10 (1993) 913, [arXiv:gr-qc/9210015](https://arxiv.org/abs/gr-qc/9210015) (read online; field equation, size equation and the flat light-only case).
- R. B. Mann, Found. Phys. Lett. 4 (1991) 425 and Gen. Rel. Grav. 24 (1992) 433 (as cited there).
- H. Casini, M. Huerta, R. C. Myers, "Towards a derivation of holographic entanglement entropy", JHEP 05 (2011) 036.
- K. Eppley, E. Hannah, Found. Phys. 7 (1977) 51; N. Gisin, Phys. Lett. A 143 (1990) 1.
- R. Jackiw, Nucl. Phys. B 252 (1985) 343; C. Teitelboim, Phys. Lett. B 126 (1983) 41.

The last three lines are cited from general knowledge, not reread for this page.

## Files

- [`growth.py`](growth.py): the history grown row by row, following a light ray, and the bend of a patch.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): C1 to C11.
- [`figures.py`](figures.py) → [`figures/`](figures/): cg1 to cg3, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
