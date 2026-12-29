# Why would content slow the growth of space? One slot in the tick (Dec 25, 2026)

**Tree [4.4.36-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.35](../4_4_35__content-sets-growth/README.md) (content sets how fast space grows)

> **Names:** The "size" of a place is how much its own clock and ruler count for, in whole steps (one step, one fixed factor). A "cell of light" is the
> four events before, left, right and next, joined by light steps. "Content", "turn", "patch", "bend", "start" and "pull" are as on
> [4.4.35](../4_4_35__content-sets-growth/README.md). "Rest" is the part of a tick that doesn't look at the neighbours, core result 2.11's P(e, e, e).
> See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Left, one diamond of light with before, left, right and next. Right, a patch of many such diamonds; five hold a content turn, and only the four outer corners carry a sign](figures/ct1_cell_and_patch.png)

**What this is.** Page 4.4.35 put a rule in by hand: each turn of content takes a little off the growth of its place, for good. This page looks for a reason, on paper first. Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **11 of 11 pass** in under a second, plain Python, all but one exact; two record misses. Pictures: [`figures.py`](figures.py). In Lean, with no real numbers and no choice,
[the patch statement](lean/Lean_4_4_36__ContentInTheTick.lean); there "turns" are any numbers on the grid, so the doubling version (K3) and content entering this way rest on this page and its checks.

**What it isn't.** One direction of space, so a consistency test and not Einstein's gravity. It rests on a reading and an added sentence, named below, and neither is adopted here.

## The answer first

**Crowding out isn't the reason. The tick is,** on two assumptions:

- **A reading:** the size of a place ticks the way [core result 2.11](../../../../docs/AXIOMS.md) says a value ticks, and keeps its motion. Everything here rests on it, and it isn't derived.
- **An added sentence:** a content turn enters the size tick of its place, as −c.

From the reading alone:

1. **Empty space is flat,** whatever the sizes begin as. That used to be put in.
2. **The "for good" is free.** The tick carries on as it was, so whatever changes the growth once has changed it for good.
3. **There is just one slot where content can enter,** the rest of the tick, and only as a fixed number of steps, the same whatever the size is there.

With the added sentence: **the bend of a patch is −c times the content turns inside,** exactly, in whole numbers, with no smooth limit, for content at rest and on the move.

**And the minus sign?** Sizes alone can't fix it. A floor for size and content *together* does, if a mark's energy counts by the clock of its place. That is already on the project's list of unproven pieces, and it
would replace the added sentence rather than join it (step 7). The strength is still put in.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| The size tick with nothing there | **The rule passes**: it names only the four corners of a cell of light, and no rows. The grid it is written on is a separate question ([4.4.32](../4_4_32__fair-grid/README.md)) | **Open**: sizes are definite here |
| Content in the rest of the tick | **Passes**: a turn is an event, and c is the same for all | **Fits one demand**: it reads an entry already written, never an average. Content in two places at once is not tried |

**Is it a lead worth following? Yes.** It shrinks what has to be assumed to a reading of a core result and one small, single-purpose sentence, and says what would settle each.

## The journey

### 1. Crowding out, the first idea

A turn and a start are both events at one place. If a place holds only so many events, turns would crowd out starts. That gives two readings, and neither works.

- **A place has a fixed number of starts a row, and turns use up some.** Then a clump that sits still takes the same number every row. The starts are fewer, but *steady*, and steady growth is flat (K8). It bends space only when it arrives and when it leaves.
  Gravity needs the loss to be remembered.
- **Every event is as likely to split as any other, and turns use up some splits.** Now growth feeds on itself and there is a memory. *Equation:* change in starts = chance × starts (K7). Content does weaken the bend, by chance × cost for each turn. But empty space now bends by itself, outwards,
  and as long as paths (through time, as on 4.4.35) only start, the total never goes below zero. *Shape:* a brake that can slow the car but never put it in reverse. One thing about it is pretty: one number, the chance to split, would set both
  the push of empty space and the strength of the pull.

So crowding out can't be the reason. What was missing is a memory.

### 2. The memory is already in the tick

[Axiom 2b](../../../../docs/AXIOMS.md) gives every place its own zero, *a turn and a size together*. Sizes combine by multiplying, so counted in steps they add, which is what core result 2.11 asks of a value. It then says what a pull can be: the rest,
plus a whole-number strength times the two differences to the neighbours. [Axiom 3c](../../../../docs/AXIOMS.md) allows, on a line and in whole numbers, only strength 1. Put the pull on a value that otherwise carries on as it was:

next = now + (now − before) + (left − now) + (right − now) + rest = **left + right − before + rest.**

*Shape:* "now" drops out, and what is left is a cell of light. With no rest, next + before = left + right, the four corners balance, and that is what flat means (K2). At any other strength they
don't balance even with nothing there (K4). So the strength that whole numbers force is the strength that makes empty space flat, and it is the one where changes travel at light speed. None of this was
arranged for gravity.

### 3. Only one slot

What can content change? Not the strength, which is fixed. Not a term that looks at the size itself: a place can't see its own zero (axiom 2b), so the push can't depend on it. What is left is the rest, a fixed number of steps.

This rules things out. A push that grows with the size, so many steps for each event a place holds, would look at the zero. That is what the second crowding reading does, and it is how empty space
would push outwards by itself. **Under this reading, content can bend space and emptiness can't.**

This is a match, not a surprise. The known theory has the same fixed push: curvature times volume equals strength times content, and the content inside a patch doesn't change when sizes do.

### 4. One statement for every patch

Add up next + before − left − right over all cells of a patch. *Shape:* every inner event is the "before" of one cell, the "next" of another, and the left and right of two more: twice added, twice taken off. Only the four corners
of the patch are left. So

**first + last − left − right = −c × (content turns inside),**

exactly, for any patch, any beginning, and content at rest or on the move (K1). Read as counts, with one step of size worth a factor 2: first × last × 2^(c·turns) = left × right (K3). That is the bend of 4.4.35, measured there within a few
percent and exact here. There are no rows in the statement, so it doesn't single out an observer.

### 5. Two faces of one tick

![Left, a V of sizes with a red mark at its lowest point. Right, dots that climb by smaller and smaller steps and then fall, beside a straight grey line](figures/ct2_two_faces.png)

Two routes to gravity looked different: *content slows growth*, and *content slows clocks* ([core result 2.8](../../../../docs/AXIOMS.md)'s route). They are the same tick.

- **Nothing changes in time.** Then left + right − 2 × here = c at the content: sizes make a V with the mark at the bottom, and clocks run slowest there (K5).
- **Nothing changes from place to place.** Then next − now = now − before − c: growth slows, tick by tick, for good (K6). That is 4.4.35's rule.

### 6. The tent and the dome again

4.4.35 kept a miss: the bend weighs a place by its distance from the edge (a tent), but energy adds to a *tie* by (R² − x²)/(2R) (a dome; [4.5.6.2](../../4_5_6__shared-records/4_5_6_2__part-ties/README.md)). The tick gives the tent too. But the two are close relatives.
**Discount each turn by how much the patch has narrowed when it happens, and the tent becomes the dome, exactly** (K9). *Equation:* adding (width then ÷ full width) over the rows inside gives (R² − x²)/R. So no rule about a *place* can give
the dome, since the discount belongs to the stretch being asked about. It would have to come from what an edge carries.

### 7. Which way does content push?

![Left, two straight slopes that fall for ever, one each way. Right, a curve that levels out at a floor, and its mirror image falling away](figures/ct3_floor.png)

[Axiom 3c](../../../../docs/AXIOMS.md) says that the quantity an update keeps has a least value. It fixes which way neighbours pull. Can it fix this sign too?

**With sizes alone, no.** *Shape:* swap big and small. Motion and stretch don't notice, and −c becomes +c (K10). So nothing that treats big and small alike can choose. Worse, a fixed push has no floor either way: slide every size
along and the kept quantity falls without end. The floor needs something that tells big from small.

**With content's own energy, yes.** Something does tell them apart: a mark's clock. Where the size is bigger, more of the mark's own time passes per step of light, so it turns more often. [Core result 2.8](../../../../docs/AXIOMS.md)'s corollary on the price of energy (C70) puts it as: energy at a
place counts by the clock there. *Equation:* a mark's energy is m × (one fixed factor)^size. Keep one quantity for both, motion² + stretch² + the marks' energy. A push is what lowers it, so

- the size at the mark is pushed **down**, by an amount in step with how often the mark turns, which is **−c for each turn**, blind to the size, just as step 3 demands;
- and there is a floor, since no part of the sum goes below zero (K11). With +c the marks' part would fall without end, and sizes run away.

So a floor for size and content together picks −c. In short: *content pulls because a mark costs less where clocks run slow.* It is a known argument in new clothes: a field with positive energy that sources itself on content makes it attract.

**The price.** This trades the added sentence for two others: that energy counts by the clock of its place, which the project already lists as unproven, and that one kept quantity covers sizes and content together. The second is new. It is on paper and in smooth steps: K11 keeps
its total nearly, not exactly. And with three directions of space the known theory gives the overall size a *negative* energy, so this argument can't simply be carried over; there the shape of space has to do the pulling.

## What it could become

1. **Derive the added sentence.** Step 7 gives one way: show that one kept quantity covers sizes and content, and that energy counts by the clock of its place. Another: the meeting of [core result 2.13](../../../../docs/AXIOMS.md) is the operation: when two entries at a place meet, their steps add. If a turning mark *meets* the size of its place, its entry goes into the rest with no further choice. What it would take: a reason why
   a turn is a meeting with the size, and passing straight on isn't.
2. **The strength.** One number, the same for every turn. Nothing here sets it; it is where the strength of gravity enters.
3. **An exact kept quantity in whole numbers** for sizes and turning marks together.
4. **Two directions of space,** where light rays no longer make a grid and size alone can't carry the shape.

## Assumptions

- One direction of space, a grid of light rays with an event at every crossing. The size says how much an event counts for; on 4.4.35 the same thing was done by making more events. That the two agree is known geometry in the smooth limit, checked there, not proved.
- *Readings, not derived:* that the size of a place ticks by 2.11 at all, with 2.11's own reading (*a hidden order*, since Dec 29, 2026; *ensemble additivity* before), and that it keeps its motion from tick to tick as in axiom 3c.
- *Added:* a content turn enters the rest as −c; or, in its place, the two statements of step 7. How content moves is not set.
- Strength 1 is the marginal edge of axiom 3c, where the floor holds but isn't strict.
- "Emptiness can't bend" is a statement about this reading. Our own universe's growth is speeding up, so with more directions of space something else must enter.
- K1 to K10 are exact, on the patches and histories listed; step 4's argument (in Lean) covers every patch. K11 uses ordinary decimals and small steps.

## Known vs new

| Piece | Status |
|---|---|
| With one direction of space, curvature is the corner sum of the log of size on light rays | Known (conformal gauge) |
| Flat means the wave equation for that log; a push that grows with the size gives constant curvature (Liouville's equation) | Known |
| Strength 1 on a line from whole numbers; the form of a pull | From this repo (axiom 3c, core result 2.11) |
| **That form, read for sizes, leaves content one slot: a fixed push, blind to the size** | Ours; not found in a short search |
| **Crowding out fails: once-only losses are steady, and equal chances never pull** | Ours, short arguments |
| **The exact whole-number patch statement** | A telescoping sum; not found stated for this use |
| A push that lowers one shared energy; a positive-energy field of this kind makes content attract | Known (textbook) |
| **Sizes alone can't choose the sign, and a floor for size and content together picks −c, with −c per turn blind to the size** | Known ingredients; the reading through axiom 3c and turns is ours |
| **The dome is the tent discounted by the patch's width** | A one-line identity; not looked up |

## Sources

- The 1+1 stand-in and its size equation: see [4.4.35](../4_4_35__content-sets-growth/README.md).
- Conformal gauge and Liouville's equation: textbook; cited from general knowledge.

## Files

- [`tick.py`](tick.py): the size tick on the checkerboard of light rays, corner sums, the tick at other strengths, and the kept quantity.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): K1 to K11.
- [`figures.py`](figures.py) → [`figures/`](figures/): ct1 to ct3, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
- [`lean/`](lean/): the patch statement, and flat when nothing turns, for any number system with adding and multiplying; it reads the library's telescoping sum.
