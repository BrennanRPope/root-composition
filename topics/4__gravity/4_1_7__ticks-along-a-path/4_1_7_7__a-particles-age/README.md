**Tree [4.1.7.7-W](../../../../docs/TREE.md)** · working · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at [4.4.29](../../4_4__time-study/4_4_29__the-hunt/README.md)

# Whose count is a particle's age?

**What this is.** A point is a unit of the grid, and a particle passes from point to neighbor: two readings adopted beside axiom 2a ([AXIOMS](../../../../docs/AXIOMS.md)). This page works out what they give, what they leave open, and which count could be a particle's age. Status: working, by hand and by small checks, nothing in Lean. Parent: [4.1.7](../README.md). No axiom, core result or claim rests on it.

**What is no longer proposed.** This page was first written for a sentence that also said "the points stay". That half is [withdrawn](../../../../docs/AXIOMS.md#withdrawn-proposals-kept-as-history). In its place stands a [proposal under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted): free points come and go, and a particle is a knot that takes some points with it. Nothing on this page has been worked out for points that a particle takes along.

**The answer: where a particle carries no point with it, its age isn't one point's count, and it isn't the counts of the points it passes, added up.** What happens to the particle on its way can give it, on the one grid tried and with a weight put in by hand. None of this needs points that stay.

## The picture

![A patch of grid at three moments. An orange bump is on the left, then in the middle, then on the right](figures/pa1_particle_passes.png)

*Think of a stadium wave.* The people only stand up and sit down, and the wave travels. The bump is drawn, not computed. The triangles are the drawing's choice, since the axioms fix no shape for the grid. The points are drawn standing still to keep the picture simple. Nothing adopted says that they do.

## What the axioms and the pages say

- Axiom 2a has points with neighbors, 2b gives each its own zero, and 3a speaks of an update *at* a point. So things happen *at* a point, more than once. That doesn't say that a point lasts for good.
- The reading *the log is made of events* names as those who take part "such points, or paths through them". One way to read that is to take the paths as the ones that particles take. The adopted readings don't settle it.
- On the hunt's pages on kept turns, waves and knots, a particle is a pattern over many points ([the hunt](../../4_4__time-study/4_4_29__the-hunt/README.md)). On [4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md) it is a crowd of paths from place to place.
- *Clock* is used both ways. In core result 2.8 clocks stand at places. In 2.6 a moving clock runs slow, for a frame in motion (C122), and on 4.1.7 a clock travels.

## Why not particles, or events?

| A point is | Quantum side | Relativity side |
|---|---|---|
| **a unit of the grid** | One particle can be here and there at once: that is two points tied (T1). Two alike particles need no names. Particles can come and go without a word on the points. Fields on a lattice work this way (known) | A mass slows the clocks at places, as core result 2.8 has it. But a grid that stood still would have a rest |
| **a particle** | Particles come and go, and 2a says nothing of points that do. Two alike particles can trade places and leave no trace, while points have links of their own that say which is which. Where a point *is* would have to be said by something else | Each particle has its own time. But empty space would have no points for light to cross. And in known physics an observer who speeds up counts other particles than one who doesn't |
| **one event** | Not tried here | Suits the shape of spacetime (causal sets, known). But a point has a next update, and an event is over at once |

This sorts the readings. It doesn't prove one. The first is adopted.

In print there is more against particles as the basic things. Under named conditions, a theory that is both quantum and relativistic has none that can be placed (Malament 1996; Halvorson and Clifton 2001). Among the conditions is that everything can be slid by as little as one likes. A grid can't, so they don't hold on it as they stand. They speak against the second row, and don't prove the first.

## The count, on the simplest grid

Here no point goes with the particle. Take the simplest grid, with one line of space. A particle steps one point to the right or to the left at each update, at the speed of light, so a slower particle is one that turns back often. In known physics a particle that arrives at three fifths of light speed has aged 80 where one that stayed has aged 100. At four fifths it is 60.

| What is counted | Stays | Three fifths | Four fifths |
|---|---|---|---|
| wanted | 100 | 80 | 60 |
| every point it passes, one each (A2) | 100 | 100 | 100 |
| the average of its turns back, weighed by the arrows' lengths, a turn weighing a fiftieth (A3, 16,000 updates) | 100 | 79.6 | 59.3 |
| the same, a turn weighing an eight hundredth (A4, 256,000 updates) | 100 | 80.0 | 60.0 |

Each number is over the same run of updates at all three speeds, and set to 100 for the one that stays.

**1. The points it passes: a miss.** There is one at each update, whatever the speed. So if every point counts at one rate and none is carried along, their counts can't be the particle's age.

**2. Its turns back: a hit, once the grid is fine.** Take all zigzags to one place and weigh each by the length of its arrow, so much for each turn back. The average number of turns goes with the time of the straight path, better the less a turn weighs. The bar set beforehand was one percent at a turn weighing a fiftieth, for longer and longer runs. That missed at four fifths, by a little over one percent, and a longer run didn't mend it. A finer grid did.

*Why, by hand:* of zigzags with r steps to the right and l to the left, 2·C(r − 1, j)·C(l − 1, j) turn back 2j + 1 times. With a weight w for each turn, going from j − 1 to j multiplies the share by w²·(r − j)·(l − j) / j². So the share is largest where this is one: for a small w and a run long enough that w·√(r·l) is large, near j = w·√(r·l). That is about w·√(4·r·l) turns, and √(4·r·l) is the time of the straight path. An even number of turns goes the same way, and on long runs the average is within a turn or so of the largest share.

*Why a longer run doesn't mend it:* the same line, kept to the next order in w, puts the ages at the wanted ones times 1 − w·(1/s − 1), where s is the wanted share. At a fiftieth that is 79.6 and 59.2, for any long run.

*What this isn't.* The average goes by the lengths of the arrows. The arrows themselves add and cancel, so it isn't an average of what is found. The weight of a turn, which is the mass, is put in by hand, and so are the tiles ([4.1.7.4, section 5](../4_1_7_4__turns-make-the-tick/README.md#5-what-needs-the-tiles)).

**3. Already here, and exact.** [4.1.7.4, section 3](../4_1_7_4__turns-make-the-tick/README.md#3-the-ticks-squared-count-the-ways-to-turn-back), counts a turn back only where a step to the right is followed by one to the left. Counted so, on the same tiles, the zigzags that turn back once are r·l in number, and that is the square of the straight path's ticks there (in Lean). It is a quarter of this page's 4·r·l, since a step there is one light reading. It points the same way: a particle's time has to do with where it can turn, and not with which points it crosses.

## Does this need points that stay?

No.

- **The miss of step 1** needs rows of updates that every path shares: one point passed at each update, all points counting at one rate, and none carried along. A point could be new at every update, and the count would be the same.
- **The hit of step 2** needs the even tiles, so that the steps to the right and to the left can be listed. It doesn't ask whether a tile's place was there before.
- **M1**, the bump on a ring, does use points that last from one update to the next: each point's next value reads its own last one. It is an example of passing and not a part of the count.

**Where points don't come in shared rows, the miss isn't shown.** For events scattered at random through space and time, a path passes more of them or fewer, and the longest chain of events between two of them goes with the time of the straight path, on average (known). So points that come and go could count a particle's age after all, if nothing puts them in rows. That is a reason to look at the proposal and no result for it.

**Where a particle takes points along,** those have counts of their own, and these could be its clock. Not tried. A clock that is carried also has a test to pass on the quantum side, which the proposal lists (*no trace*).

## What the two readings leave open

- **A word on moving frames.** By core result 2.6 a frame in motion has a clock that runs slow. Does a particle have a frame of its own? If it has, 2.6 would give its time, and the question is how a pattern carries a frame.
- **Something that holds a pattern together.** On the clock net in three directions, the rings and the knot that were tried shrink away (C101, C103). In a smooth field a knot kept its size with a cost that was added ([4.4.29.37](../../4_4__time-study/4_4_29__the-hunt/4_4_29_37__smooth-soup-knots/README.md)). M1 shows one bump on one ring keeping its shape, and no more than that.
- **New points.** Where space grows, new places have to come from somewhere ([4.4.37](../../4_4__time-study/4_4_37__where-events-are-written/README.md) lets one split), and 2a doesn't speak of it.
- **The shape of the grid.** Nothing here fixes it. The [clock proposal](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) has a reason to want triangles, where its counts are to give 2.11's pull ([3.3.3.4.40](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_40__counted-events/README.md)).

**What only the withdrawn half asked for: a grid at rest.** Axiom 2c says that no point can tell it is moving, and a grid that stands still picks out who moves over it. In one line of space, a history that is alike everywhere, with finitely many paths at each event, has one rest ([4.4.33](../../4_4__time-study/4_4_33__paths-and-frames/README.md)). The way out found there is a history with a beginning, where each place has a rest of its own and none is shared.

The question hasn't gone with it. The ages on this page use rows of updates that every path shares, and even tiles. Those pick a rest too, and they are put in by hand.

## Assumptions

- A point is a unit of the grid, and a particle passes from point to neighbor (the two adopted readings). Here no particle carries a point.
- For the ages: one line of space, even square tiles, one step at the speed of light at each update, and every zigzag counted once. All put in by hand.
- That a turn has one weight, the same everywhere, is put in too.
- M1 is one bump on one ring, with core result 2.11's tick at strength one. T1 is one pair of arrows.
- A1 and A2 are counts on short paths. A3 and A4 are floats made from exact counts, at three speeds. The argument for step 2 is by hand and for fine grids.

## Known vs new

| Piece | Status |
|---|---|
| Particles as things that a field does, and fields on a lattice | known: Dirac 1927, Jordan and Wigner 1928, Wilson 1974 |
| The zigzags that matter most turn back as often as the mass times the straight path's own time | known: Feynman's checkerboard; Jacobson and Schulman 1984, retold in [arXiv:1012.1564](https://arxiv.org/abs/1012.1564) (section 5) |
| One particle over two places is two places tied | known, and argued for in van Enk 2005, [arXiv:quant-ph/0507189](https://arxiv.org/abs/quant-ph/0507189) |
| Observers who speed up disagree on the number of particles | known: Fulling 1973, Unruh 1976 |
| Under named conditions, no theory that is both quantum and relativistic has particles that can be placed | known: Malament 1996; Halvorson and Clifton 2001, [arXiv:quant-ph/0103041](https://arxiv.org/abs/quant-ph/0103041) |
| Spacetime made of events | known: causal sets, Bombelli, Lee, Meyer and Sorkin 1987 |
| On events scattered at random, the longest chain goes with the straight path's time | known: Myrheim 1978; Brightwell and Gregory 1991; told in [arXiv:1903.11544](https://arxiv.org/abs/1903.11544) |
| The sorting of the pages here, and the table of what a particle's age isn't | ours, as a reading. Not new physics |

The arXiv papers were read in summary or in part. The other names and years are from general knowledge.

## Next steps

- Say what a particle's own time counts, without tiles and without a weight put in by hand.
- Try the count for a particle that takes points along, once the proposal says what a carried point's links do.

## Files

[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt) (under a second), [`figures.py`](figures.py) → `figures/pa1_particle_passes.png`.
