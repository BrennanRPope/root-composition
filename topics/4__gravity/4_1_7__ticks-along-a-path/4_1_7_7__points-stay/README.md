**Tree [4.1.7.7-W](../../../../docs/TREE.md)** · working · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at [4.4.29](../../4_4__time-study/4_4_29__the-hunt/README.md)

# If points are units of a grid, what does a particle need?

**What this is.** The axioms ([AXIOMS](../../../../docs/AXIOMS.md)) start from points and their neighbors and don't say whether a point is a particle. This page takes one reading, that a point is a unit of the grid and a particle passes across it, and works out what it gives and what it asks for. Status: working, by hand and by small checks, nothing in Lean. Parent: [4.1.7](../README.md). A [proposal under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) rests on this page; nothing here is adopted.

**The answer: the reading fits most of what the pages already do, and a particle then needs a time of its own.** It can't be one point's count, and it can't be the counts of the points it passes, added up. What happens to the particle on its way can give it, on the one grid tried and with a weight put in by hand.

## The picture

![A patch of grid at three moments. The points stay where they are. An orange bump is on the left, then in the middle, then on the right. One point is ringed in blue all three times](figures/ps1_points_stay.png)

*Think of a stadium wave.* The people stay in their seats and only stand up and sit down. The wave travels. The triangles are the drawing's choice: the axioms fix no shape for the grid.

## What the axioms and the pages say

- Axiom 2a has points with neighbors, 2b gives each its own zero, and 3a speaks of an update *at* a point. So a point lasts, and things happen at it.
- The reading *the log is made of events* names as those who take part "such points, or paths through them". The second half has room for particles.
- On the pages that look for particles, a particle is mostly a pattern over many points: a kept turn, a wave, a knot ([the hunt](../../4_4__time-study/4_4_29__the-hunt/README.md)). On [4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md) it is a crowd of paths from place to place.
- *Clock* is used both ways. In core result 2.8 clocks stand at places. On 4.1.7 a clock travels.

## Why not particles, or events?

| A point is | Quantum side | Relativity side |
|---|---|---|
| **a unit of the grid** | One particle can be here and there at once: that is two points tied (T1). Two alike particles need no names. Particles can come and go while the points stay. Fields on a lattice work this way (known) | A mass slows the clocks at places, as core result 2.8 has it. But a grid that stands still has a rest |
| **a particle** | Particles come and go, and 2a says nothing of points that do. A point has its own zero and its own links, and nothing tells two electrons apart. Where a point *is* would have to be said by something else | Each particle has its own time. But empty space would have no points for light to cross. And in known physics an observer who speeds up counts other particles than one who doesn't |
| **one event** | Not tried here | Suits the shape of spacetime (causal sets, known). But a point has a next update, and an event is over at once |

This sorts the readings. It doesn't prove one.

## Whose count is a particle's age?

Take the simplest grid, with one line of space. A particle steps one point to the right or to the left at each update, at the speed of light, so a slower particle is one that turns back often. In known physics a particle that arrives at three fifths of light speed has aged 80 where one that stayed has aged 100. At four fifths it is 60.

| What is counted | Stays | Three fifths | Four fifths |
|---|---|---|---|
| wanted | 100 | 80 | 60 |
| every point it passes, one each (A2) | 100 | 100 | 100 |
| only its turns back, a turn weighing a fiftieth (A3) | 100 | 79.6 | 59.3 |
| the same, a turn weighing an eight hundredth (A4) | 100 | 80.0 | 60.0 |

**1. The points it passes: a miss.** There is one at each update, whatever the speed. So if every point counts at one rate, their counts can't be the particle's age.

**2. Its turns back: a hit, once the grid is fine.** Take all zigzags to one place and weigh each by the length of its arrow, so much for each turn back. The average number of turns goes with the time of the straight path, better the less a turn weighs. The bar set beforehand was one percent at a turn weighing a fiftieth, for longer and longer runs. That missed at four fifths, by a little over one percent, and a longer run didn't mend it. A finer grid did.

*Why, by hand:* of zigzags with r steps to the right and l to the left, about 2·(r·l)ʲ / (j!)² turn back 2j + 1 times, while j is small beside r and l. With a weight w for each turn, going from j − 1 to j multiplies the share by w²·r·l / j². So the share is largest near j = w·√(r·l). That is about w·√(4·r·l) turns, and √(4·r·l) is the time of the straight path. An even number of turns goes the same way.

*What this isn't.* The average goes by the lengths of the arrows. The arrows themselves add and cancel, so it isn't an average of what is found. The weight of a turn, which is the mass, is put in by hand, and so are the tiles ([4.1.7.4, section 5](../4_1_7_4__turns-make-the-tick/README.md#5-what-needs-the-tiles)).

**3. Already here, and exact.** On the same tiles, the ticks of the straight path, squared, are the number of zigzags that turn back once ([4.1.7.4, section 3](../4_1_7_4__turns-make-the-tick/README.md#3-the-ticks-squared-count-the-ways-to-turn-back), in Lean). It points the same way: a particle's time has to do with where it can turn, and not with which points it crosses.

## What else it asks for

- **A grid at rest.** Axiom 2c says that no point can tell it is moving. A grid that stands still picks out who moves over it. In one line of space, a history that is alike everywhere, with finitely many paths at each event, has one rest ([4.4.33](../../4_4__time-study/4_4_33__paths-and-frames/README.md)). The way out found there is a history with a beginning, where each place has a rest of its own and none is shared.
- **Something that holds a pattern together.** On the clock grid in three directions, the rings and the knot that were tried shrink away (C101, C103). In a smooth field a knot kept its size with a cost that was added ([4.4.29.37](../../4_4__time-study/4_4_29__the-hunt/4_4_29_37__smooth-soup-knots/README.md)). M1 shows one bump on one ring keeping its shape, and no more than that.
- **New points.** Where space grows, new places have to come from somewhere ([4.4.37](../../4_4__time-study/4_4_37__where-events-are-written/README.md) lets one split), and 2a doesn't speak of it.
- **The shape of the grid.** Nothing here fixes it. The [clock proposal](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) has a reason to want triangles, where its counts are to give 2.11's pull ([3.3.3.4.40](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_40__counted-events/README.md)).

## Assumptions

- A point is a unit of the grid, with links that don't change. This is the reading under trial.
- For the ages: one line of space, square tiles that stand still, one step at the speed of light at each update, and every zigzag counted once. All put in by hand.
- That a turn has one weight, the same everywhere, is put in too.
- M1 is one bump on one ring, with core result 2.11's tick at strength one. T1 is one pair of arrows.
- A1 and A2 are counts on short paths. A3 and A4 are floats made from exact counts, at three speeds. The argument for step 2 is by hand and for fine grids.

## Known vs new

| Piece | Status |
|---|---|
| Particles as things that a field does, and fields on a lattice | known: Dirac 1927, Jordan and Wigner 1928, Wilson 1974 |
| The zigzags that matter most turn back as often as the mass times the straight path's own time | known: Feynman's checkerboard; Jacobson and Schulman 1984, retold in [arXiv:1012.1564](https://arxiv.org/abs/1012.1564) (section 5) |
| Observers who speed up disagree on the number of particles | known: Fulling 1973, Unruh 1976 |
| Under named conditions, no theory that is both quantum and relativistic has particles that can be placed | known: Malament 1996; Halvorson and Clifton 2001, [arXiv:quant-ph/0103041](https://arxiv.org/abs/quant-ph/0103041) |
| Spacetime made of events | known: causal sets, Bombelli, Lee, Meyer and Sorkin 1987 |
| The sorting of the pages here, and the table of what a particle's age isn't | ours, as a reading. Not new physics |

The two arXiv papers were read in summary. The other names and years are from general knowledge.

## Next steps

- Say what a particle's own time counts, without tiles and without a weight put in by hand.
- Say how a grid can leave its places without a shared rest, in more than one line of space.

## Files

[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt) (under a second), [`figures.py`](figures.py) → `figures/ps1_points_stay.png`.
