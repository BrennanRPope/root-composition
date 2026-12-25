# Hands on a line of any length

## Set down before the proof

[3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) gives each of two neighbouring cells a hand that the clock's tick turns. On a longer line the hands found there leaned on cells far off. The tick itself never reaches past the next cell. This page asks for hands that don't either.

**The guess.** On two cells, a cell's neighbours on both sides are the same. On a line they are not, and a hand may have to pick a side: compare a cell with the neighbour on *one* side only. The parts stay as they were, `ahead` and `off`.

**Given,** for any row or ring of cells, each with a next one and a one before:
- *the tick (axiom 3, core result 2.11):* next = 2·now − before + strength × what the two neighbours are ahead together, with strength a/(a + b).

**Then,** for every strength from 0 to 1 and any number of cells:
1. a cell's two parts, made of its own values and those of one neighbour, are turned by each tick into a mix of its own and the next cell's, and no other;
2. on a ring the squares of all parts add up to the same total after every tick;
3. the tick comes apart into turns of two parts at a time: turn in each cell, step one part over by a cell, turn back. So it is a step of the log, for whole numbers k and m with strength m²/(k² + m²);
4. a strand that stood at one cell is found one tick later at that cell or the next one, and moves on with odds equal to the strength.

*Pass:* one argument for any number of cells and every strength, hands that reach one cell at most. *Miss:* a hand that needs more than its own cell and one neighbour; an extra rule for the ends; a strength picked.

**What each side supplies.** Relativity: nothing goes faster than one cell a tick. Quantum theory: parts that turn into each other and keep squares.

**Said beforehand.** Picking a side is a choice between left and right that the tick itself doesn't make. The other choice should work as well, as its mirror image. If the two totals of squares differ, the page should say what the difference is.
