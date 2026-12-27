**Tree [3.3.3.4.19-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Hands on a line of any length

**What this is.** [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) found the turn that mixes arrows in the clock's own tick, for two neighbouring cells. On a longer line its hands leaned on cells far off. This page finds hands that reach one cell and no further, on a line or ring of any length. (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

**Dec 25, 2026. Proved, in Lean, for any number of cells and every strength of pull.** Compare each cell with *one* of its neighbours instead of both. Then each tick turns a cell's two parts into a mix of its own and those of the cells beside it. The whole tick comes apart into three moves: turn, step, turn back.

![Above, a row of cells with two dots each. In every cell the two dots are turned into each other, then the orange dot steps over to the cell beside it, then the pair is turned back. Below, three panels show where the thing that follows the path is found as the ticks go by, for strengths one tenth, one half and four fifths: a cone that never passes one cell a tick, with its front at the root of the strength](figures/hl1_turn_step_turn_back.png)

*The picture:* two rows of people side by side, holding hands in pairs. Every pair turns a little. One row takes a step along. Every new pair turns back by the same amount. If nobody had stepped, everyone would be back where they were. So all that moves, moves by the step, and the step is one cell.

Lean, 221 lines, with no real numbers and no choice: [`Lean_3_3_3_4_19__HandsOnALine.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_19__HandsOnALine.lean). Checked besides: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

**Given** a row or ring of cells, each with a next one and one before it (`Row`), whose values tick by core result 2.11's pull (`LineTicks`): next = 2·now − before + strength × what the two neighbours are ahead together. The strength from each neighbour is a/(a + b), and t² = a·b.

**The two parts of a cell** are those of 3.3.3.4.17, taken against the cell before it: `ahead`, how it moved, and `off`, how far it stood off that neighbour.

**Then**
1. `line_tick_turns_parts`: (a + b) × the next `ahead` = b × its own + a × the next cell's + t × the step between the two `off`s; and the same for `off` with the cell before. Nothing further away comes in. This holds on an endless line too;
2. `turn_step_turn_back`: for a = m², b = k² that is a turn by k to m in every cell, a step of the second part by one cell, and the same turn back;
3. `line_turns`, `line_table_is_the_tick`: on a ring of any size it is a turn of the log's record, so it keeps squares;
4. `odds_of_a_step`: a thing that stood at one cell is found there after one tick in k² out of k² + m² runs. Else it is in one of the two cells beside it. So it leaves with odds equal to the strength;
5. `squares_are_energy_and_drift`, `mirror_ticks`: the squares add up to the kept quantity of axiom 3c plus a drift term. Taken against the other neighbour, the drift counts the other way.

## How it was done

**1. What went wrong before.** On two cells, the neighbour on the left *is* the neighbour on the right. Stretching those hands to a line asked for a root of the whole line's pull, and that root reaches everywhere.

**2. Pick a side.** The same two parts, taken against one neighbour, need no root. The price is a choice between left and right.

**3. The choice is harmless.** Either side works, and each is the mirror of the other. Their squares differ only by a drift, which the tick keeps as well. Half of both together is the quantity that axiom 3c gives a floor.

**4. Three moves.** Written out, the mix is two turns with a step between them. A ring of two cells gives back the page before.

## What the script adds

| Tried | Found |
|---|---|
| rings of 2 to 9 cells, seven strengths from 0 to 1, exact | the parts turn as stated, and the squares never change |
| both choices of side | squares = kept quantity ± drift, and both stay the same |
| many ticks, nobody looking | after T ticks never more than T cells away; the front runs at the root of the strength, in cells per tick |

At strength 1 the front goes one cell a tick. That is the pace that nothing passes.

## What is still assumed

| | |
|---|---|
| **No longer put in** | that there are only two cells |
| **A reading, not yet part of the theory** | as on 3.3.3.4.17: a path's answers can be places, and the parts made of a cell's values are its arrow there |
| **A choice** | which neighbour a cell is compared with. Nothing that is kept depends on it but the sign of the drift |
| **The strength** | any from 0 to 1. [AXIOMS](../../../../../docs/AXIOMS.md) doesn't pick one |

**What each theory gives.** Relativity: one cell a tick at most. Quantum theory: parts that turn into each other. The tick that syncs clocks does both at once.

## What came of it

**A lead worth following? Yes.** The quantum step of one path is now a local step on a line of any length, and it is the clock-sync tick itself. The choice of side looks like the two ways that light can turn, left or right, and that is worth asking next.

**What it could become**
- *More directions of space.* Done on [3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md), for any number of directions: one part for each set of directions, and two mirrors in place of the turns.
- *Two paths on a line.* The shared tick of [3.3.3.4.18](../3_3_3_4_18__one-tick-for-two/README.md) with parts that reach one cell.
- *A mass.* A pull toward a cell's own rest slows the front further. What it would take: a turn inside the cell that doesn't undo itself.

## Set down before the proof

[3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) gives each of two neighbouring cells a hand that the clock's tick turns. On a longer line the hands found there leaned on cells far off. The tick itself never reaches past the next cell. This page asks for hands that don't either.

**The guess.** On two cells, a cell's neighbours on both sides are the same. On a line they are not, and a hand may have to pick a side: compare a cell with the neighbour on *one* side only. The parts stay as they were, `ahead` and `off`.

**Given,** for any row or ring of cells, each with a next one and a one before:
- *the tick (axiom 3, core result 2.11):* next = 2·now − before + strength × what the two neighbours are ahead together, with strength a/(a + b).

**Then,** for every strength from 0 to 1 and any number of cells:
1. a cell's two parts, made of its own values and those of one neighbour, are turned by each tick into a mix of its own and the next cell's, and no other;
2. on a ring the squares of all parts add up to the same total after every tick;
3. the tick comes apart into turns of two parts at a time: turn in each cell, step one part over by a cell, turn back. So it is a step of the log, for whole numbers k and m with strength m²/(k² + m²);
4. a thing that stood at one cell is found one tick later at that cell or the next one, and moves on with odds equal to the strength.

*Pass:* one argument for any number of cells and every strength, hands that reach one cell at most. *Miss:* a hand that needs more than its own cell and one neighbour; an extra rule for the ends; a strength picked.

**What each side supplies.** Relativity: nothing goes faster than one cell a tick. Quantum theory: parts that turn into each other and keep squares.

**Said beforehand.** Picking a side is a choice between left and right that the tick itself doesn't make. The other choice should work as well, as its mirror image. If the two totals of squares differ, the page should say what the difference is.

## How the bars came out

A pass, with one correction. The bar said the thing would be found "at that cell or the next one". It can be in either of the two cells beside it: one part steps left, the other sits between two cells. The odds of leaving are the strength, as said.

## Assumptions

- The tick has no rest term, as on 3.3.3.4.17.
- The log's turn is for rings, since a log has finitely many places, and for strengths m²/(k² + m²). `odds_of_a_step` needs a ring of two cells or more.
- The pace of the front is checked with decimals, not proved.

## Known vs new

| Piece | Status |
|---|---|
| Quantum steps made of two layers of turns with a shift between them | known: quantum walks and quantum cellular automata (Meyer 1996; Aharonov, Davidovich and Zagury 1993) |
| The wave rule on a line taken apart into two first-order parts, one for each side | known in the continuum and for staggered grids |
| The exact split of the leapfrog tick, at every strength, into turn, step and turn back, with parts made of one neighbour's values | ours; not found in general knowledge, not searched for |
| The clock-sync tick as the step of a path | ours as a reading |

## Sources

- D. A. Meyer, "From quantum cellular automata to quantum lattice gases", J. Stat. Phys. 85 (1996) 551.
- Y. Aharonov, L. Davidovich, N. Zagury, "Quantum random walks", Phys. Rev. A 48 (1993) 1687.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) hl1.
