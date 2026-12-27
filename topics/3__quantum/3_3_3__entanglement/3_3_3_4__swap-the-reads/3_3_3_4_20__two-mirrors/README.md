**Tree [3.3.3.4.20-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Two mirrors: the tick in every direction of space

**What this is.** [3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md) showed that on a line, the tick that syncs clocks is also a quantum step for one path, and reaches one cell. This page does the same for space: a line, a plane, three directions, or any number of them. (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

**Dec 25, 2026. Proved, in Lean, with one argument for any number of directions.** One tick is two mirrors, one after the other. The first works inside each cell. The second does the same with a step to the next cell on the way. A path then leaves its cell along each direction with odds equal to that direction's strength, and stays with the odds left over.

![Above, a cell drawn as a square with four dots at its corners. The first mirror passes them on inside the cell, the second passes them to the cells beside it and above it. Below, where the thing that follows a path is found in a plane after sixty ticks: a round ring that follows a circle, although the grid is square](figures/hl1_two_mirrors.png)

*The picture:* stand between two mirrors that meet at an angle. One reflection flips you, and two turn you, by twice the angle. The clock's tick is such a turn. The angle between its mirrors is one step to the next cell.

Lean, 384 lines, with no real numbers and no choice: [`Lean_3_3_3_4_20__TwoMirrors.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_20__TwoMirrors.lean). Checked besides: 7 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

**Given** any number of directions, each with a step to the next cell and one back (`Row`), which can be taken in any order (`Space`); a weight sᵢ for each direction and one more, c. Together N = c² + s₁² + s₂² + … (`whole`). The strength of the pull along direction i is sᵢ²/N.

**The parts of a cell.** One for each set of directions (`Corner`): two on a line, four in a plane, eight in space.

**The mirror** (`mirror`) leaves a part in place with weight c, or passes it with weight sᵢ into the set with direction i added or taken out. A minus sign keeps the directions apart.

**Then**
1. `mirror_twice`: a mirror done twice gives everything back, N times over;
2. `mirrors_meet`: do the two mirrors in both orders and add up. All that went along two different directions cancels, and what is left is each cell and its neighbours;
3. `two_mirrors_tick`: so with one mirror after the other, every part ticks by core result 2.11's pull along every direction at once: next = 2·now − before + Σ strengthᵢ × (what the two neighbours along i are ahead). This holds in an endless space too;
4. `mirror_reaches_one`: it reaches one cell, along one direction;
5. `mirror_turns`: in a finite space each mirror is a turn of the log's record, so squares are kept;
6. `odds_of_a_direction`, `odds_of_staying`: a thing that stood at one cell is found one step along direction i, one way or the other, in sᵢ² out of N runs, and still there in c² out of N.

## How it was done

**1. Read the line again.** On a line the tick was turn, step, turn back. Turned over once more, that is a flip, a step, and the same flip: two mirrors. A flip undoes itself, and that is far easier to stack than a turn.

**2. Stack mirrors.** Take a mirror for n directions. For one more direction use two copies, the second with its sign turned, and let the new direction pass parts between them. The turned sign makes every mixed term appear twice with opposite signs. That one step takes a line to a plane and a plane to space, so there is nothing special to do for three.

**3. The tick falls out.** Neither mirror knows about the tick. Both orders added up give the neighbours, and that sum is the tick.

**4. The leftover weight is the floor.** c² can't be below zero. So the strengths can add up to 1 at most. Axiom 3c's floor says exactly that: at most 1 on a line, one third each in three directions. The rule that keeps the clocks from running away and the rule that keeps odds from going below zero are one rule here.

## What the script adds

| Tried | Found |
|---|---|
| one to four directions, eleven sets of weights, exact | the mirrors, the tick and the kept squares, as stated |
| from every set of directions, up to three directions | one cell a tick, with the stated odds |
| one direction | the same three moves as 3.3.3.4.19, seen from the other side |
| a plane, 60 ticks | the front goes out round, close to the root of the strength (0.60 cells a tick against 0.58), though the grid is square |

At the floor's edge, one third for each of three directions, c is zero: a path never stays, and moves one cell every tick.

## What is still assumed

| | |
|---|---|
| **No longer put in** | a single line. Any number of directions works, and nothing here picks three |
| **A reading, not yet part of the theory** | as on 3.3.3.4.17: a path's answers can be places |
| **More than was needed, perhaps** | eight parts in space. [4.4.20.1](../../../../4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md) gets by with fewer in the smooth limit |
| **The strengths** | any that the floor allows. [AXIOMS](../../../../../docs/AXIOMS.md) doesn't pick one |

**What each theory gives.** Relativity: one cell a tick at most, along any direction. Quantum theory: parts that pass into each other and keep squares. The floor of axiom 3c is where they meet.

## What came of it

**A lead worth following? Yes.** The clock-sync tick is a local quantum step in space, not only on a line, and it needed no new rule. The gravity side of this work uses the same tick for how clocks spread their agreement, so both sides now lean on one step in three directions.

**What it could become**
- *Fewer parts.* Eight parts look like more than one kind of path side by side. What it would take: a way to split them that the grid respects.
- *A mass.* A pull toward a cell's own rest. What it would take: one more mirror that passes parts on without a step.
- *Two paths in space.* The shared tick of [3.3.3.4.18](../3_3_3_4_18__one-tick-for-two/README.md) made of these mirrors.
- *Curved space.* Strengths that change from cell to cell. What it would take: mirrors that still undo themselves when neighbours differ.

## Set down before the proof

[3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md) takes the clock's tick on a line apart into turn, step, turn back, with parts that reach one cell. Space has more directions than one. This page asks for the same with any number of them.

**The guess.** On a line a cell has two parts, *moved* or *not moved* along that line. With more directions, give a cell one part for each *set* of directions: two on a line, four in a plane, eight in space, like the corners of a cube. And build the tick from two mirrors, flips that undo themselves. A mirror leaves a part where it is, or passes it to the set with one direction more or less. The first mirror does that inside the cell. The second takes a step along that direction on the way.

**Given,** for any number of directions whose steps can be taken in any order:
- *the tick (axiom 3, core result 2.11):* next = 2·now − before + for each direction, its strength × what the two neighbours along it are ahead together;
- strengths s₁², s₂², … out of N, and what is left over, c² = N − s₁² − s₂² − …

**Then,** for any number of directions and any such strengths:
1. each mirror done twice gives everything back, N times over;
2. one mirror after the other is a step whose every part ticks by the pull above;
3. it reaches one cell, along one direction, in one tick;
4. on a finite world it is a step of the log, so it keeps squares;
5. the thing on a path moves along a direction with odds equal to that direction's strength, and stays with the odds left over, c² out of N.

*Pass:* one argument for any number of directions. *Miss:* a different trick for two and for three directions; a part that reaches further; strengths that the floor allows but the mirrors don't.

**What each side supplies.** Relativity: one cell a tick, along any direction. Quantum theory: parts that turn into each other and keep squares.

**Said beforehand.** The leftover c² must not be below zero. That is the floor of axiom 3c, which allows strengths that add up to 1 at most. If the mirrors work exactly up to there, the floor and the mirrors say the same thing. Eight parts may be more than space needs: 4.4.20.1 gets by with four in the smooth limit.

## How the bars came out

A pass on all five, with one argument: the step from n directions to n + 1. The guess about the leftover weight held too. One thing the bars left out: in a small world that closes on itself, a step along one direction could lead to the same cell as a step along another. `odds_of_a_direction` asks that it doesn't.

One check of the script failed first. It looked for the front where a thing that began in a *single* cell is most often found, and in a plane that is not the front: most of it trails behind. Started from a small smooth hump, the ring is clear.

## Assumptions

- The tick has no rest term, and the strengths are the same everywhere.
- The turn of the log and the odds are for finite spaces, since a log has finitely many places, and for whole-number weights.
- `odds_of_a_direction` asks that two steps along a direction don't lead back and that no other direction leads to the same cells.
- That 3c's floor stops the strengths at a sum of 1 is from 4.4.29.32.1.4, not proved again here.
- The round front and its pace are checked with decimals, not proved.

## Known vs new

| Piece | Status |
|---|---|
| Flips that anticommute, stacked one direction at a time | known: Clifford algebra |
| One part for each set of directions on a grid | known: Kähler–Dirac fields on a lattice (Becher and Joos 1982), staggered fields (Kogut and Susskind 1975) |
| A walk made of two reflections, and that two reflections make a turn | known (Szegedy 2004) |
| Quantum walks as fields on a grid | known, and an active field |
| The leapfrog tick, exactly and at every strength the floor allows, as two mirrors that reach one cell, in any number of directions | ours; looked for briefly, not found in this form |
| The leftover weight as axiom 3c's floor, and the clock-sync tick as a path's step | ours as a reading |

## Sources

- P. Becher, H. Joos, "The Dirac-Kähler equation and fermions on the lattice", Z. Phys. C 15 (1982) 343.
- J. Kogut, L. Susskind, "Hamiltonian formulation of Wilson's lattice gauge theories", Phys. Rev. D 11 (1975) 395.
- M. Szegedy, "Quantum speed-up of Markov chain based algorithms", FOCS 2004.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) hl1.
