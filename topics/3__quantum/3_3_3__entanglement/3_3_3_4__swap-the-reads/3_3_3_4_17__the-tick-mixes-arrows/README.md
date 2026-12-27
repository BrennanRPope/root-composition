**Tree [3.3.3.4.17-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# The tick already mixes arrows

**What this is.** The growing log of [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md) had one thing left by hand: that a birth may mix the arrows of a path's different answers, by a turn that keeps squares. This page finds such a step already in the theory. It is the clock's own tick. (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

**Dec 25, 2026. Proved, in Lean, for two neighbouring cells and every strength of pull.** Read a cell's value now and before as one arrow. Then a tick turns the arrows of two neighbours into each other. Their squares add up to the quantity that axiom 3c gives a floor. And the odds that a path crosses to the next cell in one tick are the pull's strength.

![Top left, two neighbouring cells with their values before, now and next, each pulled toward the other. Top right, the same tick read as two hands: a thing that stood here has one full hand here and none there; after a tick of strength one fifth the hand here has turned and kept four fifths by its square, and a hand there holds one fifth. Below, bars show the odds tick after tick, swinging between here and there](figures/tm1_two_hands.png)

*The picture:* give each cell a clock hand. How far along it points is how the cell moved. How far across is how much it stood off its neighbour. A tick passes a bit of each hand to the cell next door, turned a little. Nothing gets lost, because what the tick keeps *is* the squares of the hands.

Lean, 187 lines, with no real numbers and no choice: [`Lean_3_3_3_4_17__TheTickMixesArrows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_17__TheTickMixesArrows.lean). Checked besides: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

**Given** two neighbouring cells with values x and y, whose tick is that of core result 2.11 (`Ticks`): next = 2·now − before + strength × what the two neighbours are ahead, where both neighbours hold the other cell's value. The strength is a/(a + b): a parts of pull to b parts of rest. The size between them is t, with t² = a·b.

**The arrow of cell x** has two parts:
- along (`ahead`): (a + b)·now − (b·before + a·the neighbour before);
- across (`off`): t·(before − the neighbour before).

**Then,** with i for a quarter turn, in any commutative ring:
1. `arrow_turns`: (a + b) × the next arrow of x = (b + i·t) × its arrow + (a − i·t) × its neighbour's arrow;
2. `arrows_square_to_what_is_kept`: the squares of both arrows add up to (a + b)² × (motion² + strength × stretch), the kept quantity of axiom 3c;
3. `mixing_turns`, `mixing_is_the_tick`: for a = m², b = k² the same step is a turn of the log's record, in whole numbers;
4. `odds_of_crossing`: under the local rules of 3.3.3.4.16, a thing that stood at x is found at y one tick later in m² out of m² + k² runs: the strength of the pull;
5. `every_turn_is_a_tick`: read y from a zero turned by a quarter, and the tick is the plain turn by k to m, times a turn that both cells share. A shared turn never shows in where the thing is (`shared_turn_never_shows`). So every whole-number turn of two arrows comes from a tick;
6. `floor_leaves_a_true_mix`: if space has two directions or more, axioms 3b and 3c together leave both a and b above zero. Some stays, some crosses.

## How it was done

**1. Look at the sum and the gap.** The two cells share a common motion, which the pull doesn't touch. Their gap follows next = c·now − before, with c = 2 − 4 × strength. A gap that ticks like that goes round a circle: it is the shadow of a hand that turns by a fixed angle.

**2. One hand for each cell.** The sum's hand stays, the gap's hand turns. Add them and halve, and each cell has a hand of its own. The pull makes the two turn differently, and that is why the cells' hands mix. With no pull they wouldn't.

**3. The squares were there all along.** The kept quantity of axiom 3c looks odd, stretch now times stretch before. Written in hands it is just their squares added up. The floor under it is the plain fact that squares are never negative.

**4. The strength becomes odds.** The square of what crosses, over the square of the whole, is a/(a + b). So the floor's bound on a line, a strength from 0 to 1, says the same as that odds lie between 0 and 1.

**5. A miss on the way.** On a line, whole numbers allow only strength 1 (4.4.29.32.1.4, `floor_whole_strength`). Then the hands change places and nothing mixes. More directions of space rule that out: they share one floor, so along any one of them less than the whole can cross.

## What the script adds

| Tried | Found |
|---|---|
| ten strengths, one third among them (it needs the root of 2), exact | the arrows turn and their squares are kept, each time |
| a path left unread for several ticks at strength 1/2 | found next door in 1/2, 1, 1/2, 0 of the runs: it swings, it doesn't settle |
| the floor in one, two, three directions | the strength goes up to 1, 1/2, 1/3 |
| **a long line of cells at strength 1/3** | the arrow made the same way leans on cells further off. After one tick the thing is found two or more cells away in 0.81 % of runs, falling with about the fourth power of distance |
| the same with a mass | 0.05 %, and it dies off much faster |

The long line is the catch. The tick itself never reaches past the next cell, but this way of cutting it into one hand per cell does. [3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md) finds a way that doesn't.

## What is still assumed

| | |
|---|---|
| **No longer put in** | that arrows of different answers mix, that they do so by a turn, that the turn keeps squares, and how large the mix is (the pull's strength) |
| **A reading, not yet part of the theory** | that a path's answers can be *places*, and that a cell's value now and before is the arrow for being there. Whether to take it up is the maintainer's decision |
| **Meetings of two paths** | the tick here acts on one path. The birth that ties two, where what happens on one path hangs on what stands on the other, is taken as on [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md). It is drawn from the tick on [3.3.3.4.18](../3_3_3_4_18__one-tick-for-two/README.md) |
| **The strength** | any that the floor allows. [AXIOMS](../../../../../docs/AXIOMS.md) doesn't pick one |
| **Two cells** | each with both its neighbours alike, the pattern on which the floor was found |

**What each theory gives.** Relativity: the tick that syncs clocks and spreads at most one cell a tick. Quantum theory: arrows for *here* and *there*. It is one and the same step, seen from two sides.

## What came of it

**A lead worth following? Yes.** The step that syncs clocks, on the gravity side, is a quantum turn between two places. For one path at a time, the growing log now has nothing left by hand but readings: how records speak of *how often*, and that places are answers.

**What it could become**
- *A line of any length.* Done on [3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md): compare a cell with one neighbour instead of both, and the parts reach one cell.
- *A meeting from the same tick.* Done on [3.3.3.4.18](../3_3_3_4_18__one-tick-for-two/README.md): one tick shared by two paths ties them.
- *A strength for the theory.* The odds of crossing are now a thing one could count. What it would take: a reason that picks the strength below the floor's edge.

## Set down before the proof

The growing log of [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md) has one thing left by hand: that a birth may mix the arrows of a path's different answers, by a turn that keeps squares. This page asks whether the theory's own tick is already such a step.

**Given,** for two neighbouring cells, *here* and *there*:
- *the tick (axiom 3b, core result 2.11):* a cell's next value is twice its value now, less its value before, plus the pull's strength times what its two neighbours are ahead. Each cell's two neighbours hold the other cell's value, the pattern that the floor was found on;
- *the floor (axiom 3c):* the quantity that the tick keeps, motion squared plus strength times stretch, has a least value.

**Then,** for every strength that the floor allows:
1. from a cell's values now and before, one arrow can be made for each cell, so that a tick turns the two arrows into each other;
2. the squares of the two arrows add up to the very quantity that axiom 3c speaks of;
3. taken as a step of the log, the odds that a thing which stood here is found there after one tick are the pull's strength;
4. with a quarter turn of one cell's own zero, every whole-number turn of two arrows comes from some strength. So the tie's settings do too;
5. if space has two directions or more, the floor leaves room only for a true mix: some stays and some crosses.

*Pass:* one argument for all strengths, with no turn, no square and no odds among the givens. *Miss:* the arrow for a cell needs something other than cells' values now and before; a strength has to be picked; keeping squares has to be asked for.

**What each side supplies.** Relativity: the tick that spreads no faster than one cell a tick, the same one that syncs clocks. Quantum theory: arrows for *here* and *there*.

**Said beforehand.** One reading goes in: that a path's answers can be *places*, and that a cell's value now and before is the arrow for being there. The theory has not said this. Two cells are a small world; on a long line the arrow of one cell may lean on cells further off, and the script should say how far.

## How the bars came out

A pass on all five points. Two things to say plainly. The strength one third needs the root of 2 in its arrows, though not in its odds. And the catch said beforehand is real: on a long line the arrow of one cell leans on cells further off.

## Assumptions

- The tick has no rest term: the pull is counted from its rest (`tick_of_a_pull`).
- `odds_of_crossing` uses the local rules of 3.3.3.4.16 with fractions, and strengths m²/(m² + k²).
- `floor_leaves_a_true_mix` takes the floor on the pattern where all neighbours differ, as 4.4.29.32.1.4 does.
- The long line is checked with decimals on a ring of 256 cells, not proved.

## Known vs new

| Piece | Status |
|---|---|
| The tick is the leapfrog rule for waves; its bound on the strength | known: Courant, Friedrichs and Lewy 1928 |
| A second-order wave rule can be written as a first-order turn of a two-part arrow | known: Feshbach and Villars 1958, and symplectic integrators |
| Turns between neighbouring places as quantum steps | known: quantum walks (Aharonov, Davidovich and Zagury 1993) |
| An arrow cut to one place reaches past the light cone when only positive frequencies are used | known: Newton and Wigner 1949, Hegerfeldt 1974 |
| The clock-sync tick as the log's mixing turn; axiom 3c's kept quantity as the squares; the pull's strength as the odds of crossing | ours as a reading; not found in general knowledge, not searched for |

## Sources

- R. Courant, K. Friedrichs, H. Lewy, "Über die partiellen Differenzengleichungen der mathematischen Physik", Math. Ann. 100 (1928) 32.
- H. Feshbach, F. Villars, "Elementary relativistic wave mechanics of spin 0 and spin 1/2 particles", Rev. Mod. Phys. 30 (1958) 24.
- Y. Aharonov, L. Davidovich, N. Zagury, "Quantum random walks", Phys. Rev. A 48 (1993) 1687.
- T. D. Newton, E. P. Wigner, "Localized states for elementary systems", Rev. Mod. Phys. 21 (1949) 400.
- G. C. Hegerfeldt, "Remark on causality and particle localization", Phys. Rev. D 10 (1974) 3320.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) tm1.
