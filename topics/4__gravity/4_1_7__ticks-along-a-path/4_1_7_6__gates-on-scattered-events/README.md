# Gates on scattered events: straight only where events lie dense

**Tree [4.1.7.6-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.1

![Two pictures of a clock's arrows on one random scatter each, going up through four gates. Left, events lie loose: the arrows spread widely and patchily, and paths that miss a gate come to 74 percent of the whole. Right, events lie dense: the arrows stay in a band along the straight path, and the strays come to 40 percent](figures/se1_carried_along.png)

*Picture:* the same clock, waiting as long, on two random scatters of events. **Where events lie loose it smears. Where they lie dense it keeps to the straight path.**

**What this is.** Two small tests in numbers, with their misses. On [square tiles](../4_1_7_5__near-zigzags-decide/README.md) big things go straight, but the tiles are put in by hand. Here the events lie scattered at random instead, with no grid. Two ways in print to add arrows over such a scatter are tried, both with the same borrowed weights. **On average over scatters a clock goes straight. On a single scatter, which is what one history is, it does so only where events lie dense for its wait.** Nothing here is in Lean, nothing is adopted, and it is all in one line of space.

> **Names:** a *scatter* is events thrown evenly at random over flat spacetime. A *square* is one radian of the clock's arrow on a side, in time and in space. *Loose* and *dense* are said in events to a square. *Gates* are openings around the straight path at four times on the way, and *strays* are what misses one.

## 1. First test: arrows carried along

A path hops from an event to any later one that light can reach. A hop weighs one half, and a stop minus one over the events to a square (Johnston 2008). The start is smooth, the gates are those of the tiles, and strays are a share of the whole's length at the end.

![Share of the whole from paths that miss a gate, for three waits. With 8 events to a square it goes 82, 73, 82 percent. With 32 it falls to 53, with 128 to 41. The average over scatters is 36 percent at the middle wait, and square tiles fall from 59 to 30 to 10 percent](figures/se2_shares.png)

- **On average it works.** The arrows averaged over scatters leave 36% strays after the wait of 64 tile steps. Tiles leave 30%, and 36% when each is cut in eight.
- **On a single scatter it depends on density.** At that wait the strays are 73% with 8 events to a square, 53% with 32, and 41% with 128.
- **Waiting longer doesn't help where events lie loose.** At 8 to a square the strays go from 82% to 73% and back to 82%.
- **Two checks that could have failed it.** A start at one event doesn't go straight (86% strays or more), as it shouldn't. An observer moving at half the speed of light finds the same shares, to within 0.14 of a percent on 600 scatters.

**Why it breaks.** Each event is a lone scatterer. It sends small arrows every way, and on a single scatter these don't cancel. They add to the whole, so the whole isn't kept. Its square grows by a rule that was written down before the runs:

> **growth of the whole's square = e to the power (wait) / (4 × events to a square)**

It held from a growth of a few hundredths to one of several million times ([check S2](checks_output.txt)). It is an estimate that the runs bear out, not a proof.

## 2. Second test: later hops less earlier ones

The second way in print carries no arrows along. It takes the table of hop sums from earlier to later events, takes away the same table turned over, and keeps its positive part (Johnston 2009; the Sorkin–Johnston state). That gives odds between any two sets of events, on any single scatter. The gates become a string of questions: is the clock found in the first gate, then in the second, and so on.

![Two pictures of the clock's arrows by the second way, on one scatter each. Loose, with 8 events to a square: odds of 7 percent of being found inside all four gates. Dense, with 32: 32 percent. For the smooth wave the odds are 88 percent](figures/se3_later_less_earlier.png)

| Wait, in radians | Events to a square | Strays, first test | Strays, second test |
|---|---|---|---|
| 10 | 2 | 90% | 92% |
| 10 | 8 | 82% | 83% |
| 10 | 32 | 79% | 77% |
| 10 | on average, or the smooth wave | 78% | 76% |
| 41 | 2 | 84% | 95% |
| 41 | 8 | 73% | 74% |
| 41 | 32 | 53% | 51% |
| 41 | on average, or the smooth wave | 36% | 39% |

- **It is no better.** The two tests don't ask quite the same question, but they stray alike. Both are built from the same weights.
- **The odds are sound, but the clock fades.** No odds pass one, on any scatter. But the odds that any detector finds the clock fall along the way, at 32 to a square and the long wait from 82% to 67%.
- **It doesn't fit an append-only record, as it stands.** Later events change the odds of earlier ones, by one to four points in a hundred. The hop sums of the first test don't have this trouble.
- **The region's edge isn't the cause.** A larger box and a diamond moved the strays by up to three points on average.

## 3. What was missed

The marks were set before running. These were missed:

- **First test:** strays that fall with every longer wait, at one density. The whole kept to a tenth, but for the densest scatters.
- **Second test:** strays that fall on every scatter where events lie loose. Strays within a quarter of the smooth wave's at 32 to a square and the long wait (51% against 39%). Odds of being found that hold along the way. Earlier odds left alone by later events.
- **A mark that was badly set:** a moving clock seen from rest was to stray like one at rest. It went along its slanted path with 48% strays against 53%, but its wait and its start weren't the same, so this shows only that it goes straight too.

The observer's mark was missed by a little on the first 12 scatters. It held on 48 fresh ones and then on 600, and the rule itself knows no observer, so the first miss was chance.

## 4. The next lead: density

**What the rule asks for.** A clock goes straight on one scatter while its wait is short beside four times the events in a square. A lighter clock has a larger square, so it has more room.

**A rough estimate, to be taken as one.** Say there is one event to each Planck square, the smallest size that physics usually speaks of. The rule was found in one line of space, and carrying it that far is a guess.

- **An electron:** the whole's square would grow by e in about 10¹⁷ years, some millions of times the age of the universe. Over that age, the strays that the scatter adds would come to under a tenth of a percent.
- **A proton, taken as one clock:** about 10⁷ years, which is too short. The time goes down with the cube of the mass, so by this rule density alone wouldn't do for heavy things.

**Three lines of space are untested.** There the printed sum runs over direct links only, with another weight for a hop, and it is right on average only as events get dense. Whether a single scatter behaves, and by which rule the whole grows, isn't known here.

**What it would take:**

1. The first test again in three lines of space, with the growth rule written down first.
2. If density isn't enough there, weights with which a lone event scatters less, or that keep the whole on every scatter. A search in print found none. One reason is a theorem (Bombelli, Henson and Sorkin 2009): from an even scatter no net with finitely many links at each event can be chosen without favouring a direction in spacetime. So the plain way to keep the whole, a few arrows in and a few out at each event, favours an observer.

## Assumptions

- Events scattered evenly at random, in flat spacetime with one line of space. Put in by hand.
- Both weights and both ways of adding are borrowed. Only two things about them connect with this theory's own pages: a stop's minus sign is the square of a quarter turn ([4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md)), and ticks squared count the events between two events, on average.
- A hop crosses a gate on a straight line. In the second test a detector is 1.5 wide and 2 long, and passing the gates means asking one row after another.
- The shares of the first test divide by the whole at the end, since nothing keeps the whole.
- Few scatters at the densest settings: three at 128 to a square in the first test, and three at 32 with the long wait in the second.
- Everything is checked in numbers only.

## Known vs new

| Piece | Status |
|---|---|
| The sum over chains with these weights is the known wave on average | Known (Johnston 2008) |
| The odds from later less earlier, on any scatter | Known (Johnston 2009; Sorkin 2011) |
| That this state depends on the whole region | Known (Afshordi and others 2012) |
| Gates around the straight path on a single scatter, by either way | Ours, as numbers. Not found in a short search |
| The growth of the whole on a single scatter, and its rate | Our estimate, borne out by the runs. Not searched for in print beyond the papers here |
| How little a clock strays at the Planck density | A guess from that rule, in one line of space |

Sources: S. Johnston, Particle propagators on discrete spacetime, Class. Quantum Grav. 25 (2008) 202001, arXiv:0806.3083, and Feynman propagator for a free scalar field on a causal set, Phys. Rev. Lett. 103 (2009) 180401, arXiv:0909.0944. R. D. Sorkin, Scalar field theory on a causal set in histories form (2011), arXiv:1107.0698. N. Afshordi and others, A ground state for the causal diamond in 2 dimensions (2012), arXiv:1207.7101. L. Bombelli, J. Henson and R. D. Sorkin, Discreteness without symmetry breaking: a theorem (2009), arXiv:gr-qc/0605006.

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the numbers above against the saved runs, and the plain facts on one small scatter. About a second.
- [`gates.py`](gates.py) with [`gates.c`](gates.c), and [`table.py`](table.py) with [`table.c`](table.c): the two tests, run by hand. They need gcc, and take from seconds to about twenty minutes. Their results are in [`runs/`](runs/).
- [`figures.py`](figures.py) → [`figures/`](figures/): se1, se2 and se3, from the saved runs.
