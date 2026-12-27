# The zigzags near the straight path decide the total

**Tree [4.1.7.5-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.1

![Left: zigzags go up from a smooth start, around a black straight path. At four stops there is a gate with an opening around the path. Blue zigzags pass every gate, orange ones miss at least one. Right: four bars that fall from 30 percent after 64 steps to 10, 2.5 and 0.8 percent after 4,096](figures/nz1_gates.png)

*Picture:* a clock that waits, as a crowd of zigzags at the speed of light. Put a gate around the straight path at four stops on the way. The orange zigzags miss a gate. **Added up, all that miss come to less and less, for a wider start and a longer wait.** What is left is made by the zigzags near the straight path.

**What this is.** A trial, and the part that [the page before](../4_1_7_4__turns-make-the-tick/README.md) left open: do big things go straight? For a clock that waits on the tiles they do, in Lean, by one argument for any number of steps and any weight of a turn but nought. The physics is known: a broad wave packet follows the classical path. The main file is [`Lean_4_1_7_5__NearZigzagsDecide.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_5__NearZigzagsDecide.lean). Nothing here is adopted, and no axiom is added.

**Put in by hand: the tiles.** The zigzags run on square tiles in neat rows that stand still, with one line of space. That grid is borrowed from Feynman's checkerboard, because it lists every path once. **Nothing in the theory forces it.** It is the simplest version of a grid, not the most realistic one, so what is shown on the tiles is about the tiles and not yet about real space. [Section 5](#5-what-needs-the-tiles) says which lines of the proof need it.

> **Names:** a *zigzag* and the *weights* of going on and of a turn are as on [4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md). A *crowd* is an arrow at each place for each way of going. How far *astray* a place is counts how many more steps went one way than the other, so the straight path is astray by nought. A *stray* is a zigzag that misses a gate. The square of a crowd is the squares of its arrows added, and its *length* is said by that square.

## 1. What "near" and "decide" mean

- **Near** is said in whole steps and in space. Choose some stops on the way. A zigzag is near if it is within so many steps of the straight path at each stop.
- **Decide** is said of the whole. Add the arrows of all the zigzags, wherever they end. The strays' part is compared with the length of the whole crowd. That length stays the same at every step (`squareUpTo_after`), so it can't vanish, whatever the arrows do.

> **Start smooth, over 2W places. Go on for W times W steps, in M equal stretches, and keep the zigzags that are within one stretch of the straight path at the end of each. The others together come to at most 4·M²/(s·W) of the whole,** for a turn that weighs s (`strays_add_up_to_little`).

So choose any small share of the way, one over M, and then W as large as you like. The kept zigzags are within twice that share of the straight path all along, and the strays come to as little as you like. A heavier turn helps too: *on the tiles, bigger things go straighter.*

The bound is a safe one and not a sharp one. It says something only once W is larger than 4·M²/s, and the bars in the picture fall faster than it does ([checks Z5 and Z6](checks_output.txt)).

**The strays aren't few or small. They cancel.** Take 256 steps and the middle place. End to end the strays' arrows there are 10²⁸ times as long as the total. Added up, they come to six thousandths of it (check Z6, not in Lean).

## 2. Why, in four steps

1. **A step moves a crowd astray only by how uneven it is** (`steadyAstray_oneStepOn`). A crowd that is the same at every place has nowhere to go. A small swap of the two ways of going takes out the shaking first.
2. **A step keeps how uneven a crowd is** (`unevenness_oneStepOn`), since it does the same at every place. So after n steps a crowd is astray by little more than n times its unevenness (`crowd_stays_close_to_straight_path`). A start over 2W places is uneven by at most two parts in W. After W times W steps that makes about W, which is little beside the way gone.
3. **What is far astray can't be much** (`squareAt_dropNear_le`), or the crowd as a whole would be astray by more than it is. So little is lost at each gate, and the losses add up to at most their number times the most (`rest_at_most_stops_times_share_astray`). What passes every gate is just the sum over the zigzags that were near at every stop (`crowd_near_at_every_stop_is_sum_of_zigzags_near_at_every_stop`).
4. **Between two gates light speed gives a zigzag no time to stray** (`isNear_all_along`). So near at the stops is near all along.

*Shape:* the second picture. A wide smooth start goes up as one straight band. A start at one place has every slant in it, and goes every way that light allows.

![Two pictures with time going up. Left, a smooth start stays a straight dark band. Right, a start at one place opens into a fan as wide as the turns let it](figures/nz2_wide_or_narrow.png)

So **the smooth start matters.** From one single place no straight path is picked out, and nothing here says that one is.

## 3. What it does for each side

**For quantum theory:** `zigzags_near_the_straight_path_decide_the_total`, for any smooth start, any weight of a turn and any stops. The arrows of all the zigzags are added, and those near the straight path decide what comes out.

**For relativity: going astray costs a clock its square.** Take the places reached in n steps of light, and send a clock straight to one of them that is d astray. Twice what it shows, squared, is n² − d² (`clock_astray_shows_less_by_square`). That holds when the clock shows a whole number of ticks on the way, for every clock that looks the same to all observers and adds at rest, and for an observer moving at any speed. So the path that the arrows pick out is the one on which a clock shows the most, as on [4.1.7.2](../4_1_7_2__straight-path-has-most-ticks/README.md), and near it a clock loses very little.

Both rest on one line: four times the two light readings are the steps squared, less the square of how far astray (`four_light_readings_are_square_of_steps_less_square_of_astray`). In the quantum result it says where the kept zigzags are: at places to which a clock shows nearly the most. The build checks that both use it ([both sides](../../../../docs/BOTH-SIDES.md)).

## 4. The way that failed first

The number of turns looks like the natural thing to group by, since the weight of a turn sets how many are usual. It doesn't work. Take 40 steps to the place straight on. The largest group has 8 turns back, and its arrows alone come to 131,434 times the total. The nine groups around it still come to 2,625 times the total ([check Z7](checks_output.txt)). Neighbouring groups point opposite ways and are huge, so they must all be there to cancel. **Being near in turns decides nothing. Being near in space does.**

## 5. What needs the tiles

| Line of the proof | Without the tiles |
|---|---|
| Lengths of crowds add (`CrowdAtMost.add`) | Holds as it stands |
| What is far astray can't be much | Holds as it stands |
| Small losses at the gates add up to a small loss | Holds, if each stretch makes no crowd longer |
| Going astray costs a clock its square | Holds as it stands: it speaks of the two light readings |
| Light speed bounds straying between gates | Holds in any world with a speed of light |
| **A step keeps the crowd's length** | **Needs the tiles.** It needs steps, and a turn that fits on each |
| **A step keeps how uneven a crowd is** | **Needs the tiles.** It needs every place to be like the next |
| **A step moves a crowd astray only by its unevenness** | **Needs the tiles,** and one line of space |
| **The kept crowd is the sum over the near zigzags** | The idea holds for any list of paths. This proof lists them on the tiles |

## 6. The same sum over scattered events

Let events lie scattered at random, with no rows, and let a path hop from one event to any later one. This is what is known, and what it would take. A first test is on [the next page](../4_1_7_6__gates-on-scattered-events/README.md).

- **What was lost before.** On [4.4.27](../../4_4__time-study/4_4_27__random-cells/README.md) the log's rule on random cells lost its waves. There each cell was written from one chosen diamond close by. A wave needs more than that: on scattered events its rule must reach over many events at once.
- **A sum over paths does reach that far, and it is in print.** Johnston (2008) adds over chains of events, with one weight for a hop and one for a stop. In one line of space the hops go to any later event, and the average over scatterings is the known wave of a particle with mass. In three the hops have no event between, and the average is that wave once the events lie dense. Shuman (2023) finds a whole family of such sums.
- **It is close to the zigzags.** Johnston's weight for a stop is minus the mass squared, for each event's share of spacetime. On the tiles a turn back has the same kind of weight, the square of a quarter turn. And as the ticks squared count the places to turn back once, so they count the events between two events, on average.
- **What would be missing.** Each single scattering strays from the average. And the length of the whole, which this proof leans on, isn't kept from step to step, because there are no steps. Johnston's paper doesn't take that up. The arrows there also have no two ways of going. A sum like the checkerboard's for scattered events didn't turn up in a first search.
- **A first test,** on [4.1.7.6](../4_1_7_6__gates-on-scattered-events/README.md): the gates of this page among scattered events, with Johnston's weights, in numbers. On average the strays cancel as here. On a single scatter they do so only where events lie dense for the wait, because the whole's square isn't kept. What is kept there is the net of forward and backward arrows.

## Assumptions

- Square tiles that stand still, one line of space, flat, and steps at one speed of light, all put in by hand.
- **Put in by hand:** the arrows of different zigzags add, and a zigzag's arrow is the weights of its steps, multiplied. The weights are the same everywhere. That a turn stands at a right angle to going on is taken from [4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md), where it follows from waits keeping their length.
- The start is smooth. In `strays_add_up_to_little` it is one hill over 2W places. Its two ways of going may have any arrows.
- The start lies at one time of the observer at rest. Another observer sees the same zigzags and the same sum, with the start at a slant. A crowd that moves across the tiles isn't covered: its arrows turn from place to place, which counts as uneven here.
- The strays are compared with the whole, over all the places where zigzags end. That they also come to little at the middle place is checked and not proved.
- In the result for relativity a clock shows a whole number of ticks on its way, as everywhere on [4.1.7](../README.md).
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| A broad wave packet follows the classical path | Known (Ehrenfest 1927) |
| The shaking that the small swap takes out | Known (Schrödinger's Zitterbewegung, 1930) |
| A quantum walk from a wide start spreads slowly, from one place fast | Known in kind (for instance Orthey and Amorim 2017) |
| What is far from the middle can't be much | Known (Chebyshev's inequality) |
| Gates at a few stops, with light speed between them, so that the strays are named zigzag by zigzag | Ours, and short. Not searched for in print |
| The bound for every number of steps and every weight, in Lean without real numbers or choice | Ours as a proof |

Sources for section 6: S. Johnston, Particle propagators on discrete spacetime, Class. Quantum Grav. 25 (2008) 202001, arXiv:0806.3083. S. Shuman, Path sums for propagators in causal sets (2023), arXiv:2307.08864. For the third row above: A. Orthey and E. Amorim, On the spreading of quantum walks starting from local and delocalized states (2017), arXiv:1706.06257.

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): checks in exact fractions, under a second, but for Z6, which is in floating point. The proofs are in Lean, except for Z6 and Z7.
- [`figures.py`](figures.py) → [`figures/`](figures/): nz1 and nz2.
- Worked values of the definitions: [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_5__NearZigzagsDecide.lean).
