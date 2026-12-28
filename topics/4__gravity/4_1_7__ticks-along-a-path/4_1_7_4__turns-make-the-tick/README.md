# The turns make the tick

**Tree [4.1.7.4-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.1

![Left: a fan of zigzags from one point, one of them in orange. Right: their arrows laid end to end, those with no turn first, then one, two, three and so on. Each group stands at a right angle to the last, and the whole ends on a circle one arrow in radius](figures/tt1_end_to_end.png)

*Picture:* a path that goes at the speed of light, and at each step goes on or turns. Twelve steps give 4,096 zigzags. On the right are their arrows, grouped by how often they turn. End to end they are 25 arrows long. **Together they come to exactly one arrow,** and so they do after any number of steps.

**What this is.** A trial. [The page before](../4_1_7_3__outer-arrows-cancel/README.md) ended on a question: turns cost no ticks, so what do they weigh in an arrow? Here is one answer, the known one of Feynman's checkerboard ([3.1.2](../../../3__quantum/3_1__why-i/3_1_2__checkerboard/README.md)), brought to paths with ticks. Let every leg go at the speed of light, so that no leg has a tick. Give a turn a weight. Then the ticks come back, **made by going on and turning together**. That a turn weighs a quarter turn follows from waits keeping their length. How much it weighs stays open. The main file is [`Lean_4_1_7_4__TurnsMakeTheTick.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_4__TurnsMakeTheTick.lean). Nothing here is adopted, and no axiom is added.

**Put in by hand: the tiles.** The zigzags run on square tiles in neat rows that stand still, with one line of space. That grid is borrowed from the checkerboard, because it lists every path once. **Nothing in the theory forces it.** It is the simplest version of a grid, not the most realistic one, so what is shown on the tiles is about the tiles and not yet about real space. [Section 5](#5-what-needs-the-tiles) says which parts need it.

> **Names:** a *zigzag* is a path of steps of one size, each to the right or to the left at the speed of light. It *turns back* where a step to the right is followed by one to the left. The *light readings* are as on [4.1.7.2](../4_1_7_2__straight-path-has-most-ticks/README.md).

## 1. All zigzags together are a clock that waits

A leg at the speed of light has no ticks (`light_speed_leg_has_no_ticks`). So a zigzag's own clock shows nothing, however often it turns.

Now give its arrow a weight at each step: one for going on, and one for turning. Add the arrows of all the zigzags, wherever they end.

> **The total is one fixed mark, once for each step. The mark is the weight of going on and the weight of a turn, added** (`arrows_added_over_all_zigzags_make_one_mark_for_each_step`).

One fixed mark for each tick is just what a waiting clock carries on [4.1.7](../README.md). So the tick of a waiting clock can be built from legs that have none. Going on and turning make it together. If a turn weighed nothing and going on kept the arrow's length, there would still be a mark for each step, and for it to be a tick, going on alone would have to turn the arrow. That the turns make the tick is the reading in which going on doesn't turn it.

*Shape:* each step doubles the zigzags. Each half is the whole before it, once for going on and once for a turn.

## 2. Why a turn weighs a quarter turn

A clock can wait in two ways: with its two directions alike, or opposed. Alike, every zigzag counts as it is. Opposed, those that end going the other way count with a minus, so a turn's weight does too. Turning then adds to the mark of a step, or takes from it. Ask one thing, that waiting changes no arrow's length, for both.

> **That holds exactly when the squares of the two weights make one, and the weight of a turn stands at a right angle to the weight of going on** (`waits_keep_length_if_and_only_if_turn_at_right_angle`).

Feynman's factor i at each corner is that right angle. Here it isn't put in. It follows from keeping the length. The same right angle comes from another question on [3.3.3.4.30](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_30__what-sets-a-clocks-rate/README.md): when does nothing move between two equal hands?

*Shape:* the two diagonals of a box are equal only if its corner is square.

**With these weights all the zigzags of so many steps, wherever they end, cancel down to one arrow,** however often they may turn (`arrows_of_all_zigzags_come_to_one_arrow`). The page before asked it of paths that come home to one place, each counted once, and those didn't cancel.

**The size isn't fixed.** Four fifths and three fifths will do, and so will three fifths and four fifths (`size_of_turn_weight_is_left_open`). In the known physics the size is the mass. So how fast the clock ticks is still put in by hand.

## 3. The ticks squared count the ways to turn back

![Two grids of light with the same blue straight path of six ticks. One observer reads 6 and 6, another 9 and 4. In both there are 36 dots, the places where a zigzag can turn back once](figures/tt2_little_squares.png)

*Picture:* one straight path of six ticks, as two observers see it. A zigzag that turns back once can do so at any orange dot. **Both count 36, and six times six is 36.**

On the way to one place there are as many zigzags that turn back once as the two light readings multiplied (`number_of_zigzags_with_one_turn_back`). That is the area of the rectangle on [4.1.7.2](../4_1_7_2__straight-path-has-most-ticks/README.md), which is the straight path's ticks, squared.

> **For relativity: the square of a straight path's ticks counts the zigzags to its end that turn back once** (`square_of_ticks_counts_zigzags_with_one_turn_back`), for every observer whose light readings are whole steps.

**For quantum theory: the total to one place spreads as a wave with mass.** Give each turn back a weight and add the arrows of all the zigzags to a place. Round every little square of the grid, the total is uneven by that weight times what stands at the near corner (`total_of_arrows_goes_round_little_square_of_zigzags`). That is the wave rule of a particle with mass, exact for steps of any size. *Since then* [3.3.3.4.38](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_38__one-last-event/README.md) reads that near corner as what one event sends on, for any log of events on a line.

Both rest on one count, how zigzags to neighbouring places are related by their turns back (`little_square_of_zigzags`). The build checks that they do ([both sides](../../../../docs/BOTH-SIDES.md)).

![The total at each place, in blue and red bands that curve like the dashed lines, along which the number of ticks is the same](figures/tt3_wave.png)

*Picture:* the total at each place, time going up. Its bands run along the lines of equal ticks. So **the arrow at a place goes by the ticks of the straight path to it,** more and more nearly as the steps get small ([check W4](checks_output.txt), not in Lean).

## 4. What happens to "the arrow goes only by the clock's count"

On [4.1.7.1](../4_1_7_1__bent-paths/README.md#2-what-is-put-in-and-a-rival-for-each) this was an assumption about paths whose legs tick. **It can't be asked of one zigzag.** Right and then left, or left and then right: both end at the same place, and neither has a tick. One turns back and the other doesn't, and their arrows differ (`arrow_of_one_zigzag_does_not_go_by_ticks`).

It comes back for many together: exactly for all the zigzags of a wait, and nearly for those to one place when the steps are small. So on this picture it isn't something that a path has. It is something that a crowd of zigzags adds up to.

That makes two pictures, and they shouldn't be mixed. In one the legs tick and the turns are free. In the other the turns count and no leg has a tick. A leg that ticks in the first is a crowd of zigzags in the second.

## 5. What needs the tiles

| Part | Without the tiles |
|---|---|
| A leg at the speed of light has no ticks | Holds as it stands |
| A turn weighs a quarter turn, if waits keep their length | The line itself speaks only of two weights and holds as it stands. To read it as two kinds of wait takes steps that can be counted and just two directions |
| One zigzag's arrow doesn't go by its clock | Holds as it stands, for paths that come in with a direction: two legs at the speed of light are enough |
| All zigzags together make one mark for each step | Needs steps that can be counted one after the other, but no places in rows |
| The ticks squared count the zigzags that turn back once | Needs the tiles. The area of the rectangle is still the ticks squared, so among scattered events the number inside it would stand in for the count, on average (known for causal sets: Bombelli, Lee, Meyer and Sorkin, Physical Review Letters 59, 521, 1987) |
| The total to a place spreads as a wave | Needs the tiles. This is the part that a sum over scattered events would have to do anew |

## 6. What is still missing

- **Step four, what ticks?** A candidate now: *the turns do.* It says how a tick can come from parts that have none. It doesn't say why there are turns, or why a turn weighs what it does.
- **Do big things go straight?** On the tiles they do, from a smooth start: on [the next page](../4_1_7_5__near-zigzags-decide/README.md) the zigzags near the straight path decide the total. Without the tiles it is open.
- **The size of a turn's weight.** Can it be derived, for instance from what else takes part in a turn? Weights in whole numbers alone give no mass between none and standing still ([4.4.20.1](../../4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md)).
- **More directions of space.** With one line there are two directions and one way to turn. How the checkerboard goes on to three is debated in print.

## Assumptions

- One line of space, flat, with one speed of light. Every step is of one size, so there is a grid of light: square tiles that stand still, put in by hand. In section 3 two observers use steps of different sizes to the right and to the left.
- **Put in by hand:** the arrows of different zigzags add. A zigzag's arrow is the weights of its steps, multiplied. The weights are the same everywhere and for both directions. Every zigzag counts once.
- A zigzag comes in with a direction, so its first step goes on or turns too. In section 3 it comes in going left and goes out going right.
- In section 2, that waiting changes no arrow's length, for a clock whose directions are alike and for one where they are opposed.
- "A clock that waits" is the total over all ends. The arrow at one place alone gets shorter as the crowd spreads.
- Section 3 counts turns back, each with one weight. That is the same as a weight for each step and turn, up to a factor for the number of steps ([check W5](checks_output.txt), not in Lean).
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| The checkerboard: legs at light speed, a small weight times i for each corner, and the mass as that weight | Known (Feynman and Hibbs 1965, problem 2-6; Jacobson and Schulman 1984) |
| A particle read as such a zigzag, and its clock as the product of its right and left times | In this repo before, on [4.4.20.1](../../4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md) (findings 10 and 11), as a reading |
| The weights (cos, i·sin) keep the length | Known (quantum walks: Meyer 1996, Bialynicki-Birula 1994) |
| Lattice paths counted by their corners | Known (combinatorics) |
| The wave rule on a grid of light | Known in kind (Klein–Gordon on a grid) |
| The ticks squared as the number of zigzags that turn back once | Ours, and short: a reading of two known counts. Not searched for in print |
| The tick of a waiting clock from legs with none, in Lean without real numbers or choice | Ours as a proof. The idea is the checkerboard's |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): five checks in exact fractions, under a second. The proofs are in Lean, except for W4 and W5.
- [`figures.py`](figures.py) → [`figures/`](figures/): tt1 to tt3.
- Worked values of the definitions: [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_4__TurnsMakeTheTick.lean).
