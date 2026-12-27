# The outer arrows cancel, for paths with one turn

**Tree [4.1.7.3-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.3

![Arrows laid end to end. They start with the paths that lose one tick, go round and round in rings that shrink, and end in the middle. One blue arrow goes from the start to the middle](figures/oc2_end_to_end.png)

*Picture:* one arrow for each path that goes out, turns once and comes home, while a clock at home counts 70 ticks. One tick turns an arrow by a thirteenth of a turn. The paths that lose one tick come first, all pointing one way, then those that lose two, and so on. There are 2,346 arrows, and **from start to end they come to only 139 arrow lengths**. The first ring already sets where the middle is. All the later rings close in on it.

**What this is.** The other half of [step three](../4_1_7_2__straight-path-has-most-ticks/README.md) of [the ticks along a path](../README.md). There, the straight path has the most ticks, and arrows near it nearly agree. Here, for paths with one turn, all the arrows are added, and the outer ones cancel. It is one exact line, however many ticks there are. **It fails when paths may turn as often as they like,** each counted once. Then the bent ones are too many. The physics is known. No axiom is added. The main file is [`Lean_4_1_7_3__OuterArrowsCancel.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_3__OuterArrowsCancel.lean).

> **Names:** *path*, *tick* and *leg* are as on [4.1.7](../README.md) and [4.1.7.1](../4_1_7_1__bent-paths/README.md). *Home* is the clock that stays, for a whole number N of ticks. A path *loses* the ticks that it is short of N.

## 1. Where a path can turn

![A diamond with a blue line of twelve ticks through its middle. Dots fill it above and below, in curved rows: dark ones near the line, light ones crowding at the top and bottom corners. One path goes out four ticks to a dot and comes back five](figures/oc1_where_to_turn.png)

*Picture:* every place to turn, for 12 ticks at home. Dark dots lose one tick, and the lightest lose ten.

Go out for a whole number of ticks, turn, and come home for a whole number of ticks. A triangle is known by its three sides, and here they are the wait at home and the two legs. So the ticks of the legs fix when the turn is and how far to the side (`turn_place_is_fixed_by_ticks`). Only the side is free, this one or that.

There is such a turn just when the legs have fewer ticks together than the clock at home (`squareToTheSide_pos_iff`). So the ways can be counted:

> **To each side there is one way to have two ticks, there are two ways to have three, three to have four, and so on, up to N − 1 ticks** (`one_more_way_to_turn_for_each_tick_more`).

*Shape:* each row of dots is one shorter than the row before. The more ticks a path loses, the fewer ways there are to lose them.

## 2. What is left when the arrows add

Let one tick turn an arrow by w. A path of k ticks has the arrow wᵏ, as on [step two](../4_1_7_1__bent-paths/README.md). Let S be the sum of the arrows of all the paths with one turn, to one side.

> **(1 − w)²·S = w² − ((N − 1) − (N − 2)·w)·wᴺ** (`arrows_of_paths_with_one_turn_cancel`)

*Why.* The counts 1, 2, 3, … rise evenly. Taking off what each row shares with the next, twice, leaves nothing of the whole middle. Only the two ends of the triangle are left.

- **The near end** is the part with wᴺ. That is the straight path's own arrow, stretched and turned. The stretch is about N times the difference that one tick makes, once N is large.
- **The far end** is w², one arrow, and it stays one however large N is. In S itself it is w²/(1 − w)², so it is longer when one tick turns an arrow only a little. In the first picture it is about four arrows long, and it doesn't grow with N.

So the size of (1 − w)²·S is at most 2·(N − 1) (`total_of_arrows_at_most_twice_ticks`), while there are (N − 1)(N − 2)/2 arrows. **The share that is left falls as one over N,** once N is large beside what one tick does to the arrow.

*Shape:* the arrows go round the middle in rings, each a little smaller than the last. A ring as small as nothing ends in the middle, and the first ring has already fixed where the middle is.

**The far paths don't matter, if they are faded out.** Fade the paths to nothing at 40 lost ticks out of 200. That leaves out 12,720 of 19,701 paths, and the total moves by less than a twentieth ([check S4](checks_output.txt), not in Lean). Cut them off sharply instead, and the cut is an end of its own, about as large as the near one.

## 3. What it does for each side

**For quantum theory:** section 2. If arrows of different paths add, one for each path, and an arrow goes only by its clock's count, then the paths near the straight one decide the total, among paths with one turn.

**For relativity: a clock can come home short by any number of ticks.** With one turn it can be short by one tick, by two, and so on until it has two left. To each side there are N − 1 − n ways to be short by n (`clock_comes_home_short_by_any_number_of_ticks`). A small loss can be had in more ways than a large one.

Both rest on the one count of section 1, and the build checks that they do ([both sides](../../../../docs/BOTH-SIDES.md)).

## 4. What it needs, and where it breaks

- **A tick must turn the arrow.** If it turns it by nothing, or by whole turns, all the arrows agree and nothing cancels (`without_turning_all_arrows_add`).
- **One turn.** Let a clock turn as often as it likes, and give it three ways to go: stay, or go to either side at three fifths of the speed of light. While the clock at home counts five ticks, one path has all five and six have four (`with_many_turns_more_paths_bend_than_go_straight`). Their arrows come to at least five arrow lengths, whatever a tick does (`sum_of_arrows_with_many_turns_does_not_cancel`).

![Two bar charts for twenty ticks at home. Left, one turn: bars that fall evenly from 18 to 1. Right, any number of turns: one path loses nothing, 23,256 lose one tick, about three million lose two, and nearly six million lose three](figures/oc3_how_many.png)

*Picture:* 20 ticks at home. On the left the counts fall evenly, which is what lets the arrows cancel. On the right they grow by the thousands before they fall. The straight path is the single one at nought.

With 80 ticks at home, still more than four fifths of the arrows' whole length is left ([check S5](checks_output.txt)). So **why big things go straight doesn't follow yet** from free turns with every path counted once. *What it would take:* a weight on each turn, for the arrow and not for the clock. That is known to work on a grid at the speed of light, where each corner brings a small quarter-turned factor (Feynman and Hibbs 1965). What such a weight is here, and whether it can be derived, is open.

## 5. Next steps

- **What does a turn weigh in an arrow?** It adds no ticks. But each path counted once gives too much to the bent ones. Weights that keep the total of the squares, as in the exchanges of [3.3.3.4.33](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_33__paths-follow-clocks/README.md), are the first thing to try.
- **Two turns, or three.** With two turns the ticks no longer fix the path: it can swing like a linkage. So the ways can't be counted without saying which of them count.
- **Step four, what ticks?** Still the open question of [the road](../README.md#5-next-steps).

## Assumptions

- Those of [4.1.7.1](../4_1_7_1__bent-paths/README.md#assumptions), the third included: the arrow goes only by the clock's count, so there is no field.
- **Put in by hand:** the arrows of different paths add, which is quantum theory's own rule. And which paths count: those with one turn and two legs of whole ticks, each once.
- The straight path is a clock at rest for a whole number of ticks. Any straight path of whole ticks is one, to an observer who moves along with it.
- The distance to the side is a square root, which may not be a fraction. The proofs use its square, and the arrows need only the ticks. So a path is counted by its ticks also where its turn isn't at a fraction, which is most of the time.
- **Each pair of whole ticks counts once.** The usual sum counts each place of the turn once, and its places are spread evenly. Here they crowd at the far corners, as the second picture shows.
- One line of space, flat. With more directions of space the ticks still fix the time of the turn and its distance. If each direction is one of a fixed number, the same sum is taken that many times.
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| Two legs of known length fix the turn | Known (Heron's formula with one sign changed) |
| The sum of k·wᵏ, by summing by parts twice | Known (textbook) |
| Paths far from the classical one cancel | Known (Dirac 1933, Feynman 1948; the method of stationary phase) |
| The exact line for whole ticks, with one arrow left at the far end | Ours, and short. Not searched for in print |
| With turns free and every path counted once, bent paths win | Known in kind: sums over paths need a weight for each corner, as in Feynman's checkerboard. The example with seven paths is ours, and small |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): checks in exact fractions, under a second. They test the statements on samples. The proofs are in Lean, except for S4 and the larger cases of S5.
- [`figures.py`](figures.py) → [`figures/`](figures/): oc1 to oc3.
- Worked values of the definitions: [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_3__OuterArrowsCancel.lean).
