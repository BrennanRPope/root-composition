# The ticks along a bent path: turns are free

**Tree [4.1.7.1-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.3

![Two dots joined by a straight line and by a wavy one, with time running across. The straight line has 18 ticks. The wavy one is 17 percent longer on paper and has 14](figures/bp1_straight_and_wavy.png)

*Picture:* two dots on paper, with time running across from one to the other. The clock on the straight line stays where it is. The one on the wavy line wanders off and comes back. **The wavy line takes more ink and counts fewer ticks.** What is used for getting about in space isn't there for time.

**Travelling along a curve costs time, like any travel. Only the instant of changing direction is free.** The wanderer's fourteen ticks all come from the legs between turns. The four that are missing were lost on those legs too, by moving. The turns took nothing away and put nothing on.

**What this is.** Step two of [the ticks along a path](../README.md). Step one was a straight run. Here a path is made of straight legs, each of whole own ticks, with a turn by any amount between them. Its clock counts the ticks of its legs, added up. That a turn adds nothing is split into two halves: no turn takes ticks away, and a turn undone on the spot leaves nothing. A third is needed for quantum theory's arrow. All are named assumptions, not axioms. The physics is known. The main file is [`Lean_4_1_7_1__BentPaths.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_1__BentPaths.lean).

> **Names:** *path*, *tick* and *mark* are as on [4.1.7](../README.md): a path is one clock's road. A *leg* is a straight piece between two turns.

## 1. Why a turn is free

![Left: two legs of four ticks each and, at the corner between them, nothing. Right: bars. The clock that stays has 18, the wavy line with free turns 14, and with a tick for each corner 26](figures/bp2_what_a_turn_costs.png)

> **A turn adds nothing.**
> *Given:* no turn takes ticks away; and a turn, undone on the spot, leaves nothing.
> *Then:* every turn puts nothing on the clock, by any amount, either way, anywhere.
> (`turn_adds_nothing`)

*Why.* Turn, and with no time gone by turn straight back. The two together leave nothing. Neither took anything away. So neither put anything on.

*Shape:* two lengths laid end to end that come to no length at all are both no length.

**Only lengths come in whole ticks.** No grid is used. Nor does a left turn have to be matched by a right one, or cost the same. What a turn costs may depend on where it happens and on the legs it joins.

So the count along a path is a sum over its legs:

> **A bent path counts the ticks of its legs,** added up (`clock_of_bent_path_equal_ticks_of_its_legs_times_one_tick`).

*Shape:* [step one](../README.md) says that each leg is a wait, seen by someone who moves. Lay those waits end to end.

## 2. What is put in, and a rival for each

The assumptions of step one stay. These are added, and each is in the statement.

| Put in by hand | In Lean | A rival that breaks it, and what it does |
|---|---|---|
| No turn takes ticks away | `NoTurnTakesTicksAway` | **the area at the corner:** what it cuts off is a gain one way round and a loss the other. A turn undone leaves nothing, but a right turn takes ticks away (`area_at_corner_takes_ticks_away`) |
| A turn undone on the spot leaves nothing | `UndoneTurnLeavesNothing` | **a tick for each corner:** never takes away, but there and back leaves two (`cost_at_each_corner_is_left_after_undoing`). **A cost that grows with sharpness:** the same, though all observers agree on it (`cost_by_sharpness_is_left_after_undoing`) |
| For the arrow only: it goes by the clock's count and by nothing else | `GoesOnlyByCount` | **the area between two paths:** the clocks agree and the arrows don't (`arrow_turned_by_area_does_not_go_by_the_count`) |

- **The first two together say exactly the same as "a turn is free".** A free turn meets both, and both make it free. Each one alone says less. So nothing is saved in what is assumed. The gain is two halves that can be judged, and broken, one at a time.
- **The second half carries the weight.** To judge it, ask whether anyone could tell that a turn undone on the spot had happened.
- **What a cost for corners would do.** At a tick a corner the wavy line of the picture has 26, more than the 18 of the clock that stayed. Any cost at all does this with corners enough: at a hundredth of a tick, cutting one zigzag into 26 small ones is enough ([check B4](checks_output.txt)).
- **What is measured.** Muons in a storage ring, turning at about 10¹⁸ times the pull of the Earth, live as long as their speed alone says, to a tenth of a percent (Bailey and others 1977, as given by H. R. Brown, [arXiv:0911.4440](https://arxiv.org/abs/0911.4440)). That is a limit and not a proof. From this we estimate that a cost of less than about 3·10⁻¹⁴ seconds for a turn of one unit of sharpness (rapidity) would not have shown. That pull over the speed of light is about 3·10¹⁰ units of sharpness in each second of the muon's own time, and a thousandth of a second shared among them is that much.
- **The third is false in a field.** A charge in an electric field has an arrow turned by the area between its paths. With more than one direction of space there are two exceptions more: a magnetic field, which turns the arrow by an area too, and spin, which is itself turned by the bending of the path, so its arrow doesn't go by the count alone. So this page is about paths with no field, and about an arrow without spin. If the legs go at the speed of light and have no ticks, it can't be asked of a single path, but only of all of them together ([4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md), a trial).

## 3. What it does for each side

**For relativity: a clock that went and came back counts less.** Two clocks part and meet again. One stayed, for a whole number of ticks. The other went along any bent path that moved at all. If both go forward, the one that went shows less (`clock_that_went_and_came_back_counts_less`). This is what a straight run couldn't say, since two straight paths that part don't meet again. All of the difference comes from the legs: each takes more of the home clock's time than it has ticks (`straight_run_takes_at_least_its_ticks_and_more_if_it_moves`).

**For quantum theory: the way a path bends doesn't show.** Two paths part, bend as they like and meet, and their arrows add, which is quantum theory's own rule and is put in. If the arrow goes only by the count, the square of the sum goes by how many ticks more one of them made, and by nothing else (`only_difference_in_ticks_shows_for_bent_paths`).

![Two ways round with eight ticks each. Left: the arrows agree when they meet. Right: the area between the paths turns them too, and they point opposite ways](figures/bp3_two_ways_round.png)

*Picture:* out one side and back, or out the other. Both clocks count eight. On the left the arrows agree. On the right an area turns them as well, a quarter turn each way, and they cancel.

**One statement for both:** any mark that goes by the count, and adds while waiting, is one fixed mark, once for each tick (`mark_that_goes_by_the_count_is_one_mark_for_each_tick`). The build checks that both results rest on the count ([both sides](../../../../docs/BOTH-SIDES.md)).

## 4. Next steps

- **Step three, the straight path has the most ticks,** for any two events: done on [4.1.7.2](../4_1_7_2__straight-path-has-most-ticks/README.md). Here it is shown when the straight path is a clock that stays.
- **Curves without corners.** A smooth curve is what many short legs come close to. Only paths made of legs are treated here.
- **Step four, what ticks?** Still open. One candidate to test is in [the intuitions](../../../../docs/INTUITIONS.md#brief-events-that-come-and-go-are-what-a-clock-counts).

## Assumptions

- Those of [4.1.7](../README.md#assumptions), and the three of section 2. The first two of the three amount to "a turn is free".
- What a path puts on its clock is what its legs put on and what its turns put on, one after another. A mark that belongs to a path only as a whole isn't covered, except for the arrow, where it is ruled out by the third assumption.
- What a turn costs goes by where it is and by the two legs it joins, and by nothing else. "Undone on the spot" means that the cost of the turn back is added with no leg between.
- Legs go slower than light, by times and places that are fractions, and each is a whole number of ticks long. Such directions come as close as one likes to any direction.
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| A clock's rate doesn't depend on how it turns (the clock hypothesis) | Known, and usually assumed in one piece. Here split into two halves that together say the same, each with its rivals. That is short, and wasn't searched for in print |
| Clocks that part and meet again differ | Known (Einstein 1905, Langevin 1911) |
| The phase of a path as a multiple of its proper time, and an extra phase by area in a field | Known (de Broglie 1924; the area is the textbook phase of a charge) |
| A cost that grows with bending | Known as a model of a particle, sometimes called rigid: for example [arXiv:1303.0483](https://arxiv.org/abs/1303.0483), which gets a particle of spin one half from it, at one chosen size of the cost. So if turns do cost something, spin is a place to look |
| Four rivals, each breaking one assumption, in Lean without real numbers or choice | Ours, and small |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): five checks in exact fractions, under a second. They test the statements on samples. The proofs are in Lean.
- [`figures.py`](figures.py) → [`figures/`](figures/): bp1 to bp3.
- Worked values of the definitions: [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_1__BentPaths.lean).
