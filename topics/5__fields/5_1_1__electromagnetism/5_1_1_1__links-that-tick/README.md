# If links tick by the clocks' rules, their rule is forced

**Tree [5.1.1.1-O](../../../../docs/TREE.md)** · open · 5 Fields, matter, heat, flow › 5.1 Forces and their reach › [5.1.1 electromagnetism](../README.md) · also at 3.3

**Assumed here, and adopted nowhere:** *links tick by the same rules as clocks.* No [axiom](../../../../docs/AXIOMS.md) says so, and this page doesn't propose it. Everything below is an if-then. **Known:** the rule that comes out is light's own equations on a grid, without charges (the source-free lattice Maxwell equations, in the form of [Yee 1966](https://doi.org/10.1109/TAP.1966.1138693)), and so is all that follows from it.

![The demands and what they leave, each with a shape and its equation: two points with zeros of their own and the link between them; a reading that goes on as it went, with the pull on top; one table read rows first or columns first; the four squares at a link, with one way round drawn; the four pulls alike](figures/lt1_what_the_demands_leave.png)

*Picture:* a clock is pulled toward what its neighbors show. A link is pulled toward what the ways round it read.

**What this is.** Take a rule by which links read only links. A proof that five demands then leave one number to choose. Three are made of clocks as they stand here, *near links* is close to what is asked of clocks, and *no special direction* is added. What is left is the strength of the pull. The proof works the other way too, so among such rules the five together say neither more nor less than this one. The main file is [`Lean_5_1_1_1__LinksThatTick.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_5_1_1_1__LinksThatTick.lean). Parent: [5.1.1](../README.md).

> **Names:** a *link* joins a point of a grid to the next, and says by how much the two zeros are turned against each other (a lattice gauge field, with commuting turns). *New zeros* are a gauge transformation. A *way round* a link goes along the other three sides of a small square (a staple). What is *left over* is the way round less the link (the plaquette's curvature, the field strength). *Strength* is the square of the wave speed, in cells a tick.

## 1. What is asked of the links

| Asked | In plain words | Of clocks |
|---|---|---|
| **Own zero** | Every point may choose its zero anew, once for all ticks. What links do next doesn't notice | the same demand |
| **Own motion** | It doesn't notice zeros that drift steadily either. *A second demand, which choosing zeros once doesn't give:* it is what puts in "goes on as it went" | the same demand |
| **A hidden order** | Let a link tick here, and a link far away, on one shared table. Nobody can tell which came first | the same demand |
| **Near links only** | A link reads itself and the links that share a small square with it | neighbors, one step away |
| **No special place or direction** | The grid may be shifted, turned or held to a mirror. A link read from its other end changes its sign | not asked of clocks by any axiom. For them it is an extra condition, a pull that favors neither neighbor. **Added here** |

No one of the five is spare: for each, [checks.py](checks.py) has a rule that breaks it and keeps the other four.

**The clocks have a sixth,** a floor: the squared amount that a tick keeps has a least value (axiom 3c). It isn't asked of links here. It would set the sign of the strength and bound its size (section 5).

**And links alone.** The rule here reads links and nothing else, and no clock pulls on them. That is a condition of its own, it is put in by the form of the rule, and **own zero doesn't give it.** If a clock's hand is read against the same zero as the links at its point, a link may be pulled toward the gap between two hands, and new zeros still go unnoticed (`link_tick_pulled_by_clocks_keeps_own_zero`). Then an even turn on all links, which stays when links read links alone, swings back (`even_turn_stays_for_links_alone_and_is_pulled_back_by_clocks`). That is a weight, and light has none that anyone has measured. So own zero alone doesn't say why light has no weight.

*The same rules* can't mean the same formula. Pull a link toward the links beside it, as a clock is pulled toward the clocks beside it, and the outcome changes with new zeros. The [worked values](../../../../lean-causal-composition/CausalCompositionTest/Lean_5_1_1_1__LinksThatTick.lean) have one: 14 becomes 16, while the pull toward the ways round stays 19.

## 2. The proof, step by step

Write *A* for what all links read now, *b* for what one link read before, and *pull (A)* for the rest of its rule.

| Step | The shape | The equation | In Lean |
|---|---|---|---|
| **1. Own zero and own motion** | the reading climbs as it climbed, and a pull sits on top | next = 2·now − b + pull (A), with pull (A + new zeros) = pull (A) | `link_goes_on_as_it_went_and_adds_pull`, `pullOf_add_zeroGap` |
| **2. No rest** | in a mirror a link turns over and a rest doesn't, so a rest would be its own reverse | pull (0) = −pull (0), so pull (0) = 0 | `pullOf_zero` |
| **3. A hidden order** | a table ticked rows first or columns first | pull (A + B) = pull (A) + pull (B) | `pullOf_add` |
| **4. Near links, own zero** | turn zeros till every link but the far sides of the squares reads nought. What those read is what was left over | pull (A) depends on *way round − link* alone, one value for each square at the link | `unchanged_by_new_zeros_if_and_only_if_reads_only_what_is_left_over` |
| **5. No special direction** | turn the grid, or hold it to a mirror, and any square at a link lands on any other | every weight is the same number | `every_side_of_every_link_has_the_same_weight` |

> **next = 2·now − before + strength × sum of (way round − link),** one term for each small square that the link is a side of

In Lean: `link_ticks_by_the_clocks_rules_if_and_only_if_pulled_toward_ways_round`. On a grid with two directions or more the strength can be read off the rule, so there is just one (`strength_of_link_tick_is_unique`). With one direction there are no squares, and a link only goes on as it went.

Step 3 is where a straight pull, and so a linear equation, comes from. It isn't put in. It needs the mirror of step 2 as well. The argument is the one made for clocks on [3.3.3.4.21](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_21__hidden-order-gives-the-pull/README.md), and links take it over.

**Counted without the proof.** [checks.py](checks.py) gives a straight pull one free weight for each near link, and solves for the weights that pass:

| Directions | Near links | After own zero | After no special direction |
|---|---|---|---|
| 2 | 7 | 2 | 1 |
| 3 | 13 | 4 | 1 |
| 4 | 19 | 6 | 1 |

## 3. What follows

| | The shape | In Lean |
|---|---|---|
| **Each point keeps a count** (Gauss) | add up how the links out of a point move, less the links in. A square at the point pushes one link out and one in, so the sum never changes. It is the same for a pull that isn't straight | `count_at_point_kept_by_link_tick`, `count_at_point_unchanged_by_pushes_of_squares` |
| **A squared amount is kept** (the leapfrog energy), on a grid with finitely many points, so one that closes | twice the motions squared, plus strength × what is left over now × what was left over before | `squares_kept_by_link_tick` |
| **What is left over ticks as a clock does** (the wave equation) | round each small square it goes on as it went, and is pulled toward the same square one step over | `left_over_round_square_ticks_as_a_clock` |
| **Links in time add nothing to choose** (temporal gauge loses nothing) | let every point choose its zero anew at each tick. Then links in time come in, and the rule with them is fixed by the rule without | `links_in_time_leave_nothing_to_choose`, `count_through_time_kept` |

None of the four puts a condition on the numbers that links read.

*The count moves with a drift.* The rule doesn't notice zeros that drift steadily, and the count does (`count_at_point_moved_by_drift_of_zeros`). Read through the links in time, both the motion and the count are the same for any zeros.

## 4. Both sides

| | Relativity: light | Quantum theory: the arrow |
|---|---|---|
| **What fits** | Long ripples go at one top speed, whichever way they run: the root of the strength. They shake in two ways in three directions | New zeros on a link, and new zeros for the arrows at its ends, are the same change (`new_zeros_of_a_link_are_own_zeros_of_arrows_at_its_ends`) |
| **Where it comes from** | proved: what is left over ticks by the clocks' plain rule. So it has the clocks' top speed, *if* its strength is the clocks'. Two ways: [checks.py](checks.py), and known | proved, and immediate, for any way of turning in which two turns in a row add. This is the rule by which [4.1.7.11](../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_11__crowd-rule-link-by-link/README.md) carries an arrow along a link, as on [4.4.29.18](../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md) |
| **What is put in** | that the two strengths are equal. Short ripples go slower, and not equally in all directions, as for clocks | that what a link reads is what turns an arrow |

## 5. Where it stops

- **Turns with half a round.** If a turn forgets its whole rounds and has a half round, such as four steps to the round, a rest of half a round is its own reverse. Step 2 fails, and a rule with that rest passes all five demands (`tick_with_rest_of_half_a_round_has_the_clocks_rules_and_is_no_link_tick`). A bent pull can pass there too ([checks.py](checks.py)). With an odd number of steps there is no half round, and the theorem holds (its two conditions on numbers are by hand there, and in Lean for whole numbers and fractions).
- **Turns on a smooth circle.** Not covered. Those have a half round, and adding maps that don't scale can't be ruled out without asking for more, such as that the rule is continuous.
- **Turns whose order matters,** as for the weak and the strong force. Not covered. Leftovers don't add there.
- **A grid one or two points round.** Left out of the theorem. There the squares on a link's two sides share corners. The four facts of section 3 hold there as well.
- **Larger loops.** *Near links only* leaves them out. On a grid that closes, so are loops all the way round it, which new zeros don't change either.
- **Clocks that read the same links.** Left out by *links alone* (section 1). The clocks' own pull compares neighbors, and if the links it reads are these, they get a weight. Whether a clock's hand and an arrow are read against one zero is open.
- **The strength.** Its size and its sign aren't set by any of this. The floor would do that, if it were asked of links too: the strength would have to lie between nought and one over the number of directions, as for clocks. That is for an endless grid, or one an even number of points round. One an odd number round leaves a little more room, up to four ninths in three directions when it is three round. It is checked with the sharpest ripples in [checks.py](checks.py), and not proved here. So a strength that only comes in whole steps won't do, and whole numbers alone aren't enough. With fractions the five demands give the same rule.
- **Charges.** Each point holds its count where it is. Nothing here moves one or pushes one.
- **That links tick at all.** Assumed.

## Known vs new

| Piece | Status |
|---|---|
| The rule | Known: [Yee 1966](https://doi.org/10.1109/TAP.1966.1138693). In the same form, with its exact kept squares: [Xiao, Qin, Shi, Liu and Zhang 2017](https://arxiv.org/abs/1709.09593) |
| Links pulled by something else that turns with the same zeros get a weight, and new zeros still go unnoticed | Known: Stueckelberg 1938, and the Higgs mechanism |
| The count, the squares, the wave equation of what is left over, no loss from temporal gauge | Known, and standard: [Stern, Tong, Desbrun and Marsden 2007](https://arxiv.org/abs/0707.4470), [Christiansen and Halvorsen 2010](https://arxiv.org/abs/1006.2059) |
| A local function that doesn't notice new zeros reads only what is left over round squares | Known for lattice gauge fields: [Lüscher 1998](https://arxiv.org/abs/hep-lat/9808021), [Kadoh and Kikukawa 2005](https://arxiv.org/abs/hep-lat/0504021). Here for one link and its near links, where it is a few lines |
| On a grid, actions of a gauge field aren't unique, since larger loops may come in | Known: [Tong, lectures on gauge theory, chapter 4](https://davidtong.org/pdfs/teaching/gauge-theory/gauge4.pdf). *Near links only* is what removes them here |
| Light from simple rules on a grid that ask for no special direction | Known, by another road: [Bisio, D'Ariano and Perinotti 2014](https://arxiv.org/abs/1407.6928) |
| That a change far away mustn't show here, and a straight rule from it | Known for quantum states (Gisin 1990, Polchinski 1991), and it needs more than that alone: [Rembieliński and Caban 2019](https://arxiv.org/abs/1906.03869) |
| The theorem: an unknown update of links that meets the five demands is this rule, exactly and at finite spacing, with the straight pull drawn from a hidden order | **Not found in print**, in a search of these neighbors on Jan 2, 2027. Each step is elementary or standard. What may be ours is putting them together, in Lean without real numbers or choice. Not finding it doesn't show that it isn't there |

## Assumptions

- *Links tick by the clocks' rules*: the five demands of section 1. Not adopted, not proposed, and nothing else rests on them.
- A grid of squares with any finite number of directions, endless or wrapped round after three points or more, the same number each way.
- What links read are numbers that commute, in which twice a number is nought only for nought, and every map that adds is a multiplication. Both hold for whole numbers and for fractions (`noHalfRound_int`, `noHalfRound_fraction`, `addingScales_int`, `addingScales_fraction`).
- *Links alone*: the next reading of a link depends on its own reading before and on what links read now. Nothing older comes in, and no clock, arrow or charge.
- Only checked, not proved: the speed of long ripples, the number of ways they shake, and the range of the strength, and that no one of the five demands is spare.

## Future work

- A reason why links would tick, so that the if can be dropped.
- A reason why the clocks' pull doesn't read light's links, or a second zero.
- A charge that moves: what it has to push so that its count goes with it.
- The least value of the kept squares, in Lean.
- Turns whose order matters: whether any demand like a hidden order can be said of them.

## Files

- Lean: [`Lean_5_1_1_1__LinksThatTick.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_5_1_1_1__LinksThatTick.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_5_1_1_1__LinksThatTick.lean).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json). A second, and nothing in it rests on the proof.
- [`figures.py`](figures.py) → [`figures/`](figures/): lt1.
