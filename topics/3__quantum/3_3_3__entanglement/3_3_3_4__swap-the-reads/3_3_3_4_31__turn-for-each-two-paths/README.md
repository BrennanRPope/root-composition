# Do the axioms give two paths in one cell a turn?

**Tree [3.3.3.4.31-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3.3.4 Swap the reads

**What this is.** On [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) a clock's rate is how many paths run through its cell, if each two paths there add one fixed turn at each tick. That turn is put in by hand. **The axioms that were looked at don't give it, and they don't forbid it** (the meeting of core results 2.13 to 2.15, locality and a hidden order; put together by hand). Axioms 3b and 3c are tried on [3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md): on a clock made of paths, 3b does give some two of them a turn, and 3c gives none (3c by hand). A meeting only multiplies, so paths that meet get no turn for two. But one sentence is enough, and it is about motion: *paths that stand by in a cell show only as the cell's own zero running, and they do make it run.* That is axiom 2c, own motion, read on a clock made of paths. It asks for exactly what it gives: one and the same turn for each two paths, and not nought. The equivalences are proved in Lean for any rule by which a page's turn goes by the count of paths. The sentence is a candidate and is not adopted. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through.)

![How far a page is turned over how many paths run through the cell: a straight line, one bend everywhere, and a bend that doubles](figures/tt1_the_bend.png)

*Picture:* a tick turns a page by some number of marks, and the number goes by how many paths run through the cell. What two paths get *together* is the bend of that line. (The third line is drawn at a quarter of its height.)

## 1. What can be compared at all

A cell reads its paths against its own zero, and the zero may run. That gives every path the same extra turn. So part of any rule is only a choice of zero.

> **The turns for two are all that can be compared.** Two rules give the same turns for two, with any number of paths standing by, exactly when they differ by a zero of the cell's own that runs at one rate.
> (`same_turns_for_two_if_and_only_if_marks_differ_by_own_zero`)

A zero can lift the line and tilt it. It can't bend it.

## 2. Three places to look

**The meeting gives none.** Turn each path alone, as a tick does. By core result 2.14 the record of a meeting turns the way its paths do, so a crowd's turns multiply, and marks just add. That is the straight line (P2 does it on dials 1 to 3). A tick like that lets meetings group and lose nothing, reads only its own cell, and hides its order. So nothing on that list asks for a turn for two. Nothing there forbids one either: a turn that goes by the count hides its order whatever it is ([3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md), `turn_by_count_hides_order`).

**The items of the record give one that grows.** A meeting's record has an item for each path, k for each two, k·k for each three. Give the page one turn for each *item*:

> The turn for two is k with nobody standing by, and it grows 1 + k times with each path that does. On dial 0 there is none.
> (`turn_for_two_of_items_of_record`)

That is a turn for two out of the operation's own cross term, and on dial 1 it is no good for clocks. The rate runs away with the count, and the clock net is lost (P4, last picture). On a dial between nought and 1 it would run away more slowly: the turn for two is k(1 + k)ⁿ, nearly the same for each two while k times the count is small. Whether a dial may be that small here is open.

**Own motion is the place.** Axiom 2c says that a frame's zero covers how it moves, so moving can't be told from resting. Read it on a clock made of paths. The cell holds paths and nothing else, so how the clock moves has to be in how many there are. Let some paths *stand by*. If they are motion, they show in nothing but a zero that runs.

![A cell with three paths and none, one, two and three more standing by; its clock runs on by one more step for each](figures/tt3_standing_by.png)

> **That asks for one turn for all.** Paths standing by show only as the cell's own zero running, however many there are, exactly when each two paths get one and the same turn.
> (`turn_for_two_is_one_for_all_if_and_only_if_more_time_paths_only_run_zero`)

> **And a clock that can turn at two rates has a turn for two.** If the rate with some number of paths isn't the rate with none, some two paths on the way got a turn that they don't have alone.
> (`clock_with_two_rates_has_a_turn_for_two`)

*Why the first.* Letting one path stand by slides you one step along the line. It looks the same from there, but for a tilt, only if the bend there is the bend here. Go on one path at a time, and the bend is one everywhere.

## 3. The same demand on the quantum side

![Four paths were here and three come in: twelve squares, one small turn for each](figures/tt2_pair_picks.png)

> **One turn for each pair pick.** Each two paths get one turn, whoever stands by, exactly when two crowds put together get what each had, counted from an empty cell's marks, and that turn once for each pick of one from either.
> (`turn_for_two_is_one_for_all_if_and_only_if_pair_picks_add`)

The squares are axiom 1's cross term, the picks of one from each. So the two sides say one thing in two ways:

| On the quantum side | On the relativity side |
|---|---|
| each pick of one path from either crowd turns the page by one fixed amount | paths that stand by show only as the cell's own zero running |
| the amount isn't nought | they do make it run |

The turn that 3.3.3.4.30 put in by hand is this one (`pairTurn_equal_one_turn_for_each_pair`).

## 4. The one sentence

> **Each path adds the same bit of motion to its clock** (a candidate, not adopted): paths that stand by in a cell show only as that cell's own zero running, and they do make it run.

It isn't on the axioms page. There, 2c says that no point can tell it is moving. It doesn't say what in a cell *is* its motion. This sentence says it: how many paths run through it. By the results above it is the same demand as "each two paths in a cell add one fixed turn, not nought", so it is an assumption and not a derivation. What it gains is that it says the turn in the words of an axiom that is already there, and that it ties the two sides. How large the turn is stays open: it says how many paths it takes to get a clock going, as a mass does.

![The gap between two cells of 320 paths under three rules; only the turn for each pair follows the clock net](figures/tt4_which_turn.png)

*Picture:* with a turn for each pair, 320 paths in two cells follow the clock net for these 60 ticks. The turn is put in by hand, small enough that a full cell turns by one radian a tick; a faster full cell needs more paths ([3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md), S9). With each path turned alone they hardly stir in that time, and with a turn for each item of the record they are soon out of step (P4). And let the same paths stand by in both cells: with a turn for each pair the hand between the cells is the same at every tick, to the last digit (P5). Let them stand by in one, and its clock runs on (P6).

## 5. What it does for each side

- **For quantum theory:** it says which turns of a crowd mean anything, and that the turn for each two is axiom 1's pair pick, turned. A turn worked out from the whole record would grow without end.
- **For relativity:** it says what a clock's own motion would be made of, and that own motion leaves no choice but one turn for all. The clock net's rule comes out of it in trials only, as before, and near a limit.

No shared piece is offered yet. The equivalence speaks to both sides, but neither has a result of its own that rests on it: for relativity that would be the clock net's rule, or a whole tick of many cells that can't tell a common motion, as a theorem. The page is listed as a link ([BOTH-SIDES](../../../../../docs/BOTH-SIDES.md)).

## 6. Against what was set down

**No, for the axioms looked at, by hand:** a tick that turns each path alone meets all of those, and it has no turn for two. Axioms 3b and 3c were tried later, on 3.3.3.4.32: a clock made of paths that is pulled at all has a turn for some two. **Partly, with 2c read on a clock made of paths,** which AXIOMS.md doesn't do: then the turn is the same for each two, and it isn't nought if paths make the clock run. The ways to miss: a turn that the own zero takes away is not counted (section 1); the sentence is the answer in other words, and section 4 says so; the turn that goes by the record's items loses the clock net, and is kept here as a miss.

**What it could become**

- **What in a cell is its motion?** If something already on the axioms page answers that, the sentence is derived and nothing is added. One place to look is the pull (axiom 3b with core result 2.11): what a clock's motion gains, its neighbours lose, as paths do when they move over. That route must not take the clock net's rule as given. The rule is made of that pull, and the turn is meant to explain the rule. *Tried since* on [3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md): if a clock is made of paths that are kept, its neighbours see its hand and not its count, and it is pulled at all, the sentence follows (with some gaps that bring one path to an empty cell). It takes that there is a pull, and not the rule. The paths we have meet its conditions nearly.
- **Own motion for the whole tick.** Here paths standing by don't show in the *turns*. How readily paths move over does go by how many there are, and P5 leaves that out. For large crowds it hardly matters. As a theorem it needs a bound.

## How it was found

The meeting was the hope: the operation has a cross term, k·a·b, and a turn for two is a cross term. But the lift turns that cross term into a plain product, and the hope went with it. Counting the record's items brought it back in the wrong size, 1, 2, 4, 8. Asking what a clock would have to be, instead of what a meeting does, gave a straight question about a bent line: from where does it look the same? That is own motion, and it was already an axiom.

## Set down before any trial or proof

Each page of a record says how many paths run through a cell, and a tick may turn the page by an amount that goes by that count. A *turn for two* is what two paths together get beyond what each gets alone. Three places to look, in this order:

- **The meeting** (core result 2.13). Paths that share a cell meet by the operation. What turn does a crowd get if meetings group (2.14)?
- **The items of the record.** The meeting's record has an item for each pair. What if each item turns the page once a tick?
- **Own zero and own motion** (axioms 2b and 2c), read on a clock that is made of paths.

Expected by hand before the start: a meeting that groups gives no turn for two, since the lift only multiplies.

**Yes**, if the adopted axioms and named readings, with nothing added, give a turn for two that a cell's own zero can't take away, that isn't nought and that is the same for each two paths.

**Partly**, if they force some turn for two but not that it is the same for each two; or if they do so only with an axiom read in a way that AXIOMS.md doesn't have. Then name the reading.

**No**, if a tick with no turn for two meets all of them. Then show that a tick with one meets them too, name one single-purpose assumption that gives the turn, and show that it asks for no more than it gives.

One argument for every count, not count by count.

**Ways to miss that would be easy to hide:** a turn that a cell's own zero takes away, counted as a turn for two; an assumption that is the answer in other words, with that left unsaid; a turn that goes by the count and no longer gives the clock net.

**For each side**, whatever comes out: what it says about paths, and what it says about clocks.

## Known vs new

| Piece | Status |
|---|---|
| A rule whose bends are given is known up to a straight line; one bend everywhere is a square rule, and the cross term is a times b | known, textbook |
| Not telling a common motion makes the cost of motion go by its square | known: Galilean relativity |
| A turn for each pair of particles at one site; one more particle changes the rate by a fixed step | known: Bose–Hubbard sites, charging energy, a rotor's inertia; two cells of such paths (Milburn, Corney, Wright and Walls 1997) |
| A meeting's record has (1 + k)ⁿ less one, over k, items | known: the operation's own count ([2.13](../../../../../docs/AXIOMS.md)) |
| Own motion read on a clock made of paths, and that it is one demand with a turn for each pair pick | ours as a reading; the proof is short |
| All the Lean, for any marks that add and multiply, without choice | ours |

## Assumptions

- The count on the page is put in by hand, as on 3.3.3.4.30: a page says how many paths run through a cell.
- A tick turns a page by marks that go by the count in the cell and by nothing else. The marks may be of any kind that adds and multiplies in any order, a dial that wraps round included. In "a clock that can turn at two rates" it must also be possible to tell two amounts of marks apart.
- "Paths standing by" are paths that the turn counts and that don't move over. In Lean the statement is about the turns alone. P5 keeps what moves over the same.
- That the tick which turns each path alone meets the axioms looked at (locality, meetings that group and lose nothing, a hidden order) is put together by hand from results proved elsewhere. Axioms 3b and 3c are not among them: such a tick can't meet 3b on a clock made of paths (3.3.3.4.32).
- That a tick *with* a turn for two meets them too is in Lean for the hidden order only (3.3.3.4.30). That it reads only its own cell and loses nothing is by its form. Whether such a tick is still a multiplication by a cell's values (C119) was not looked at.
- In P4 the size of the turn for each two paths is chosen, as on 3.3.3.4.30, so that a full cell of the 320 turns by one radian a tick. Which rule follows the clock net is shown at that size and for 60 ticks.
- The sentence of section 4 is a candidate. Nothing on this page is adopted, and AXIOMS.md is not changed.
- Checked and not proved: P4, P5 and P6. P2 shows core result 2.14 at work for crowds of up to three and could not have come out otherwise.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_31__TurnForEachTwoTimePaths.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_31__TurnForEachTwoTimePaths.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_31__TurnForEachTwoTimePaths.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) tt1 to tt4.
