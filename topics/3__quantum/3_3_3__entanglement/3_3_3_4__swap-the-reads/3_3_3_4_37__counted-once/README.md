**Tree [3.3.3.4.37-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Why would a clock tick on every page?

**What this is.** Two far-apart clocks share something. Fix one reading of the far clock: what each reading here holds together with it is one *page*. [3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md), [3.3.3.4.35](../3_3_3_4_35__log-of-events/README.md) and [3.3.3.4.36](../3_3_3_4_36__one-shared-action/README.md) all assume that a clock's tick holds on every page. This page looks for a reason. Parent: [3.3.3.4](../README.md).

**The answer: counting is a reason, for clocks on a line.** Say that a clock's reading is *the total of the actions that stand behind it, each event counted once*. Then on a line the tick isn't assumed. It comes out, on every page, with a straight pull of strength one to each side. Arrows follow from the same piece. Both are proved in Lean. **What is still assumed is what a reading is.** That is another assumption than ensemble additivity (under core result 2.11 until Dec 29, 2026, and worth as much as the hidden order under it now), and not a weaker one. In a plane and in space, no tick was found for clocks, in the neighborhoods tried.

## The picture

![Two triangles of dots. Left: the events behind the next reading, blue behind the left neighbor only, orange behind the right one only, purple behind both. Right: the same with a far clock's triangle beside it, in gray, and one circled event where the two meet](figures/co1_behind_the_next_reading.png)

*Left:* behind the next reading stands what is behind either neighbor, and the new event itself. What is behind both is what is behind the reading before.

*Right:* on the page of a far reading, leave out what that reading already has, and count the rest. The same line holds for the rest.

## The steps

**1. The piece.** Take one event and ask how it reaches the readings. Say that how it reaches the next one is a mix of how it reaches some earlier ones, and something left over. Now let every event bring any amount it likes to a page. Then the page's total follows the same mix:

> **A step that holds for each single event holds on every page** (`step_of_each_event_holds_on_every_page`).

*Shape:* a table with a row for each event. What holds in each row holds for the column sums, however the rows are weighted. It is a small fact, and all the rest of this page is drawn from it.

**2. Any log at all.** A new event has two parents. Behind it stands what is behind the left one or the right one, and itself. Count each event once. Left and right together count twice what is behind both, so take off what is behind the reading before. Then on every page (`action_behind_next_reading_on_every_page`):

**next = left + right − before + own − extra.**

*Own* is the new event's action, unless the far reading already has it. *Extra* is the actions of the events that stand behind both neighbors, and neither behind the reading before nor behind the far one. Four things are asked of the log, and each is needed: behind the new event stands what is behind either parent, and itself; the new event is behind neither parent; what is behind the reading before is behind the left parent; and it is behind the right one.

**3. On a line nothing is extra.** Read each place and time by its two light directions. The overlap of the two neighbors' pasts is then exactly the past of the reading before (`action_behind_next_reading_on_a_line`). So this is step 2 with nothing left over, and not a second proof.

**4. That is a clock's tick.** For any far reading that doesn't have the new event behind it (`clock_on_a_line_ticks_on_every_page`):

next = now + (now − before) + (left − now) + (right − now) + own.

The clock goes on as it went, and is pulled straight, by one for each step of gap to either side. At this strength the reading now drops out: it comes in twice from going on, and goes out once to each side. So any number may stand for it. That suits this net, where a clock has no reading at its neighbors' moment. What the tick comes to is next = left + right − before + own. Nobody put in that a clock keeps its motion or feels its neighbors.

**5. Arrows.** Let pairs be born at events, and let each half go its own way. What a pair holds here and there is

ψ(here, there) = sum over events of (the arrow it is born with) × (ways to here) × (ways to there).

Every way to the next place comes through one of the places before. So one side's step changes only the ways to here, and it does so on every page of the other side alike (`step_of_pair_arrow_on_every_page`). What two clocks share is a table of the same form, with *behind or not* in place of *ways* (`jointAction_equal_own_actions_minus_pairTable`).

*The one difference:* for a clock an event counts once, however many ways lead there. For an arrow it counts once **for each way**.

## Both sides

| | What the piece gives | Proved |
|---|---|---|
| **Clocks (relativity)** | in any log, on every page: next = left + right − before + own − extra; on a line nothing is extra, and it is a clock's tick | `action_behind_next_reading_on_every_page`, `clock_on_a_line_ticks_on_every_page` |
| **Arrows (quantum)** | one half's step acts on every page of the other half | `step_of_pair_arrow_on_every_page` |

*Thin on the clocks' side:* that a reading is such a total is put in. *Thin on the arrows' side:* that arrows of different ways add is quantum theory's own rule, and is put in.

## What stays assumed, and is it less?

| | Ensemble additivity | Counted once, here |
|---|---|---|
| **Speaks of** | the pull: a tick adds up member by member over many runs | a reading: it is the total of the actions behind it, each event once |
| **Also needs** | own zero and own motion | two parents for each event, and a regular log on a line |
| **Gives** | a straight pull of any strength, in any number of directions | the tick itself on every page, with strength one, on a line |

**Not weaker, but of another kind.** It says more about a clock than ensemble additivity does, and it covers less.

**Is it the circle again?** The adding hasn't vanished. It was a demand on the pull, over many runs. Now it sits in the word *total*, over the events of one log. That is counting a collection, which is where the theory starts ([axiom 1](../../../../../docs/AXIOMS.md)). It is close to a named reading, adopted with 3.3.3.4.35: each event has an action, an amount. The action behind a reading is then the total over the events behind it, each counted once. That the action turns an arrow is under review, and isn't used here. New here is that a *clock's reading* is that total. This page doesn't rest on the reading: its theorems hold for such totals, whatever a clock is.

**One number on every page can't be done,** as 3.3.3.4.35 found, and that stands. A tick here doesn't write a number. It writes an event with its parents, and the numbers for all pages follow from what stands behind it (check C4).

## Where it stops, and what was tried besides

- **More directions: a miss for clocks.** Of the neighborhoods tried, on a plane the four nearest places and the four corners, in space the six nearest and the eight corners, none has a tick at any strengths. The check is exact for these four: it works in fractions, and a log five rows deep already rules out every strength (check C7). Not tried: readings further off, both sets of neighbors together, other nets, and rules that aren't a fixed mix. It isn't a Lean proof. The overlaps of the neighbors' pasts are no longer the past of one reading. For arrows step 5 holds in any number of directions. For clocks one would have to say how much an event counts by the way it reaches a reading, and that would be put in by hand.
- **The strength isn't free.** Of 961 pairs of strengths tried, only one to the left and one to the right can count events once (check C5).
- **Balance of pushes: empty as a reason.** If the pushes balance for each reading, they balance over all pages together. Two pages may still miss by opposite amounts (check B1).
- **A clock at rest.** It counts its mass times its time, which is an action too. But a clock that counts only its own events shares nothing with a far one (check C8). The clock of this page counts everything it has heard of.
- *A slip on the way:* a first trial found no shared step at all. It had looked at the edge that faces away from the far clock. Seen from the right side, the smallest shared step is the action of one single event, where the two edges meet (circled in the picture; check C3).

## What it could become

- **Why would a clock count what it has heard of?** This is the weakest spot. *Since then* [3.3.3.4.38](../3_3_3_4_38__one-last-event/README.md) gives a reason for arrows, where news arrives whole: every path has one last event. A clock's time doesn't count so. Such a clock can keep steady time: if only the first row of events has an action, one each, it reads 1, 2, 3, 4, one more each row (check C8). How that fits a clock's own time along its path isn't settled.
- **An uneven log bends the tick, by an amount that can be counted.** That is the *extra* of step 2. Whether it has to do with gravity isn't shown. It would take a log with a clump in it, and a comparison with how clocks near a mass run.
- **The same little square for arrows.** On [4.1.7.4](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md) the arrows of zigzags keep next + before = left + right as well, up to a weight times the arrow at the near corner, and that weight goes with the mass. *Since then* [3.3.3.4.38](../3_3_3_4_38__one-last-event/README.md) finds that this is the *own* part here: both are what one event sends on.

## Assumptions

- A finite log of events, each with an action: a whole number for clocks, and in steps 1 to 3 a value in any commutative ring. What stands behind a reading is a yes or no for each event.
- *Step 2:* the new event has two parents, isn't behind either of them, and what is behind the reading before is behind both.
- *Steps 3 and 4:* the events lie on a line, read by two light directions. In step 4 the far reading doesn't have the new event behind it. The actions behind a far reading may be any at all.
- *Step 5:* arrows are values in any commutative ring. Each way to the next place comes through one of the places before, and arrows of different ways add.
- *For the reading as physics:* a clock's reading is the total of the actions behind it, each event once. **Assumed, not derived.**
- Not used: a pull, a hidden order, core result 2.11, ensemble additivity. No axiom is added or changed.

By numbers only: checks C3 to C5, C7, C8 and B1.

## Known vs new

| Piece | Status |
|---|---|
| On a line, a reading is a running total in two directions, and its step is the four-corner rule of such a table | known: in computing, a summed-area table |
| Either or both, counted once | known: inclusion and exclusion; in the repo as `jointAction_equal_own_add_own_minus_action_behind_both` |
| A mix that holds in each row holds for the column sums | known: linear algebra |
| In one direction of space, a wave with a source is the total of the source over the triangle behind each point | known: textbook, from general knowledge |
| Sums over ways between the events of a log | known: [Johnston 2008](https://arxiv.org/abs/0806.3083), read in extracts |
| That counting once gives a tick on every page of what two clocks share, with the leftover for any log, and that arrows follow from the same piece | ours as statements and Lean proofs, short. Not found in three searches. Not new physics |

## Set down before the proof

**Yes:** a reason that speaks of the log, of events or of arrows, and not of the pull, of averages over runs or of changes that add up; the tick then holds on every page, and the clocks still share a step. **No:** a log in which a clock ticks on its own page and not on the others, with nothing in the model against it. **Miss:** the adding was put in under another name, or it works for one side only, or only where nothing is shared.

*How it came out:* a yes for a line, with a condition named, and a miss for clocks in more directions. The adding is in the word *total*, as said above.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_37__CountedOnce.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_37__CountedOnce.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_37__CountedOnce.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), about a second. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) co1.
