**Tree [3.3.3.4.27-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# What holds an arrow's length?

**What this is.** A clock can be drawn as an arrow whose length never changes: a hand on a face. This page asks what could hold that length, when the clock feels its neighbours and nobody can tell which of two far-apart clocks ticked first. **Not the arrow's own step.** Proved in Lean, for any number of hands: a step that hides its order and holds an arrow's length reads one hand at most. The length is held in one of two other places, by the whole record or by counting in whole marks. Parent: [3.3.3.4](../README.md).

![Twelve black hands of one length. Read one hand and turn it, and twelve blue answers still have one length. Read two hands and add them, and orange answers fill the disc from nought to ten](figures/hl1_one_hand_or_two.png)

*Picture:* a turned hand is still a hand. Two hands added can cancel, or stretch to twice the length.

## 1. One arrow reads one hand

A step writes one new arrow from any finite number of hands. A *hand* is a whole-number arrow of length five, and there are twelve of them, a face with twelve marks.

> **If nobody can tell whether the step or a step far away came first, and the new arrow has the same length whatever the hands show, then for each hand the step either doesn't read it, or reads nothing else.**
> (`one_hand_at_most_is_read_when_order_hidden_and_length_held`)

*Why.* A hidden order leaves a rest plus fixed shares ([3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md)). Turn one hand right round. If the length stays, what that hand adds must stand at right angles to all the rest that is written. But one hand, turned all the way round, already points everywhere in the plane. No direction is left for a second hand, or for a rest.

It is one argument, for any number of hands and any shares. The one hand that is read can be turned, mirrored or stretched.

**Four marks wouldn't have told.** With hands at the quarter turns only, some steps that read two hands slip through (check W3). Twelve marks are enough.

## 2. Taken together, there is room

![Five rows of eight blocks. The rows all end at the same black line, while the blocks inside them grow and shrink. One cell is orange](figures/hl2_the_total_is_held.png)

A step that writes many arrows has many directions to use. So ask only that the *total* of the squares is held.

> **The total is held exactly when all that is written stands at right angles:** the rest to every column of the table, every two columns to each other, and the two columns of one hand equally long.
> (`length_held_if_and_only_if_columns_at_right_angles`)

That is the shape a quantum tick already has. So the record can hold what no arrow in it can.

## 3. Does it serve both sides?

| Side | What the one result does there | |
|---|---|---|
| **Relativity** | Clocks that go on as they went and pull on each other can't be hands, for any pull with a zero of its own and a hidden order, with any number of neighbours. Going on already reads two arrows, now and before | `length_of_pulled_hand_not_held` |
| **Quantum theory** | A strand's tick ([3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md)) holds the total over all cells and the length in no cell, since each cell reads itself and the next | `tick_of_strand_holds_total_and_length_of_no_cell` |

Both proofs go through the result of section 1, so it is offered as a [shared piece](../../../../../docs/BOTH-SIDES.md). *How much it does there:* for clocks, it takes in every such pull at once. For the strand it does less. That a cell's length changes could also be seen from two pages worked out by hand; what the result adds is the reason, which is the same one as for clocks.

## 4. The other place: counting

![Two graphs of a pull against a gap on a dial of six marks. Two marks for each mark comes back to nought. Half a mark for each mark ends at three](figures/hl3_only_whole_slopes_close.png)

A hand can also be kept as a mark on a dial. Then its length can't change, and steps go round by composing turns, not by adding arrows. The result of section 1 doesn't reach that far. What pull is left?

> **A rest, and a whole number of marks for each mark of the gap.** Up to whole rounds of the dial, that is all a pull can be if it hides its order from a far clock that coasts.
> (`pull_on_dial_is_rest_and_whole_marks_for_each_mark`)

*Why:* the graph is a straight line on rolled-up paper, and only whole slopes close up. There is no sine in it.

**And whole strengths are few.** With three directions of space, clocks can't pull on each other in whole numbers at all, if their gaps are to stay bounded ([`three_dims_whole_no_pull`](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/README.md)). That theorem is for clocks that show whole numbers and not marks on a dial, where "bounded" says nothing. So this is a pointer and not a proof about dials.

## 5. What it means for the clock net

The clock net draws each clock as a hand and pulls by the sine of the gap ([3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md)). The sine is the sideways part of a straight pull on arrows, and that page asked what holds the arrows' length. Now the choice is plain:

- **The arrows are free,** and only a total is held. The pull is straight, the order is hidden, and this is how quantum ticks work.
- **The hands are marks on a dial.** Each holds its length, the order is hidden, and the pull goes in whole marks.
- **Hands that feel a sine** need a step that shows its order, or they are a summary of something finer.

**The last one is the lead.** An average is such a summary: many dials, each pulled in whole marks, can add up to an arrow that is shorter than any of them and turns smoothly. Whether a sine comes out that way is not worked out here. If it does, the clock net keeps its pull, and the hand becomes what a crowd shows, not what a cell does.

## How it was found

**The question came from a miss.** On 3.3.3.4.23 the sine turned out to be straight on arrows, and the clash moved into whatever keeps the arrows at length one. A no was expected before the proof: for arrows that can point at every angle, it is known that a fixed mix of two turning arrows can't keep one length.

What was open was whether whole numbers are enough to say it, and whether one argument covers clocks and strands together. A face needs enough marks: with four, steps that read two hands slip through (W3), and twelve is what whole numbers give at length five. Then the reason fits in a line: right angles, and a plane with room for only one pair.

Asking the same of many arrows at once gave section 2. What a single arrow has no room for, a longer list of arrows has.

## Set down before the proof

A clock can be drawn as an arrow whose length never changes: a hand on a face. [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md) found that a straight pull between arrows changes their lengths, for one kind of tick, and that putting the length back shows which of two far-apart clocks ticked first. So what holds the length?

**Given.** A step writes one arrow from any finite number of hands. Whole numbers only. A *hand* is an arrow of length five: twelve whole-number points lie at that distance from the middle, a face with twelve marks. The step hides its order from a far step of [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md), one that adds up weighted pages of a shared table with at least two weights that count. It is not assumed to treat a turned hand as a turn.

**Part A, one arrow.** *Then, if the new arrow has the same length whatever the hands show, the step reads one hand at most.* It can turn that hand, mirror it or stretch it, and nothing else.

**Part B, the whole record.** The same question for all the arrows that a step writes, taken together. When is the total of their squared lengths held? A condition that is needed and enough.

**Part C, both sides.**
- *Relativity:* clocks that go on as they went and pull on each other by any straight pull with a zero of its own. Can their hands be held?
- *Quantum theory:* the tick of a strand ([3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md)). Is a cell's length held, or only the total?

Both must rest on one result, each with a job of its own.

**Part D, the way round.** On [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md) one step escapes: turns that are composed, not added. A turn has length one for free. What strengths can such a pull have, if it hides its order from a far clock that coasts?

*A yes:* some step feels a neighbour, hides its order and holds each hand. Then the clock net has its footing.
*A no:* none does, by one argument, for any number of hands. Then what holds a length is not in the single arrow, and the page has to say where it is.
*A miss:* an argument that goes case by case over strengths or numbers of neighbours; a face with too few marks to tell; one side with no job.

**Said beforehand.** On paper A holds, so a no is expected. Known in mathematics: a sum of turning arrows with fixed weights keeps one length only if it has one term. The converse of part A's reading is not hoped for: that lengths change says nothing yet about what a clock is.

## How the bars came out

- **Part A: a no,** proved for any number of hands and any shares, by one argument. No step feels a neighbour, hides its order and holds each hand.
- **Part B: a condition that is needed and enough,** proved.
- **Part C: a job on each side,** proved. The quantum one is the lighter of the two, as section 3 says.
- **Part D: whole marks for each mark,** proved. What that leaves in three directions of space is not proved for a dial.
- Where the length is held instead: in the whole record, or by counting.

## Future work

- *The sine as a summary.* Take many dials with whole-mark pulls, or many histories, and work out how their average arrow moves. When does it feel a sine? It would take a reading of what is averaged; [3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md) has what a hidden order gives for averages.
- *A floor for dials.* Say what "stays bounded" should mean for a clock that goes round, and see whether three directions still leave no whole pull.
- *Which of the two places a world clock uses.* The clocks of core result 2.11 show whole numbers and not hands, so nothing here bears on them yet.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_27__HeldLength.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_27__HeldLength.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_27__HeldLength.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) hl1 to hl3.

## Assumptions

- Finitely many hands, whole numbers. Strengths that are fractions are taken in by growing everything by a common number.
- The order is hidden from a far step that adds weighted pages, at least two of the weights not nought. It is asked on all whole-number pages, not only on pages that hold hands. That is how 3.3.3.4.24 states it; asked on hands alone it would be a weaker demand, and that isn't looked at.
- "Held" means the same whatever the hands show, not a given number.
- For clocks: they go on as they went, the pull has a zero of its own, and it doesn't ask what the clock showed before.
- For the strand: the tick of 3.3.3.4.19 with both its numbers not nought, at a cell whose next cell is another one.
- For the dial: the pull hides its order from a far clock that coasts, up to whole rounds.
- The trials W2 to W4 cover small shares and a list of strengths; the theorems cover all of them.

## Known vs new

| Piece | Status |
|---|---|
| A sum of turning arrows with fixed weights keeps one length only if it has one term | known in mathematics, for arrows at every angle |
| A step keeps the total of squares exactly when its columns stand at right angles and are equally long | known linear algebra. Here only the two columns of one hand have to match, since only hands are fed in |
| A quantum step keeps the total and not each place's share | known |
| A pull on a dial that respects adding goes in whole steps | known: the maps of a cyclic group to itself |
| The one-hand result from a hidden order, with twelve whole-number marks, used for clocks and for a strand | ours as a statement; a short argument, and not expected to be deep |
| All of it in Lean, for any finite number of hands, in whole numbers and without choice | ours |

## Sources

No paper was followed. The first four rows of the table are standard textbook facts, cited from general knowledge.
