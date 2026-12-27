**Tree [3.3.3.4.29-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Can a clock keep its hand if it is given an across part?

**What this is.** The clock net pulls by the sine of the gap. A hand that goes on straight and is pulled like that can't keep its length, if its tick hides its order from a far step that adds weighted pages ([3.3.3.4.27](../3_3_3_4_27__held-length/README.md)). A path of quantum theory keeps what it loses in an across part. So this page gives each clock's hand an across part and ticks it as a path. **No, it doesn't keep its hand.** The sine is felt at every tick, over long runs and with any number of directions, though in the area a hand sweeps and not in the angle it turns. The total is held and doesn't fade. But no clock keeps its own length, and with no gap and no mass a hand stands still where a clock goes on turning. The reason is short: *a clock adds turns, a path adds arrows.* The sine and the standing still are proved in Lean, and so is the result behind the length. That it applies to this tick, because a cell reads the next one too, is one plain step by hand. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

![Three rows. A clock's hand goes on round the circle. An arrow that adds, from the same two hands, goes off along a straight line and gets longer. The hand of a thing with no mass that follows a path stands still](figures/ax1_who_goes_on_turning.png)

*Picture:* no neighbour pulls. The clock takes its last turn again. The adding arrow takes its last *step* again, and that is a straight line.

**The across part is put in, not derived.** Nothing in the clocks asks for it.

## 1. Turning and adding

*Could the sine explain why a clock turns?* It explains why a turn **changes**. It doesn't explain why there is one.

| With no gap | What happens at the next tick | Its rate |
|---|---|---|
| A clock, a mark on a dial | it goes on by its last turn, with its hand whole: that is what going on means for a mark | any rate, its own |
| The hand of a thing with no mass that follows a path, whatever stands across | it stands still, but for the growth common to all (`tick_of_cells_alike_stands_still`) | none |
| A path's hand with a mass, read as a turn inside the cell | it turns (X5) | one rate either way, the same for all |
| An arrow that goes on straight from its last two places | it runs off along a line, and never gets a quarter turn past where it is now (X4) | it slows down |

With no gap the sine is nought. So the sine can't be what keeps a clock going. In quantum theory that job belongs to the mass, and it gives every hand one and the same rate.

> **Arrows that add don't go on turning.** Take a step that reads a hand before and now, and its neighbours, and hides its order from a far step that adds weighted pages. It can't take a hand with no gap to its neighbours on at every steady rate, not even at these four: at rest, a quarter turn to either side, and a half turn.
> (`no_step_goes_on_turning_when_order_hidden_from_adding`)

*Why.* Start all four from one hand, pointing right. *At rest* and *half turn* added up say: twice right before, nothing now. The two *quarter turns* added up say the same. It is one page, so a step that adds has one answer. But the first two go on to point right, and the last two to point left.

**A bigger across part doesn't rescue it.** Give a cell any finite number of numbers to hold, and start it at many evenly spaced rates, more rates than numbers, all from one hand. Add all those starts up. The hands add up to one pulse, then nought for as many ticks as there are other rates, then a pulse again. An adding step without a rest writes a fixed mix of as many ticks back as the cell has numbers. By then all of those are nought, so the second pulse can't come. (By hand, with X6 as a check. It isn't in Lean. A rest counts as one more number.)

*So each rate costs an adding cell a number of its own. A clock has them all for one mark more.*

## 2. The length

![One hand's length swings between about 0.8 and 1.2 over 300 ticks, and the others swing too, a little less. The line for all twelve together is flat at 1](figures/ax2_the_total_is_held.png)

*All twelve together:* the root of the mean square.

Twelve hands in a ring, nothing across at first, 2000 ticks. Nothing fades, unlike the crowd of [3.3.3.4.28](../3_3_3_4_28__sine-from-whole-steps/README.md). The squares total the same at every tick, and each hand's length swings, the widest between about 0.76 and 1.2 and the quietest between about 0.8 and 1. Counting its across part in doesn't steady it (X1).

> **More parts make no more room.** Let every cell hold an arrow with any finite number of parts, two or more. Take a step that writes one cell's arrow and hides its order from a far step that adds weighted pages. If the new arrow has one length whatever the cells show, then for each cell the step either takes no notice of it, or takes notice of nothing else.
> (`one_cell_at_most_is_read_when_order_hidden_and_length_held`)

*Why.* What two parts add to the new arrow has to stand at right angles, and the parts of one cell add arrows of one length. So one cell's parts already fill every direction the new arrow has. The next cell brings as many parts again, and there is nowhere for the first of them to go. 3.3.3.4.27 has this for hands, with two parts. The step to any number is one fact about square tables: *columns at right angles and equally long make such rows too* (`columns_at_right_angles_make_rows_at_right_angles`).

## 3. The sine

![Orange dots, all on one straight rising line through the middle](figures/ax3_the_sine_is_felt.png)

> **The sine is felt, tick after tick.** Count a hand's turn by the area it sweeps from now to next. For a path's tick in any number of directions, that area is what it was a tick before, plus the strengths times how far each neighbour's hand stands to the side. (All of it is grown by the tick's common growth, which is one when the squares of the tick's weights add up to one.)
> (`turning_changes_by_sines_tick_after_tick`)

For hands of one length "how far to the side" is the sine of the gap. Since the lengths wander, the sine comes multiplied by both lengths.

**Area, not angle.** The clock net's own pull adds its strength times the bare sine to the *angle* its hand turns, and keeps the hand whole. Here the sine is in the *area*, which also grows when the hand gets longer. The two agree for hands of one length while the pull and the turn are small. Take a hand at rest, one neighbour a quarter turn ahead and a strength of one half. The area changes by one half, as it should, and the hand turns by 0.79 of a radian where the clock net's turns by 0.5 (X8).

This is [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md)'s account of a straight pull. New here is that a path's tick, across parts and all, keeps it at every tick.

## 4. Is it a quantum tick under another name?

Yes. That was set down as a way to miss, and it happened. The step here is a path's tick, done on both parts of a hand. Relativity gets no job of its own from it, so **no shared piece is offered**, and the page is listed as a [link](../../../../../docs/BOTH-SIDES.md).

What the clocks still do that a path doesn't:

- each goes on at a rate of its own, any rate;
- each keeps its hand whole.

Both come from one thing: a clock's turn is a number that adds up round a dial. What a path does and a clock doesn't: it keeps an exact total while its parts trade.

## 5. What this could become

**The lead: an amount in the cell that sets how fast its clock turns.** A turn that is the same for all cells is a mass, and it adds. A rate of its own for each clock would need a number in the cell to set it.

*What does the sine move?* In this tick it moves the swept area. What one hand gains, its neighbours lose, and the total is held (X9). It doesn't move the square of the hand, or all that stands in a cell: that changes even where no sine is felt. For a hand of length one and a small turn the swept area *is* the turn. So here the amount that the sine moves and the rate it would have to set are one thing, and to say that one sets the other says nothing yet.

*What it would take:* an amount that isn't the turn itself, that the sine moves between neighbours, and that sets the rate. A cell's own square is the natural thing to try, in a path, if one can be found, where the sine does move it. None is at hand: in this tick it doesn't (X9). A turn by such an amount doesn't add, so it gives up the order hidden from an *adding* far step, and it has to be asked which hidden order it keeps. The known neighbour is a pair of superconductors with a thin gap, where a count moves by the sine, and the voltage across, which goes with the difference in count, sets how fast the angle turns (Josephson 1962). This is a guess, and nothing here tests it. (Tried on [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md): what comes over needs a quarter turn, and the amount has to be a count written on the page.)

## How it was found

The lead from 3.3.3.4.28 looked good: the crowd had the sine and lost the length, and the path had a place to put it. The long run gave the first half of the good news at once. Nothing faded. Then the single lengths were plotted, and they swung.

The first idea was that two parts are too few, and that a hand with its across part, four numbers, might keep its length together. The argument of 3.3.3.4.27 seemed to stop at two parts. It doesn't: a cell with more parts brings more to place, and the count always comes out even.

The third question was asked last and turned out to be the one that matters. A path's hand, left alone, just stood there.

## Set down before the test

[3.3.3.4.28](../3_3_3_4_28__sine-from-whole-steps/README.md) mixes a clock's pulled and unpulled hands in shares. The mix has the sine in it and loses length. A path's tick makes the same mix and loses nothing, because it has an across part for the rest. So give each clock's hand an across part too, and let the clocks tick as a path does.

**The across part is put in, not derived.** Nothing in the clocks asks for it.

**Given.** Cells in a row, a ring or a grid. Each holds a hand and an across part. A tick is straight on arrows, hides its order from a far step that adds weighted pages ([3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md)), and reads each cell and its neighbours.

**What is asked, over many ticks and with more than one neighbour:**
1. *The length.* Does each clock keep the length of its hand, or of its hand and across part together?
2. *The sine.* Does each clock go on feeling the strength times the sine of each gap?
3. *Turning.* Does a clock with no gap to its neighbours go on turning at whatever rate it had?

**A yes:** all three, for any number of ticks and neighbours. Then the clock net has a tick that hides its order.
**A no:** one of them fails, by an argument and not only in a run. The page has to say which, and what is held in its place.
**Ways to miss:**
- *A quantum tick under another name.* If the step is just a path's tick on more parts, the clocks have become quantum and relativity has no job of its own here. Then the page has to say so, and say what clocks still do that a path doesn't.
- An across part shaped to make the sine fit.
- One tick or one neighbour only.

**Said beforehand.** The total of all squares will be held, since a path's tick holds it. By 3.3.3.4.27 it is doubtful that each clock's own length is, though that result is for arrows of two parts and says nothing yet about four. The third question looks like the hard one: arrows that add go on straight, and a clock goes on by turning.

## How the bars came out

- **No.** Of the three things asked, one holds, and that one for the area and not for the angle.
- *The length:* no, by an argument for any finite number of parts, in Lean but for the plain step that this tick reads the next cell. Held in its place: the total over all cells.
- *The sine:* yes, at every tick, for any number of directions, in the area a hand sweeps and so multiplied by the two hands' lengths. As the angle that the clock net turns, only for small pulls and turns.
- *Turning:* no, by an argument. A path's hand stands still, and remembering the hand before doesn't help.
- *The first way to miss happened:* it is a quantum tick under another name.
- What was said beforehand held on all three counts.

## Future work

- The lead in section 5.
- The argument for any finite number of numbers in a cell (section 1), in Lean. It needs the fact that a table of a given size settles its own next power.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_29__ClocksWithAnAcrossPart.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_29__ClocksWithAnAcrossPart.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_29__ClocksWithAnAcrossPart.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) ax1 to ax3.

## Assumptions

- The across part is put in by hand, and so is the tick: it is the two mirrors of [3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md), which add.
- For the length: arrows of whole numbers, all of one length, five, with any finite number of parts, two or more, the same number in every cell. The length that is asked about is of all the parts together. The hidden order is that of a far step that adds weighted pages, with at least two of its weights not nought.
- If only the hand's length is asked for, whatever stands across, then the across part can't be read at all, and it is 3.3.3.4.27 again. That is a remark by hand.
- For turning: the same hidden order. The step reads the hand before and now and any finite number of neighbours that show the same hand now. A clock's hand is drawn as an arrow, and its marks are whole-number arrows, so four rates are used.
- For the sine and for standing still: the numbers may be of any kind that adds and multiplies in any order. Every tick grows all parts by one number. The steps along the directions can be taken in any order, as on a grid; standing still doesn't need that.
- That a path's tick reads the next cell as well as its own, so that the length result applies to it, is plain from its form where its weights aren't nought. It is not a statement of its own in Lean.
- The thing that follows the path in these results has no mass. The one with a mass (X5) is a trial with all cells alike, where the mass is read as a turn inside the cell.
- In Lean the sine is a sideways part, and no angle is used.
- Checked and not proved: X1, X4, X5, X8, X9.

## Known vs new

| Piece | Status |
|---|---|
| A square table with columns at right angles and equally long has such rows | known, textbook |
| A straight tick keeps the swept area but for the sideways pulls | known: the balance of what a wave with two ticks back keeps, its value now against its value next, and not its square; area swept as in Kepler |
| The hand of a thing with no mass stands still where there are no gaps; a mass gives one rate | known: a wave's rest rate is its mass |
| An adding cell can go on at no more rates than it has numbers | known in substance: the order of a linear recurrence (by hand here, with X6; not in Lean) |
| No room for a second cell with any number of parts, from a hidden order and a held length, over whole-number arrows | ours as a statement; a short step from 3.3.3.4.27 |
| No adding step that hides its order goes on turning, from four rates | ours as a statement; a few lines, and not expected to be deep |
| "A clock adds turns, a path adds arrows" as what still sets the two apart here | ours as a reading |
| All the Lean, for finite numbers and without choice | ours |

## Sources

No paper was followed. B. D. Josephson 1962 is named for the known neighbour of the lead. The rest is textbook, cited from general knowledge.
