**Tree [3.3.3.4.34-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Does the growing log hide the order of two clocks' ticks?

**What this is.** Core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) says how neighbouring clocks pull on each other: by a straight line in the gaps. A [proposal under review](../3_3_3_4_24__far-step-and-rest/README.md) would have it rest on a *hidden order*: the same step at two far ends of one shared table never shows which went first. This page asks whether the growing log gives that, so that nobody has to assume it. Parent: [3.3.3.4](../README.md).

**The answer: the log hides the order, but not enough of it to make the pull straight.** What is missing can be named: one step that two far-apart clocks share. **To assume it is worth exactly as much as ensemble additivity,** which core result 2.11 rested on when this was written, so by itself it is no gain. What is gained is that the missing thing is now something in the world to look for, a tie between two clocks. *Since Dec 29, 2026* 2.11 rests on the named reading *a hidden order*, and the shared step is its part (a).

## The picture

![Two tables of numbers, a row for each reading of the clock here and a column for each reading of the clock far away. On the left each number is its row plus its column, and a straight and a bent pull both write the same whichever clock ticked first. On the right one number is a step larger. The straight pull still writes the same, and the bent pull writes 1 one way and 3 the other](figures/ot1_one_tied_step.png)

Two clocks stand far apart. Each has four readings: itself before and now, and its two neighbours. Put every reading here together with every reading there, and you have the table.

*Left: each clock keeps its own readings.* Then the table is two staircases laid across each other. Climbing one never changes the steps of the other. So nobody can tell which clock ticked first, **and that is so for any pull that keeps each clock's own zero**, straight or bent. (The bent one here is the square of the left gap.)

*Right: one entry is a step more.* That step belongs to the reading here and the reading there together, and to neither alone. Call it a **tied step**. Now every bent pull gives the order away on some table like this, and only a straight one hides it on all of them.

So the hidden order comes free of charge where it asks nothing, and it asks something only where two places share a reading.

## The steps

**1. Get the table from the log, and nothing else.** Two clocks write to one log. By axiom 3a each tick reads its own four readings. That is a log whose births read their parents only (`writeOwn_reads_parents_only`), either clock can tick first (`log_grows_with_either_clock_first`), and [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md) says that it is the same in every order. Read the table off the finished log: put a reading here together with a reading there.

**2. The order is hidden, as hoped.** On that table the step here and the step there trade places, and what they write is just the log's two ticks put together (`log_of_own_readings_hides_order`). What went in: 3a and the log, which make each tick one event whichever comes first, and each clock's own zero (2b), which lets a reading from there pass through the tick here untouched. Not 2.11, not ensemble additivity, not no signalling. Taken alone, this was the piece that [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md) asked for.

**3. Then the miss.** The proof never asked what the pull looks like. So a bent pull passes as well (`bent_pull_hides_order_on_own_readings`), and 2.11 can't come out of it. 3.3.3.4.24 had said that a table from the log would leave the readings half resting on axioms alone. That was too hopeful, and its page now says so.

**4. Look at which tables were missing.** The log's tables are exactly those on which *a gap here is the same on every far page* (`same_gaps_on_every_page_if_and_only_if_own_readings`). That is axiom 3a once more: nothing read there changes what is read here. So locality does two things at once. It hides the order, and it rules out the very tables on which a hidden order would ask something of the pull.

**5. Try to write the other tables into the log.** Two ways, and neither helps.
- *Let the table's last entry, after both ticks, be one event of its own.* It can be written along the rows or along the columns. To call the two results one number is the hidden order itself, word for word. That is the circle, and it was on the list below.
- *Count over many runs,* with the two clocks matched as you like, as [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) counts its pairs. In each run the readings are each clock's own, so step 2 holds run by run, for bent pulls too (check O6). To say that the pull acts on the *average* reading instead is ensemble additivity again ([3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md)).

**6. Ask for as little as possible.** Take own readings everywhere and add a single step in a single entry. That is already enough: a clock's tick hides its order on **every** shared table exactly when it does with **one tied step** (`tick_hides_order_if_and_only_if_hidden_with_one_tied_step`, for any pull with its own zero, on every dial). The far clock may even pull by another rule than the one here (`pull_has_no_signal_when_order_hidden_with_one_tied_step`). The order has to stay hidden with the step at each of three places in turn: left, right and now here, each against *before* there. With only two of the three, bent pulls pass (check O8).

*Why, in one line.* Tie the far clock's reading *before* to one reading here. A clock that goes on as it went counts "before" backwards, so a step up there comes back as a step down here. The order stays hidden only if the pull changes by equal amounts up and down:

P(gap + 1) − P(gap) = P(gap) − P(gap − 1).

*Shape:* the sheet is ruled both ways. Tying the reading *now* does the same along the diagonal, which rules out a twist. So it is flat.

## What exactly is being assumed

**In one sentence:** two clocks far apart share one step that can't be split into a part for each, and nobody can tell from what they write which of them ticked first.

*Picture:* a joint account. You can say what each of two people put in, until there is one coin that belongs to both and to neither alone.

**Formally.** A table T(i, j) = xᵢ ∘ yⱼ for each clock's four readings, with one step more in one entry (`oneTiedStep`). Both ticks act on that table, along its rows and along its columns, and the last entry is the same by either route. Call the assumption *a tied step is written once*.

| Question | Answer |
|---|---|
| **Who takes part?** | One reading of the clock here (its left neighbour, its right one, or itself now) and one of the clock far away (itself before). Those are the ties the proof uses. |
| **For every pair of clocks, or once?** | One pair is enough, if all clocks pull by the same rule; the clock it is tied to may pull by any rule. But it has to hold for that pair whatever their gaps are, so it is not a single event. |
| **What does the step have to do?** | Nothing. It isn't a rule and it doesn't add, mix or copy. It stands in the table. The ticks do the work: both have to act on the shared table. |

**What is no longer assumed.** That the order is hidden where each clock keeps its own readings. That much is derived, from axioms 3a and 2b and the log.

**Is it weaker than ensemble additivity? No. On a pull they are one demand.** For any pull with its own zero, each gives the other (`hidden_with_one_tied_step_if_and_only_if_pair_tick_local`):
- *from the straight pull to the tied step:* a straight pull hides its order on every table, so on these too;
- *from the tied step to the straight pull:* step 6;
- *and a straight pull is what ensemble additivity comes to* ([3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md)).

**So as a cheaper assumption this is a miss.** It could hardly be otherwise: whatever holds for the straight pulls and for no others says the same thing about a pull. Changing the words can't make it weaker. Only something that isn't about the pull can, and there the two differ. Ensemble additivity speaks of averages over many runs. A tied step speaks of two clocks, once: *is there a step that belongs to both?* That can be looked for.

**It is new beside axiom 3a.** The clock here then has gaps that differ from one far page to the next. The log's own tables never have that (step 4).

## Is it a tie we already have?

The pages before have two readings that make ties between paths: *a meeting that two paths share* ([3.3.3.4.10](../3_3_3_4_10__shared-path/README.md) to [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md)) and *a shared birth is one tick* ([3.3.3.4.18](../3_3_3_4_18__one-tick-for-two/README.md)).

- **For arrows, yes.** A table of arrows with one tied step, two parts here and two pages there, is a two-by-two table of whole numbers. One shared meeting makes every such table that isn't all nought (`SharedTimePath.every_tie_from_one_meeting`). So on that side the tied step is no loose end of its own: a shared meeting supplies it.
- **For clocks, no.** Take the very tick of 3.3.3.4.18, one tick of a record with four cells, and read the cells as clock readings, a part for each clock added together. It leaves them so (`shared_tick_leaves_no_tied_step_on_own_readings`). The same tick ties arrows and doesn't tie readings.

*Why the difference:* arrows of two paths multiply, readings of two clocks are put together step by step. The tick adds, so it keeps sums as sums, and it doesn't keep products as products. *Shape:* the amount by which a little square of readings fails to close swings on its own. If it is nought, it stays nought.

So the two loose ends don't become one yet. They do on the quantum side.

## Both sides

The first result needs nothing of a value but that two of them can be put together in either order (`order_never_shows_on_own_readings`). With the clocks' own composition it is about clocks. With multiplying it is about arrows.

| | Clocks (relativity) | Arrows (quantum) |
|---|---|---|
| **Untied** | far-apart ticks have no order that shows, whatever pull with its own zero the clocks have (`every_pull_hides_order_on_own_readings`) | a step that doesn't care how long the arrow is hides its order from a far step that adds two pages, bent or not (`bent_step_hides_order_on_own_arrows`) |
| **One tied step** | the pull has to be straight | the step has to add (`adds_if_and_only_if_trades_with_one_tied_step`) |

*For quantum theory* this is a fact with a history. Weinberg looked for bent versions of quantum theory in 1989, and kept just this freedom from length. Gisin then showed that such steps can send signals once two things are tied. Polchinski showed that the signals can be kept out, by treating separated things in another way, but that the branches of the wave function can then talk to each other. Here each page of the table is stepped by itself, as in Gisin's case, and the size of the tie comes out: one step is enough.

*Where the sides differ.* Arrows get their ties from shared meetings. Clocks that each keep their own readings have none. **That is the gap, seen from both sides at once.**

**Does it change what the arrows half needs?** Not its main need: that a far path's whole tick is a step that adds up pages is still open. It does shrink the rest. Against a far step that adds two pages, one tied entry is all the shared table has to have.

## What came of it

**A lead worth following? Yes, and a more definite one than before.** The question was "why is the order hidden?". It has become "**where would two clocks get a shared step?**" That is a question with places to look.

**What it could become**
- *The tie from meeting.* [3.3.3.4.35](../3_3_3_4_35__log-of-events/README.md) finds a tied step between two clocks that met and disagreed, and what is then still missing.
- *The tie from one shared action.* [3.3.3.4.36](../3_3_3_4_36__one-shared-action/README.md) gets the step from how a push between the two changes with their places, with nothing placed by hand, and says which steps are enough.
- *The tie from the paths.* If a clock is made of paths ([3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md)), two clocks could inherit a tied step from paths that have met. It would take a proof that a tie between arrows shows in the clocks' readings as a step in one entry. Then the straight pull would come from the quantum side. Not every road is open: a shared tick of the readings themselves doesn't do it, as said above.
- *Open question: is the shared step the entanglement itself, and does it belong to the place where the two met?* On the quantum side a tie needs a shared meeting in both pasts (3.3.3.4.10). Nothing here shows that for clocks. [3.3.3.4.35](../3_3_3_4_35__log-of-events/README.md) takes it up.
- *The wording.* To name a tied step in place of every table says more plainly what is assumed, and assumes no less of the pull. *Taken up Dec 29, 2026:* the named reading *a hidden order* says it so.
- *Other ties.* Whether a tie of another shape is enough, say two entries at once, isn't looked at here.

## Set down before the proof

**What there is.** [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md): a log whose births read their parents only is the same in every order. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md): a log of pairs whose table never shows its order. [3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md): a clock's tick that hides its order, on **every** table T(near, far) of values, has a straight pull.

**The question.** A table of values has a number for each reading here with each reading there. Where does a log get such a table, and is the order hidden on it because of the log?

**Yes:** a table built from the log's records, by a rule that doesn't mention two orders agreeing; on it, axiom 3a and the log's one history give the hidden order; and it holds enough tables that the pull has to be straight. In Lean, for every step on the dial.

**Yes, with one thing assumed:** the same, with one plainly named assumption, and a proof of how it compares with the hidden order it replaces.

**No:** a step with its own zero and motion and a bent pull, whose order never shows on any table that the log's records give. Then the log doesn't give the straight pull, and the page says what is missing.

**Ways to go in a circle.** Any of these makes a yes worth nothing:
1. using 2.11, ensemble additivity or no signalling anywhere in the proof;
2. a table whose last entry, after both ticks, is *said* to be one number whichever way it is reached. That is the hidden order under another name;
3. a log in which one of the two orders isn't allowed, so there is nothing to hide;
4. averages over runs on which the pull is said to act directly. That is ensemble additivity again ([3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md)).

**Both sides.** One proved result about clocks and one about arrows that rest on what is found, or the page says which is missing.

**Said beforehand.** The log's one history holds for any step, bent ones too. So the worry is that the log hides the order for free, on tables so plain that they ask nothing of the pull.

## How the bars came out

- **Yes:** no. The table comes from the log and its order is hidden there, in Lean, but it doesn't hold enough tables to make the pull straight.
- **Yes, with one thing assumed:** reached in words only. *A tied step is written once* does the job, and on a pull it is the same demand as the hidden order and as ensemble additivity. So nothing is had for free.
- **No:** also reached, for the log alone: the pull by the square of a gap.
- **Circles:** 1 and 3 are avoided (`log_grows_with_either_clock_first` shows that both orders are allowed); 2 and 4 are where step 5's two tries ended, so they weren't used.
- **Both sides:** filled, as in the table above.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_34__OneTiedStep.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_34__OneTiedStep.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_34__OneTiedStep.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a second or two. O4 and O5 go through every pull on two gaps and every step on two-part arrows, counting by threes: 19683 each, with 27 and 9 left. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) ot1.

| Theorem | What it says |
|---|---|
| `order_never_shows_on_own_readings` | on x ∘ y, any two steps that move with what they read trade places |
| `log_of_own_readings_hides_order` | the same, read off any finished log of two clocks |
| `bent_pull_hides_order_on_own_readings` | the miss: a bent pull passes there and fails elsewhere |
| `same_gaps_on_every_page_if_and_only_if_own_readings` | which tables a log of own readings gives |
| `pull_has_no_signal_when_order_hidden_with_one_tied_step` | tied to any far clock by one step, the pull here is straight |
| `tick_hides_order_if_and_only_if_hidden_with_one_tied_step` | one tied step is enough, for clocks |
| `hidden_with_one_tied_step_if_and_only_if_pair_tick_local` | on a pull with its own zero that is ensemble additivity |
| `shared_tick_leaves_no_tied_step_on_own_readings` | the shared tick of 3.3.3.4.18 makes no such step out of clock readings |
| `adds_if_and_only_if_trades_with_one_tied_step` | one tied step is enough, for arrows against a far sum of two pages |

## Assumptions

- Values counted in whole steps, two neighbours for each clock, the same tick at both ends in the results about one tied step. The pull has its own zero (2b); that the step is a tick is own zero and own motion (2c, 3.3.3.4.21).
- The table puts two readings together with the values' own composition, as a meeting does. With gaps between the clocks in place of that, the far clock is read backwards; the first result covers it, since its two steps needn't be the same.
- *One tied step* means: own readings here and there, any you like, and one more step in any one entry. The proof uses ties to the far reading *before* only.
- Arrows are lists of whole numbers with at least one part; the far step adds two pages.
- That nature's far-apart clocks share a step is not shown here. Nor is that a tick would act on such a table.
- The script's trials pick orders at random with fixed starts, and count by threes where they go through every case. The Lean doesn't rest on them.

## Known vs new

| Piece | Status |
|---|---|
| A log whose events read only their parents is the same in every order | known: confluence; 4.4.38 |
| Bent steps that don't care for the arrow's length are harmless on untied systems and can signal through tied ones | known: Weinberg 1989; Gisin 1990 |
| Bent steps can be kept from signalling, at the price of branches that talk to each other | known: Polchinski 1991. The steps on this page aren't treated that way |
| A table is a sum of a row part and a column part exactly when its little squares close | known: elementary, the "no interaction" case in statistics |
| Equal changes up and down make a whole-number function a straight line | known: Jensen's equation, in whole steps |
| The hidden order of two clocks drawn from a growing log, that it leaves the pull free, and that one tied step in one entry settles it | ours as statements and Lean proofs, put together from the known pieces above. Not searched for in print. Not new physics |

## Sources

- S. Weinberg, "Testing quantum mechanics", Ann. Phys. 194 (1989) 336–386.
- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein–Podolsky–Rosen paradox", Phys. Rev. Lett. 66 (1991) 397–400. [Abstract](https://ntrs.nasa.gov/citations/19910038898) read for this page.

The first two are cited from general knowledge, not reread.
