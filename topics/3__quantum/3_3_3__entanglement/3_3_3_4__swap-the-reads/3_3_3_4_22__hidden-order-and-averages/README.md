**Tree [3.3.3.4.22-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order, and averages over many runs

**What this is.** Until Dec 29, 2026, core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) got its straight pull from *ensemble additivity*, a statement about averages over many runs. It rests on a hidden order now, and where this page says "2.11" it means the older statement. [3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md) gets the same pull from something else: nobody can tell which of two far-apart clocks ticked first. That is a statement about single tables. This page asks whether the second carries over to averages. Parent: [3.3.3.4](../README.md).

**Dec 25, 2026. There is a bridge, and it has one condition.** The order has to be hidden on *the numbers that the pull acts on*. In 2.11 the pull acts on an average in each run, and there the hidden order and ensemble additivity are the same statement, on every dial. If the order is hidden on single readings only, the averages are left free, and an example shows it. **Averages here are of the *counts of steps*,** since each value is kept with its count; at dial zero these are the values' own averages, and on other dials they are not.

![Two panels. On a straight pull, the pull of the average of two gaps lies on the line between the two pulls. On a bent pull it falls below that line, and the difference is marked](figures/ha1_average_first_or_pull_first.png)

*The picture:* a run may still have two gaps open. It can average them and then pull (filled), or pull on each and average the pulls (open). On a straight pull that is the same point. On a bent one it isn't, and the marked piece between them is what a far reading could show.

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_22__HiddenOrderAndAverages.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_22__HiddenOrderAndAverages.lean), with worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_22__HiddenOrderAndAverages.lean). Checked besides by a script ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds).

## Which averages 2.11 speaks of

![Two panels in the plane of left gap and right gap. On the left, four runs sit on the four corners. On the right, two runs sit on two corners, and two runs hold the other two corners at once, with their averages in the middle](figures/ha2_what_a_far_reading_leaves.png)

There are two kinds of average in it.

- **Inside a run.** Reading the far cell leaves this side in some state. Read one way, every run has definite neighbours. Read the other way, two of the four runs still hold two possibilities. 2.11 takes the *average gap* in each run, counted in steps and weighted by squares (`OwnZeroTick.pairReading`), and lets the pull act on that one number: **the pull of the average**.
- **Over the runs.** This one is only a sum. The pulls of all four runs are added, and the total must not tell which way the far cell was read. That is ensemble additivity (`OwnZeroTick.LocalPairTick`).

## The statement in full

**Given** any pull P(x, l, r) that keeps its own zero, on any values counted in steps, each kept with its count of steps, so on every dial, and its tick now ∘ (now ∘ ⊖before) ∘ P(now, left, right). **Then these are the same:**

1. **the order is hidden**: on every table, the tick used here and then there writes the same value as there and then here (`HidesItsOrder`);
2. **ensemble additivity**, word for word as 2.11 has it (`tick_hides_order_if_and_only_if_pair_tick_local`);
3. **averaging trades places with the tick**: average the runs by their counts of steps. For every finite list of runs whose average counts are whole, the tick of the average is the average of the ticks (`tick_hides_order_if_and_only_if_tick_keeps_average`).

**The bound: counts, not values.** At dial zero, a count is the value itself, up to the size of a step. On dial 1 with step 1 the values are 0, 1, 3, 7. Two runs at the counts 0 and 2 hold the values 0 and 3; their average here is the count 1, the value 1. The plain average of 0 and 3 is one and a half, which is no value at all. With values averaged instead of counts, part 3 fails there even for a coasting clock: three clocks at rest at 0 that go to 0, 0 and 3 average to 1, which coasts on to 3, while they go on to 0, 0 and 15, which average to 5.

So a clock whose entries are averages over many runs, by counts, keeps time by the same rule as the clock in each run, exactly when nobody can tell which far-apart end ticked first, on every table, averages among its entries.

## What blocks it, and where

| What is changed | What happens | Lean |
|---|---|---|
| **The order is hidden on single readings only,** and an average may fall between two steps | the averages are free. "One step too many on odd gaps", counted in half steps, hides its order on every table of single readings, and the pull of an average isn't the average of the pulls | `hidesItsOrderOn_even_tick_pullBetweenSteps`, `not_hidesItsOrder_tick_pullBetweenSteps` |
| **The rule looks at more than the average,** at the spread | on definite runs the spread is nothing, so no single reading shows it. Over the runs of the picture above it totals nothing for one far reading and twice the square of the step for the other | `variance_of_left_gap_in_flat_and_joined_frame` (the values of the spread; no rule that reads it is built) |
| **A run averages the pulls** instead of pulling on the average | ensemble additivity then holds for *every* pull, bent ones too, so it says nothing about the pull. The squared gap adds up, and its tick still shows the order | `average_of_pulls_never_shows_far_frame` (for these two far readings; the script tries eight more), `not_hidesItsOrder_tick_squaredGap` |
| **No clock coasts** | averages ask for more than a hidden order. "Take the larger clock" and "odd or even" hide their order and don't trade places with averaging | `not_keepsAverage_larger_clock`, `not_keepsAverage_oddOrEven` |

2.11 is not caught by the first two. Its pull is one rule for all the numbers it acts on, averages included, and it reads nothing but the two averages.

**The third line matters most.** Ordinary quantum theory averages the pulls when a force depends on place (Ehrenfest's theorem). On that reading, no signal from far away puts no limit on the shape of a pull, and 2.11 could not be drawn from ensemble additivity. So 2.11 leans on a choice that its statement makes only inside a definition: that a run's pull acts on the average. The hidden order gives the straight pull on either reading, if it is asked of the numbers the pull acts on: the averages in the one, the single readings in the other.

That also shows that a hidden order between *clock readings* asks for more than ordinary quantum theory does. There, a bent force sends no signal, and this page's table test, with readings in the table, still turns it down. With arrows in the table instead, ordinary quantum theory passes, bent forces included, since every step on arrows adds ([3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md)).

**What this does to the repo's own pulls.** Changing the reason under 2.11 turns down no pull that 2.11 doesn't turn down already. Bent pieces found so far (this is not a survey of every page):

- *The sine sync of the clock net* (link cost 1 − cos), on the pages about its critical point, travelling waves, rings and knots. It is close to straight for small gaps and bends for large ones. [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md) finds that the pull itself is straight on arrows, and that the bend sits in holding each arrow's length. Its clocks also wrap round, which values counted in steps do not, and [AXIOMS](../../../../../docs/AXIOMS.md) already says that it isn't a meeting.
- *The width cost* (w² − 1)², a forced fit on [4.4.29.33.1](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_1__free-sizes/README.md) and on AXIOMS' list of unproven pieces.

The size tick with content ([4.4.36](../../../../4__gravity/4_4__time-study/4_4_36__content-in-the-tick/README.md)) is straight, with content as its rest. It passes because that page takes 2.11's form as its reading, so this is no separate test.

## How it was done

**1. Look up what the condition says.** 2.11's Lean condition compares two ways to read one far cell, over whole-number averages, for one pull. With 3.3.3.4.21 already proved for every pull with its own zero, part 2 of the statement is a chain of three known equivalences.

**2. Make sure that this isn't a play on words.** It says that single readings and averages obey one rule *because the pull is one function*. So the next step was to look for a rule that treats them differently. One came up, a rule that acts between the steps. So did a second thing that a rule could read, the spread.

**3. State the bridge without the far cell.** Averages over runs need no far reading at all. The tick of a straight pull is a straight line in everything it reads, so it can be summed run by run. Back again: two runs, a step up and a step down from the same middle, give the midpoint rule, and midpoints make a straight line (`OwnZeroTick.midpoint_affine`).

*Shape:* the middle of the chord lies on the curve, for every chord. That is the picture at the top, and it is also the ruler of 3.3.3.4.21.

**4. Turn the average round.** Averaging the pulls gave the surprise. The total over the runs is then the plain sum over the four possibilities, whichever way the far cell is read, so any pull passes.

## What came of it

**A lead worth following? Yes.** It says what 2.11 has to spell out. The straight pull comes from ensemble additivity only together with "each run's pull acts on its average". From the hidden order it comes without choosing between the two averages, if the order is hidden on the numbers that the pull acts on.

**No circle.** Nothing here assumes no signalling, ensemble additivity or 2.11's conclusion. The proof uses 3.3.3.4.21, midpoints, and the lemmas on straight lines.

**What it could become**
- *2.11 resting on the hidden order, for averages too.* The words it would take: a clock's tick, used at two far-apart ends, hides which end went first, on whatever numbers the pull acts on. Nothing in the mathematics stands in the way. It changes what a core result rests on, so it is the maintainer's decision, and no axiom page changes with this page. *Adopted Dec 29, 2026* for single numbers ([3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md)). This page's condition is what it needs for averages.
- *Which numbers a pull acts on.* If the record holds one definite value in each run, the pull acts on single readings, and an average is only bookkeeping. If a run's entry is itself an average, the order has to be hidden there. What it would take: deriving which of the two it is from what the record keeps (core result 2.13). 2.11's own file already has a rule that bears on it: a reading of a single state whose total never signals is an average of a fixed quantity, and only that (`OwnZeroTick.expectedValue_noSignal`, `readingNoSignal_iff_expectedValue`). So if a run's *pull* were itself asked to be such a reading, it would be the average of the pulls, where ensemble additivity limits nothing. And that totals add member by member is proved (`sidePicks_member_by_member`), but not that a member's share is the pull of its average, which is the choice this page names.
- *Averages that fall between two steps.* Count in finer steps and ask for the hidden order there; the theorem then holds as it stands, for a rule that stays on those steps.

## Set down before the proof

Core result 2.11 rested on *ensemble additivity* when this was written, which speaks of averages over many runs. [3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md) gets 2.11's straight pull from a hidden order on single tables. Does the hidden order also give the statement about averages?

**What 2.11 reads.** Its condition is `LocalPairTick Q`. In each run the far reading leaves this side in some state. The two neighbours' gaps in that state are read as *averages over what the state still allows*, weighted by squares (`pairReading`). The pull acts on those two averages, one number each, and the results are summed over the runs. So there are two averages in it: one inside a run, which the pull acts on, and one over the runs, which is only a sum. Call this **the pull of the average**. The other thing a run could do is pull on each possibility and average the results: **the average of the pulls**.

**Part G, 2.11 as it is written.** *Given* any pull with its own zero, on any values counted in steps. *Then* its tick hides its order on every table exactly when 2.11's second condition, `LocalPairTick`, holds.

**Part H, averaging and ticking trade places.** *Given* the same. *Then* its tick hides its order on every table exactly when, for every finite list of runs whose averages land on a step, the tick of the average is the average of the ticks.

**Part I, what would block it.** Look for each of these, and keep what is found:
1. a rule on averages that hides its order on every table of single readings and whose averages don't add;
2. the reverse: a pull whose totals over the runs never show the far frame, and whose tick shows its order on a table of single readings;
3. a rule with no coasting clock that hides its order and doesn't trade places with averaging.

*Pass:* G and H in Lean, in one argument for every dial, without 2.11's conclusion or ensemble additivity as a given; and for I a plain answer with an example, or a proof that there is none.
*Miss:* a pull with its own zero whose tick hides its order on every table while 2.11's condition fails, or the other way round. A bridge that holds only because the averages were left out of the statement counts as a miss too, so the page has to say which number the pull acts on.

**Said beforehand.** On paper G is a short step from 3.3.3.4.21, since 2.11's condition only asks about whole-number averages of one and the same pull. The weight is in I. Expected there: if the hidden order is asked of single readings only, a rule on averages is free to do something else on a value no single reading has, or to look at the spread; and the average of the pulls adds up for *every* pull, bent ones too. No axiom page changes with this page.

## How the bars came out

- **Part G: a pass,** as set down.
- **Part H: a pass,** as set down.
- **Part I: all three were found.** The first came out once, between the steps. It isn't one of 2.11's pulls acting on the numbers 2.11 gives it, so it is no miss for G. The spread is a second way in which a rule on averages can differ, shown only as far as its values: a rule that reads it looks at a run's state and not at an entry of a table, so the bar can't be asked of it as the tables stand.
- The page says which number the pull acts on, as the bars asked. The answer changes what ensemble additivity is worth: on the other reading it is empty.

## Assumptions

- As on 3.3.3.4.21: values counted in steps from one step that can be undone, two neighbours, one table with a value for each thing read here and there, the same rule at both ends.
- The runs are finite lists, all counted alike; a weight in whole numbers is a run that is listed more than once. Averages are of the counts of steps, and land on a step. Off dial zero that is not the average of the values.
- The states of a run, and the average weighted by squares, are 2.11's own (`PairRecord`, `pairReading`), at dial zero and in whole numbers. The hidden order's side holds on every dial.
- That far-apart steps never show their order is a given here, as on 3.3.3.4.21.
- The script's random frames, tables and lists are trials and not proofs. The Lean theorems don't rest on them.

## Known vs new

| Piece | Status |
|---|---|
| A rule trades places with every average exactly when it is a straight line | known: Jensen's equation |
| Pulls that act on a run's average and aren't straight can signal | known: Gisin 1990; Polchinski 1991 on the price of keeping the signals out |
| The average of a fixed quantity, summed over the runs, doesn't depend on how a far partner was read | known: textbook quantum theory, no signalling |
| In quantum theory a force that depends on place enters as the average of the force | known: Ehrenfest 1927 |
| For a clock's tick, a hidden order, ensemble additivity as 2.11 has it, and trading places with averaging are one condition, on every dial; and what each reading of the average leaves open | ours as a statement and a Lean proof, put together from the known pieces above. Not searched for in print beyond 3.3.3.4.21's searches. Not new physics |

## Sources

- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein–Podolsky–Rosen paradox", Phys. Rev. Lett. 66 (1991) 397–400.
- P. Ehrenfest, "Bemerkung über die angenäherte Gültigkeit der klassischen Mechanik innerhalb der Quantenmechanik", Z. Phys. 45 (1927) 455–457.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ha1, ha2.
