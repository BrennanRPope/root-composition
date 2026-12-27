**Tree [3.3.3.4.25-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Can clock readings still give the arrow after someone looks?

**What this is.** A path's arrow can be made from what neighbouring clocks show ([3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md), [3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md)). That holds until someone looks at the path. This page asks what a look does to that link, and what would carry it through. It takes up an open question of [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md): are a clock and an arrow one thing seen two ways? Nothing here is an axiom or a core result. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

**The answer: partly.** Not from a value for each clock. Yes, on a line, from how each clock *moves* and its *gap* to the next. But then a path's clocks are its own, and not the clocks of the world.

## 1. What breaks

![Two rings of clocks drawn as stairs. Before a look the steps go up and down and close. After a look a single step is left, and going round leads one floor up](figures/gc1_stairs_and_a_look.png)

*Picture:* a ring of clocks, each a little ahead of the one before it. The gaps are stairs. If every clock has one value, going once round brings you back to where you began: **the gaps total nought** (`gaps_of_one_table_total_zero`).

An arrow's part *across* is such a gap. A look keeps the part of the arrow where the thing that follows the path is found and wipes the rest, so one step is left. Stairs with a single step don't close. So **no values for the clocks give that arrow**, on a ring of any size (`look_leaves_arrow_of_no_table`).

*The smallest case, by hand.* Two clocks, strength one half. The thing stood at the first. After one tick its arrow is (along 1, across 1) there and (1, −1) at the second. The across parts total nought. Someone finds it at the first: (1, 1) and nothing. They total 1.

**What gives way** is this: *each clock has one value of its own, and a gap is only the difference of two values.*

### Could a cleverer recipe do it? No.

Take any recipe that makes arrows from the clocks' values now and before. It may read every clock in the world. If it adds, and keeps step with the tick, the arrows it makes all point, in total, along one line (`recipe_from_values_makes_proportional_totals`). A thing found here and the same thing found next door don't (`no_recipe_from_values_makes_both_looks`).

One argument covers any strength and any number of directions. *A tick keeps the arrows' totals.* Of the clocks' values it keeps only one thing that adds, their common motion, because a pull is quiet only where linked clocks agree ([3.3.3.4.26](../3_3_3_4_26__total-of-clocks/README.md)). So every total an arrow has must be a multiple of that one number.

Such recipes do exist (`recipeFromUndoneTick`), so the no isn't about nothing. *Not covered:* a recipe that doesn't add, which would treat two pages of a record differently together than apart; and a recipe that reads further back than one tick.

## 2. What carries it through

**Let a gap be a reading of its own.** Read how each clock moved, and its gap to the one before. Don't ask the gaps to close round a ring.

- *Every arrow is one motion and one gap,* up to one scale for all, and no two pairs of readings give the same arrow (`every_arrow_is_one_motion_and_one_gap`).
- *They keep step through any ticks and any looks, in any order* (`readings_carry_arrow_through_every_history`).

This is more than a new name for the arrow. The two readings follow the rules clocks follow anyway. A gap changes by what one clock moved more than the other. A motion changes by core result 2.11's pull, which reads only gaps. Where the gaps close, it is the old picture exactly (`readings_tick_as_values`).

*What is left of the stairs:* after a look they climb by the same height with every round. Every tick keeps that height, up to the scale that everything grows by. Only a look changes it (`ticks_keep_total_gap`). The theory knows such a climb already: [axiom 2b](../../../../../docs/AXIOMS.md) gives clocks no shared zero, and a turn held round a loop of neighbours can't be synced away (`ClockSync.loop_invariant`).

**On a line only.** In a plane or in space, a motion and one gap for each direction are too few numbers: the step of [3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md) has four parts a cell in a plane and eight in space, against three and four readings. Section 1's no, and section 4, hold in any number of directions.

**And these clocks are the path's own.** If they were the clocks of the world, a look here would show next door at once: the clock there has moved and has a gap, and when the thing is found here both are nought (check W3). So the link needs two readings put in:

1. *a gap is a reading of its own;*
2. *each path has its own set of these clocks, and only looks reach them.*

Both readings are put in on this page only. Neither is adopted, neither is one of the named readings of [docs/AXIOMS.md](../../../../../docs/AXIOMS.md), and no core result rests on them.

The second is the big one. It says that the clocks gravity works on and the clocks that make up a path's arrow follow one rule without being the same clocks. [3.3.3.4.26](../3_3_3_4_26__total-of-clocks/README.md) takes up what could join them.

## 3. One small fact, read on each side

*Gaps that come from one table total nought round a ring.*

- **Quantum:** a look leaves an arrow that no table of values gives.
- **Clocks:** a ring of clocks can be set to one time exactly when its gaps total nought (`ring_of_clocks_agrees_if_and_only_if_total_gap_zero`), and letting each clock move its own zero doesn't change that total (`total_gap_unchanged_by_own_zeros`).

The fact is short: each value is added once and taken away once. What it says on the two sides isn't the same news, though. For clocks it is a condition that nature can meet or miss. Known physics: round a turning ring the total isn't nought, which is the Sagnac effect. That isn't proved here. For the arrow it says that a look *always* leaves a climb, if the arrow found points across at all.

**It isn't offered as a [shared piece](../../../../../docs/BOTH-SIDES.md).** On the relativity side the result above is the fact itself with its converse added: nothing in it pulls or moves. *What that side would take:* a proved result about clocks that pull, or frames that move, which needs the total. For instance, that core result 2.11's pull never changes a ring's total gap.

## 4. The look is what tells the two halves apart

![Two panels. A far gap that ticks takes the old gap, adds one motion and takes the other away: the parts make one whole, and shares and any rest are left here. If someone may look, the far pages can be wiped, and only shares are left](figures/gc2_a_far_look_takes_the_rest.png)

[3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md) has one result for clocks and arrows: if nobody can tell whether a rule here or a far step came first, the rule is a rest plus fixed shares, and the rest stays only where the far step's parts make one whole. (Clocks and arrows as the two halves of one result is the wording of a proposal for core result 2.11, on that page. It is under review and not adopted.) Two far steps, taken in turn:

| Far away | The rule here is | Whose rule |
|---|---|---|
| a gap ticks: the old gap, plus one motion, less the other. Parts 1, 1 and −1 make one whole | fixed shares and any rest, exactly (`trades_with_far_gap_if_and_only_if_rest_and_shares`) | clocks |
| a gap ticks, *and someone may look* | fixed shares and no rest: it adds, exactly (`adds_if_and_only_if_trades_with_far_gap_and_look`) | arrows |

*Picture:* a look wipes a page. A rule that writes its rest on a wiped page would give the look away.

**How much is new here.** Trading places with a far look comes to one plain condition, that the rule writes nought on a blank page. So these are 3.3.3.4.24's result with the rest set to nought. What this page adds is the reading that a look wipes a page.

The same goes for any far step that adds up weighted pages, if at least two of them count: with a far look, the rule here adds, whatever the weights total (`adds_if_and_only_if_trades_with_far_row_and_look`). So the arrows half doesn't need a far step that adds two pages, put in as such. A far gap that ticks and a far look are enough.

## How it was found

**The hope was one coin with two faces:** a clock's value now and before *is* the arrow, so core result 2.11's clocks and quantum theory's arrows would be one thing. On a line that works, tick after tick. The first look broke it, and the smallest case above showed why within a few lines: the total round the ring.

**Then three ways round it were tried.**
- *A cleverer recipe* from the same values. A dead end, and provably so.
- *A clock's hand seen from the side,* the arrow as a turning hand and the reading as its shadow. A miss as it was first put: many arrows have one shadow. It comes back as the climb that a look leaves.
- *Reading the arrow off the log,* from the first readings, every tick and every answer since. It works, but after the first look the clocks do no work in it.

What survived is the smallest change: keep the gaps, and drop the demand that they come from values.

**A gain on the side.** The question about looks turned out to answer a different one, what tells clocks from arrows as *rules*. That is section 4.

## Future work

- *A relativity result that needs a ring's total gap.* Take a ring of clocks that pull as core result 2.11 says, or frames in motion round a loop, and prove something about them that can't be had without the total. Section 3's fact would then serve both sides.
- *More than one direction.* Read more than motions and gaps, for instance the gap of a gap round a small square, or show that fewer parts will do.
- *Two tied paths* need an arrow for each *pair* of cells. The readings are then the pair's too, and no longer a set for each path.
- *What joins a path's clocks to the world's.* See [3.3.3.4.26](../3_3_3_4_26__total-of-clocks/README.md).
- *A path's whole tick as the far step.* Section 4 has the far gap, a reading. That the tick of a far path's *arrow* is also a far step whose parts make one whole is still worked only by hand (3.3.3.4.24).

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_25__GapsCarryArrows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_25__GapsCarryArrows.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_25__GapsCarryArrows.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) gc1, gc2.

## Assumptions

- Whole numbers, up to one scale for everything. The strengths are m² out of m² + k² where the log's own tick is used.
- Section 1's recipe adds and keeps step with the tick; some of the arrow stays and some goes; every cell can be reached from every other; and the world isn't so small that two steps lead back.
- Section 2: one line of cells, one path, and the two readings above. Both are put in on this page only. Neither is adopted, neither is one of the named readings of docs/AXIOMS.md, and no core result rests on them. That a path's answers can be places is a reading too, as on 3.3.3.4.17.
- Section 4: the same rule is used on every page of one shared table; a look keeps a page or wipes it. That nature's far-apart steps hide their order this way is a given, not a result.

## Known vs new

| Piece | Status |
|---|---|
| Differences of one function round a closed loop total nought; a system of gaps comes from values exactly when they do | known: standard. The repo has the first part already for steps counted from 0 to m, on any dial (`Moves.yield_aggregate_equal_by_closed_loop_of_corrections`, with `CircleOp.E.rsum_telescope` and `CircleOp.E.rsum_eq_of_closed_loop` on dial 0). Here it is for any finite set with a step and its undoing, in whole numbers; neither covers the other |
| A wave on a net as a quantum state needs parts for the links, not only for the points | known: Costa, Jordan and Ostrander 2017 |
| Clocks can be set to one time all over only if every round trip closes; on a turning ring it doesn't | known: Sagnac 1913; Minguzzi 2010 |
| Far looks that never show force rules that add | known: Gisin 1990; Simon, Bužek and Gisin 2001 |
| The no for every recipe that adds; motion and gap as readings that carry the arrow through every look; the reading that a far look wipes a page, so that 3.3.3.4.24's rest has to be nought, for any weighted far step | ours as statements and Lean proofs, each a short step from known mathematics. Not new physics |

## Sources

- P. C. S. Costa, S. Jordan and A. Ostrander, "Quantum algorithm for simulating the wave equation", [arXiv:1711.05394](https://arxiv.org/abs/1711.05394) (read in part).
- E. Minguzzi, [arXiv:1009.3005](https://arxiv.org/abs/1009.3005) (read in part).
- C. Simon, V. Bužek and N. Gisin, "No-signaling condition and quantum dynamics", Phys. Rev. Lett. 87 (2001) 170405, [arXiv:quant-ph/0102125](https://arxiv.org/abs/quant-ph/0102125) (abstract).
- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2; G. Sagnac, C. R. Acad. Sci. 157 (1913) 708. Cited from general knowledge.
