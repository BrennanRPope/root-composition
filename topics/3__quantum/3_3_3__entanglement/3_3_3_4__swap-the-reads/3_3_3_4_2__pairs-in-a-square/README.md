**Tree [3.3.3.4.2-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Pairs in a square: one entry for a pair, or a hidden order?

> **Names:** "log", "happened before" and "hidden order" are as on [3.3.3.4](../README.md). "The square" is that page's picture: two entangled pairs shared by two places. At the
> first place, pair 1 is read and then pair 2; at the second place, pair 2 and then pair 1. A "wire" lets a value read earlier at a place choose the setting of the next reading there.

**What this is.** 3.3.3.4 tells its ways out apart on one pair. This page puts two of them on the square, with wires. First, *one entry for the pair*: does the square always have exactly one answer? Second,
*the hidden order*: a log with one fixed start for any number of pairs, whether its order ever shows, and how much of an order it needs. Pass and miss were written down and committed before each run.

**Dec 25, 2026. One entry fails unless one end secretly goes first. The hidden order passes, and it is much smaller than it looked: one direction for each strand, not a "now" for everywhere.** Swap two far-apart events that no strand joins, and no value in any run
changes. Swap the two ends of one strand, and values change but no table does. Both are proved for any number of pairs, wires included.

Checked: 9 checks, exact ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about ten seconds). Lean, with no real numbers and no choice:
[`Lean_3_3_3_4_2__PairsInASquare.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_3_3_3_4_2__PairsInASquare.lean).

![Left, a square: at the first place A1 is read and its value chooses A2's setting; at the second place B2 is read and its value chooses B1's setting; dashed lines join A1 to B1 and B2 to A2. Right, going round the square may ignore a value, copy it or flip it, which gives one answer, two answers or none.](figures/ps1_square.png)

## Set down before the run

**On paper first.** With wires, pair 1's entry needs a setting that pair 2's entry fixes, and the other way round. Going once round the square turns one yes-or-no value into a yes-or-no value. If the way round ignores what it starts from,
there is one answer. If it copies it, there are two. If it flips it, there is none.

**1. One entry on the square.** *Expected:* exactly one answer in every wiring only if, in one of the pairs, an end never looks at the far setting, which is an end that goes first: a hidden order after all. A rule that treats its two ends alike and scores past 2 has
wirings with no answer and wirings with two. *Pass for one entry:* a rule past 2, with its ends alike, that has exactly one answer in every wiring. By one argument, in Lean, for every rule and not by trying rules.

**2. A fixed start for many pairs.** Each pair gets a coin and a hidden number, all fixed at the start, and nothing else is random. *Pass:* on the square, with wires, every legal write order gives the same table, and it is the half-turn rule's, in exact fractions, while some values change
from order to order. *Miss:* one table that differs.

**3. The step 3.3.3.4.1 assumed.** *Pass:* a proof that swapping two far-apart neighbours in the write order changes no table of that log (`SwapChangesNothing`), for any number of pairs, wires included. *Miss:* a condition it needs that a log of pairs doesn't meet.

**4. The order lives only on strands** (added after 1 to 3 had been run, and before this was). In the log of 2, a value looks only at its own start, its setting and the far end of its own strand. So the hidden thing may be one direction for each strand and nothing more.
*Pass:* on the square, and on three pairs round a triangle of places, two legal write orders that send every strand the same way write the same values in every run; and the table is the same whichever strand gives way in a loop. *Miss:* a value that depends on more than the directions, or a table that
changes with the way a loop is broken, which would be a signal.

## What happened

**1. One entry: a miss for it, as expected.** *Equation:* an answer is a value x with x = round(x), where "round" is one trip round the square. *Shape:* a value that has to come back as itself. If an end of pair 1 ever looks at the far setting, and the matching end of
pair 2 does, one wiring flips the value and has no answer, and another copies it and has two (`loop_with_no_answer`, `loop_with_two_answers`). If one of those ends never looks, every wiring has exactly one answer
(`one_answer_if_first_end_never_looks` and its mirror), and an end that never looks is an end that goes first. A rule that treats its ends alike and scores past 2 always meets the bad wiring
(`alike_ends_past_two_break_a_loop`). In the census, a rule that is even-handed at score 2.8 leaves 0.4% of wired squares with no answer and as many with two (Q3); with A leading in pair 1 it is one answer every time (Q1).

So one entry has to do one of three things: pick a leading end, which is the hidden order; hold every possibility open until the far end is read; or let chance pick. A deadlock is the same thing said in time: A2 can't be read until A1 has a value, A1's value waits for B1, B1
for B2's value, and that waits for A2.

**2. One fixed start for many pairs: a pass.** The wired square gives one table in all 6 legal orders and all 16 wirings (Q4), three pairs round a triangle of places give one table in all 90 (Q6), and both are the half-turn rule's exactly; [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) proves the exact table in Lean, for any pairs and any order. The values do move: in half of the
square's runs, some value differs between two of the orders (Q5).

**3. The step 3.3.3.4.1 assumed: a pass, in Lean.** Swapping two far-apart neighbours changes no table, for any number of pairs, wires included (`order_never_shows`), so every legal order gives the same table (`every_legal_order_same_table`). *Shape:* swap the two ends of one pair, and
the runs change places in twos: each run becomes the one with that pair's coin turned over, or stays as it was. No condition was needed that a log of pairs doesn't meet. Two are needed and stated: a setting looks only at what happened before it, and each pair's coin is even.

**4. The order lives only on strands: a pass, in Lean.** Off the strands a swap changes nothing, not even one value in one run (`off_strand_swap_changes_no_value`). So a run depends on the write order only through which end of each strand goes first
(`same_directions_same_values`). The square's 6 orders are 3 patterns of directions, and the triangle's 90 are 7 (Q7). *Shape:* light-cone links and strand arrows make one network, and a write order is only a way of laying it out in a line. The order in which other far-apart
events are written goes back to being bookkeeping, as on [4.4.21](../../../../4__gravity/4_4__time-study/4_4_21__written-edge/README.md) and [4.4.24](../../../../4__gravity/4_4__time-study/4_4_24__down-set-growth/README.md).

**What sets the priority in a loop?** The square has four patterns of directions and one is never written: the one that closes a loop with "happened before" (Q8). When three of its links are down, the last strand has no choice left. *Which* strand is last is set by the order in which the
log grows, and nothing on this page picks that. What the page does show is that it can't matter to a reader: the table is the same whichever strand gives way. So the leftover freedom is one direction for each strand, held together by one rule: no loops.

## A lead: runs that count as undos

Let every run have fixed local answers, with no order and nothing reaching across, and let some starts count as *minus* one run, like a reversing entry in a ledger. Then a score s needs undo weight at least (s − 2)/4, since every such run scores 2 or −2, and
that much is enough for an even table (Q9: 0.2071 at 478/169). That is **twice** the share of values the swap must change, (s − 2)/8, on 3.3.3.4: the share at one end plus the share at the other.

It isn't a rival to the hidden order. It gives the counts and no account of one run, and nobody finds trials struck out afterwards. It might be the layer *under* the counts: signed weights over local answers give exactly the tables that can't signal, which is known
mathematics (Abramsky and Brandenburger 2011, 2014; Al-Safi and Short 2013). What would make it more than bookkeeping here: a pair made by a meeting (core result 2.13), with its undo (2.12), turning out to carry just these signed counts. Not tried.

## The two-target check

| Step | Relativity | Quantum |
|---|---|---|
| One entry, ends alike, on a wired square | no table to judge: some runs have no answer, some have two | the same |
| Hidden order, one direction for each strand, any number of pairs | passes: one table for every legal order (Lean) | passes on the square and the triangle: the half-turn rule's table exactly (at settings that score 2.8) |

## What it could become

- **Strand directions from the growth of the log.** If the rule that grows the log on [4.4.35](../../../../4__gravity/4_4__time-study/4_4_35__content-sets-growth/README.md) says which event is born next, it sets each strand's direction and keeps them free of loops, and there is one order with one reason.
- **More than pairs.** A tie of three or more cells that isn't built from pairs has no single far end to look at. O5a on [3.3.3.4.1](../3_3_3_4_1__write-order/README.md) says the odds rule doesn't mind; a fixed-start log for such ties isn't built.
- **An even coin, earned,** as on 3.3.3.4.1.

## Assumptions

- Ties are pairs, each read once at each end. Settings are fixed or wired to values read earlier at the same place.
- The start holds an even coin for each pair and a number spread evenly. The half-turn odds are written into the rule that uses that number; the order doesn't produce them.
- The directions are set without looking at the starts. If a pair's own coin or number chose which end leads, the proof wouldn't cover it.
- In Lean the settings of a one-entry rule are yes or no, and the log of pairs takes settings of any kind. Checked by script only: the census, the half-turn table, the two shapes of loop.

## Known vs new

| Piece | Status |
|---|---|
| A loop in which a value fixes itself can have no answer or several | known: the standard trouble with closed loops |
| One bit sent along the pair, with an even shared coin, gives the pair's odds | known: Toner and Bacon 2003 |
| Far-apart readings give the same odds in any order | known quantum theory |
| Links that ignore distance as the seat of quantum behaviour | known as a programme: Markopoulou and Smolin 2004 |
| Signed weights over local answers give exactly the tables that can't signal | known: Abramsky and Brandenburger; Al-Safi and Short |
| One entry past 2 with its ends alike always meets a loop with no answer | a short argument, ours; not searched for in print |
| A fixed-start log of pairs depends on its write order only through one direction for each strand, and its tables not at all, in Lean | ours, as a statement about this log |
| Undo weight is twice the swap share | a short step from known results; not found in print in a short search |

## Sources

- B. F. Toner and D. Bacon, "Communication cost of simulating Bell correlations", Phys. Rev. Lett. 91 (2003) 187904.
- F. Markopoulou and L. Smolin, "Quantum theory from quantum gravity", [arXiv:gr-qc/0311059](https://arxiv.org/abs/gr-qc/0311059) (2004).
- S. Abramsky and A. Brandenburger, "The sheaf-theoretic structure of non-locality and contextuality", [arXiv:1102.0264](https://arxiv.org/abs/1102.0264) (2011); "An operational interpretation of negative probabilities and no-signalling models",
  [arXiv:1401.2561](https://arxiv.org/abs/1401.2561) (2014).
- S. W. Al-Safi and A. J. Short, "Simulating all nonsignalling correlations via classical or quantum theory with negative probabilities", [arXiv:1301.2170](https://arxiv.org/abs/1301.2170) (2013).

All cited from their titles and general knowledge, not reread for this page.

## Files

[`square.py`](square.py), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ps1.
