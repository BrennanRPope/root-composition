**Tree [3.3.3.4.2-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Pairs in a square: one entry for a pair, or a hidden order?

> **Names:** "log", "happened before" and "hidden order" are as on [3.3.3.4](../README.md). "The square" is that page's picture: two entangled pairs shared by two places. At the
> first place, pair 1 is read and then pair 2; at the second place, pair 2 and then pair 1. A "wire" lets a value read earlier at a place choose the setting of the next reading there.

**What this is.** 3.3.3.4 tells its ways out apart on one pair. This page puts two of them on the square, with wires. First, *one entry for the pair*: does the square always have exactly one answer? Second,
*the hidden order*: a log with one fixed start for any number of pairs, and whether its order ever shows. The section below was written and committed before anything was run.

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
