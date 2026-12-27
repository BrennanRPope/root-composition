**Tree [3.3.3.4.15-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A coin nobody holds

**What this is.** The last of three inputs that the growing log of [3.3.3.4.12](../3_3_3_4_12__a-tie-in-a-growing-log/README.md) took by hand: a fair coin that nothing else reads. This page draws it from the record, and joins it with the tie ([3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md)) and the odds ([3.3.3.4.14](../3_3_3_4_14__only-the-record-counts/README.md)) in one growing log. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for any growing log.** There is no tie, no odds and no coin among the givens. Every finished log comes equally often in every order it can grow in. And where two answers have equal arrows, they come equally often, and nothing written before can foretell which.

![The log so far, with two equal arrows on its record and nothing written that says which. The birth that reads it parts the runs in two equal halves. In each half the log now holds one answer and one arrow. Only now is there an answer to read, and a guess made before is right in half of the runs](figures/cn1_not_written_yet.png)

*The picture:* the old log had a coin in its pocket and a rule against peeking. This one has nothing in its pocket. No one can peek, because the answer isn't written yet.

Lean, 184 lines, with no real numbers and no choice: [`Lean_3_3_3_4_15__CoinNobodyHolds.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_15__CoinNobodyHolds.lean). Checked besides, by a script on random growing logs: 5 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about three seconds).

## The statement in full

**Given**
- the growing log of 3.3.3.4.13: a birth waits for its parents, reads what they wrote and nothing else, and acts on its own paths of the one record. It may turn them, read one of them, or both. Each path is a line of births;
- the shares of 3.3.3.4.14: each run writes one answer at each reading, and only the record counts.

**Then**
1. `same_share_in_every_order`: a finished log has the same events and the same share of the runs in every order, for any number of ties, where which events exist is an outcome. So any question about finished logs has the same odds in every order. By 3.3.3.4.14 that share is the sum of the squared arrows over the scale;
2. `a_fair_coin`: two answers with equal squares behind them come equally often, whatever the log has written before;
3. `no_guess_beats_it`: guess the answer from the log so far, by any rule. The guess is right in half of the runs;
4. `the_record_never_settles_it`: if the log so far ruled one of the two answers out, no run would go that way at all;
5. `an_even_tie_tosses`: read one end of an evenly tied pair first, at any setting. All its answers are equally likely.

## How it was done

**1. A birth is a step.** Its turn and its reading make one act on its own paths (`Doing.whole`), so 3.3.3.4.13 applies: every order leaves one record. The scales multiply to the same number in every order. Only the record counts, so the share is the same (`same_share_in_every_order`).

**2. Equal squares, equal shares.** In 3.3.3.4.14 the price of a unit arrow is one number for the whole log. Two answers with equal squares behind them hold equally many unit arrows (`a_fair_coin`). *Shape:* two piles with the same number of coins.

**3. A guess picks one of two equal piles.** Whatever the rule, it picks one pile for each past, and each pile is half (`no_guess_beats_it`).

**4. The old coin, found.** An evenly tied pair has a table that is a turn, and a turn of one end is one too. So all its rows are equally long, and each row is one answer (`an_even_tie_tosses`).

## What the script adds

- 120 random rules, every finished log of each, 1049 in all, for three ways to pick the next birth. One of the ways looks at the log so far. The shares agree log for log (C1), and add up to the whole (C2). Which events exist is an outcome in 57 of the rules.
- **Past Bell's 2, with no odds put in.** One tie from one meeting, two settings at each end: a score of 82/29, about 2.828 (C5). The cap of [3.3.3.4.11](../3_3_3_4_11__past-the-cap/README.md) is just above it.

## What is still assumed

| | |
|---|---|
| **No longer put in** | the tie, its odds, the coin, and the rule that only the ends may read it |
| **Used, and already in the theory** | one record for all paths (core result 2.10); parents and own paths only (axiom 3a); counting the runs (axiom 1a). See [AXIOMS](../../../../../docs/AXIOMS.md) |
| **The one input: only the record counts** | logs that leave the same record come equally often. The tie's odds and the coin both rest on it. It is drawn from smaller parts on [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md) |
| **Arrows that can cancel** | earned but for one reading. A cell's values are numbers with turns by core result 2.9; That a birth may mix the arrows of different answers, by a turn that keeps squares, comes from the clock's own tick between two neighbouring cells, on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md); it reads a path's answers as places |

**What this does not say.** It doesn't say what picks the answer in a single run. It says that the record doesn't, and that nothing written before knows. In a log where the past settles everything, the pick would have to hang on something that isn't on the record.

**What each theory gives.** Relativity: no birth order is special, and that comes out. Quantum theory: equal arrows, and an answer that isn't on the record until it is written.

## What came of it

**A lead worth following? Yes, the strongest so far on this road.** A log grown birth by birth, as gravity's log is, now has quantum ties, quantum odds and quantum chance, and never shows its order. What was three inputs is one sentence: only the record counts.

**What it could become**
- *Only the record counts, derived.* Done on [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md), from locality read on records, grouping and counting.
- *Why arrows mix.* Found for two neighbouring cells on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md): the clock's own tick is such a turn.
- *A tie inside gravity's own accounts* (4.4.38, part B). What it would take: an account that also carries paths of this record.

## Set down before the proof

The growing log of [3.3.3.4.12](../3_3_3_4_12__a-tie-in-a-growing-log/README.md) had a fair coin put in at the start, with a rule that only the two tied ends may read it. [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md) earned the tie from one shared record, and [3.3.3.4.14](../3_3_3_4_14__only-the-record-counts/README.md) the odds from "only the record counts". This page goes for the coin, and joins all three in one growing log.

**Given**
- the growing log of 3.3.3.4.13: a birth waits for its parents and acts on its own paths of the one record, by a turn, a reading, or both;
- the shares of 3.3.3.4.14: each run writes one answer at each reading, and only the record counts. No coin, and no rule about who may read what.

**Then**
1. *the order never shows, with nothing put in:* every finished log has the same share of the runs in every order it can grow in, for any number of ties, where which events exist is an outcome; and that share is the sum of its squared arrows over its scale;
2. *a fair coin:* two answers with equal squares behind them come equally often, whatever the log has written before. Reading either end of an evenly tied pair first, at any setting, is such a toss;
3. *nothing else can read it:* nothing written before foretells the answer. A guess made from the log so far, by any rule, is right in half of the runs. If the record settled the answer, no run would go that way at all.

*Pass:* one Lean argument for any growing log and any log's readings; a coin nowhere in the givens. *Miss:* a hidden start that holds the answer; a rule that keeps others from reading; two orders of one pair only.

**What each side supplies.** Relativity: no birth order is special. Quantum theory: equal arrows, and an answer that isn't on the record until it is written.

**Said beforehand.** The coin isn't explained by something smaller here. It turns out to be the place where the record runs out. What picks the answer in a single run stays open: the record doesn't.

## How the bars came out

A pass on all three.

## Assumptions

- The givens above. Finitely many paths, each with finitely many values; the odds use room for fresh paths, as on 3.3.3.4.14.
- Two finished logs are compared. That a rule finishes isn't proved here.

## Known vs new

| Piece | Status |
|---|---|
| Quantum odds don't depend on the order of far-apart steps | known, standard |
| The first reading of an evenly tied pair is a fair toss at any setting | known, standard |
| No earlier record foretells it, if quantum theory's odds hold | known: Bell 1964; Colbeck and Renner 2011 |
| All of it in a log where which events exist is an outcome, from one input about records, as one Lean proof | ours as a statement and a proof; not searched for beyond general knowledge |

## Sources

- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics 1 (1964) 195.
- R. Colbeck and R. Renner, "No extension of quantum theory can have improved predictive power", Nat. Commun. 2 (2011) 411.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py) (uses [`weaving.py`](../3_3_3_4_13__one-record-nothing-reaches/weaving.py) of 3.3.3.4.13), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) cn1.
