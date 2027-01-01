**Tree [3.3.3.4.13-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# One record, and nothing reaches across

**What this is.** The first of three inputs that the growing log of [3.3.3.4.12](../3_3_3_4_12__a-tie-in-a-growing-log/README.md) took by hand, now earned. There, one end of a tied pair was simply allowed to read what the other end wrote. Here no birth reads anything far away. The tie comes out of the log's one shared record. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for any growth rule, any number of paths and any number of ties.** Births act only on their own paths. In every order the log can grow, the same events happen and the same record is left. And from two paths at rest (the value on each stands at its own zero) that meet once, a tie appears that no list of answers fixed beforehand can copy.

![Two paths at rest meet once, part, and are read far apart, with no word going across. Beside them the one record of both, a square of four cells with one crossed out. If the left end writes yes, one row remains and the right end can only write no. If the right end writes yes, one column remains and the left end can only write no](figures/or1_one_record.png)

*The picture:* one cloth, cut by two people who never speak. Where the first cut goes decides what is there for the second. Nothing travels: it is one cloth.

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_13__OneRecord.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_13__OneRecord.lean). Checked besides, by a script on random growing logs: 5 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about five seconds).

## The statement in full

**Given**
- a growth rule: a birth waits for its parents; what it does, and whether it happens, hang on what they wrote and on nothing else;
- paths, each a line of births: of two births on one path, one is an ancestor of the other;
- one record for all paths together: a whole-number arrow for each way the values can stand on them;
- a birth acts on the record at its own paths only. It may turn them, join them or read them.

**Then**
1. `Act.on_comm`: births with no path in common trade places on the record, whatever they do, readings included;
2. `same_record_in_every_order`: any two finished logs of one rule have the same events, the same words and the same record, whatever the orders;
3. `both_read`: two paths read, in either order, leave the entries of one table and nothing else;
4. `a_tie_nobody_put_in`: start two paths at rest and let them meet once. Then what one end can write depends on what the other wrote, in either order; and no answers fixed beforehand, one for each end and setting, fit what the record allows.

## How it was done

**1. Own paths, own business.** An act mixes old arrows into new ones, and how much of each goes in hangs only on its own paths. If two acts share no path, each finds the other's untouched. So it doesn't matter who goes first. One short argument covers turns, meetings and readings together. The older proof for meetings alone, on [3.3.3.4.10](../3_3_3_4_10__shared-path/README.md), is now a case of it.

**2. Ancestors always come first.** 4.4.38 shows that a birth never comes before its parent. The same holds for every ancestor (`ancestors_come_first`). So if two births can come in either order, neither is an ancestor of the other, and then they share no path.

**3. Slide one order into the other.** Every legal order can be reached by swapping such neighbours ([3.3.3.4.1](../3_3_3_4_1__write-order/README.md)). Each swap leaves the record alone.

**4. Is it a real tie?** Two gloves in two boxes also agree without a word going across, because the answers were fixed at the start. So one more step was needed. Turn the settings, and the allowed answers go round in a ring that doesn't close:

![Four squares of allowed answers, for the four pairs of settings. Yes and yes at the turned settings can happen. It means yes at the left end as it stands, and yes at the right end as it stands. But those two together can't happen](figures/or2_no_list_fits.png)

Suppose each end's answers were fixed beforehand, one for each setting. Then a run that says yes and yes at the turned settings (1) would have to say yes at both plain settings as well (2). But that cell is crossed out. So no such list exists, and the tie is not a pair of gloves. This uses no odds at all, only what can and can't happen.

## What the script adds

- 300 random growing logs on five paths, each grown with several answers and in several orders: one record every time, 900 logs in 3469 orders (R1). Which events exist changes with the answers in 202 of the 300 rules (R2).
- Of 400 random pairs of far-apart readings, what the second can write changes with the first one's answer in 128 (R3). So ties turn up unasked.
- **It can fail.** Let two births act on one path with neither behind the other, and the order shows (R5).

## What is still assumed

| | |
|---|---|
| **No longer put in** | that one end reads the other; that there is only one tie |
| **Used, and already in the theory** | one record for all paths together: core result 2.10 (cells combine as a product). In [AXIOMS](../../../../../docs/AXIOMS.md) it rests on own zero (2b) and on the named reading "meetings are combined picks" |
| **Used, from locality (3a)** | a birth reads its parents and touches only its own paths |
| **Meaning given here** | a zero arrow means "can't happen". The next page gets that from the counting |
| **Births on one path** | a birth here may turn or read one path by itself. The reading [*what an event is*](../../../../../docs/AXIOMS.md#1-the-physics-axioms), adopted Dec 29, 2026, has at least two points share an event, so such a birth needs a second party, or another word. Open; the results here hold for any number of paths in a birth |
| **Arrows that can cancel** | earned but for one reading. That a cell's values are numbers with turns, a half turn being minus one, is core result 2.9 (values are complex, C82), and 2.10 carries it to the record of many cells. That a birth may mix the arrows of different answers, by a turn that keeps squares, comes from the clock's own tick between two neighbouring cells, on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md); it reads a path's answers as places. The step in part 4 needs it: the turned setting uses a minus one, and without canceling a fixed list would fit |
| **Still by hand** | how often each answer comes, and the fair coin |

The one shared record now carries what the reading across used to carry. That is the honest exchange: a rule about two special births is gone, and a result about all cells stands in its place.

**What each theory gives.** Relativity: far-apart births have no order, and a birth touches only what is near. Quantum theory: one record for the whole, which doesn't split into a part for each place.

## What came of it

**A lead worth following? Yes.** It closes the lead that 3.3.3.4.12 left open, any number of ties, and by a simpler road. It also removes the clash with locality: a tie needs no rule in which a far birth is read.

**What it could become**
- *The odds.* Done on [3.3.3.4.14](../3_3_3_4_14__only-the-record-counts/README.md): if how often a log happens hangs on its record and on nothing else, the odds are the squares of the arrows.
- *The fair coin.* What it would take: the same argument at two equal arrows, in a growing log.

## Set down before the proof

The growing log of [3.3.3.4.12](../3_3_3_4_12__a-tie-in-a-growing-log/README.md) carries a tied pair without showing its birth order. Three of its inputs are put in by hand: that one end reads the other across the tie, how often they agree, and a fair coin that nothing else reads. This page goes for the first, the deepest of the three: the other two say how often things happen *on* a tie, so the tie comes first.

**Given**
- a log grown birth by birth as on [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md): a birth waits for its parents, and what it does and whether it happens hang on what they wrote and on nothing else;
- paths, each a line of births: of two births on one path, one is an ancestor of the other;
- one record for all paths together, an arrow for each way the values can stand on them. That is core result 2.10 (cells combine as a product), not a new input;
- a birth touches the record on its own paths only. It may turn them, join them or read them. No birth is told what a far one wrote.

**Then**
1. births with no path in common trade places on the record, whatever they do, readings included;
2. so any two orders in which a log can grow leave the same events and the same record: any number of paths, births, readings and ties, and which events exist is an outcome;
3. from paths at rest, with no tie put in, one meeting and two far-apart readings: what the second reading can still find depends on what the first one wrote, in either order. That is the reading across, now a result;
4. it is more than a shared list: no answers fixed beforehand, one per end and setting, fit what this record allows.

*Pass:* 1 and 2 as one Lean argument for any births, resting on 4.4.38's growth, with 3 and 4 on one small example; no reads across anywhere in the givens. *Miss:* a rule in which an end is handed the far answer or setting; a tie in the start; only pairs of readings, or only one tie; orders gone through one by one.

**What each side supplies.** Relativity: far-apart births have no order, and what isn't near isn't touched. Quantum theory: one record for the whole, which doesn't split into a part for each place.

**Said beforehand.** The record of all paths together carries the weight here. It rests on the named reading "meetings are combined picks" ([AXIOMS](../../../../../docs/AXIOMS.md), section 1). How often each answer comes isn't touched here: this page only says which answers are possible, reading a zero arrow as "can't happen". That births on separate paths trade places is standard for quantum circuits. The example in 4 is Hardy's (1993).

## How the bars came out

A pass on all four. No birth is handed a far answer or setting, the start has no tie, and the orders are covered by one argument.

## Assumptions

- The four givens above.
- Two finished logs are compared. That a rule finishes isn't proved here.
- The record uses whole-number arrows. That covers every fraction, up to scale.

## Known vs new

| Piece | Status |
|---|---|
| Operations on separate parts of a circuit trade places | known, standard for quantum circuits |
| Any legal order gives the same final state | known: Blute, Ivanov and Panangaden 2003, for causal graphs of quantum operations |
| A tie shown by what can and can't happen, with no odds | known: Hardy 1993 |
| The same inside a log where which events exist is an outcome, as one Lean proof with no choice and no real numbers | ours as a statement and a proof; not searched for beyond general knowledge |

## Sources

- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Phys. Rev. Lett. 71 (1993) 1665.
- R. F. Blute, I. T. Ivanov and P. Panangaden, "Discrete quantum causal dynamics", Int. J. Theor. Phys. 42 (2003) 2025.

Cited from general knowledge, not reread for this page.

## Files

[`weaving.py`](weaving.py) (a growing log with one record), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) or1 and or2.
