**Tree [3.3.3.4.12-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A tie in a growing log

**What this is.** The bridge between two halves of the project. [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md) has a log that grows birth by birth, as gravity's log does, and never shows its birth order; but its births read their parents only, so it can't pass Bell's 2. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) has tied pairs that pass 2 with a hidden order; but its list of events is fixed beforehand. Here one log does both.

**Dec 25, 2026. Proved, in Lean, for any growth rule and any one tie.** Two births, however far apart, are tied: whichever is born first writes a coin, the other reads it across the tie. What they write can decide which events ever exist. In a single run, that can depend on which was born first. Over an even coin it never shows: the two orders grow the very same logs, just as often.

![Four finished logs of one growth rule. With the left end born first, a coin that says no gives a small log and yes a larger one. With the right end born first it is the other way round. Crossing arrows join the logs that are the same](figures/gl1_two_piles.png)

Lean, 282 lines, with no real numbers and no choice: [`Lean_3_3_3_4_12__TieInAGrowingLog.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_12__TieInAGrowingLog.lean). Checked besides, by a script on random growth rules: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about six seconds).

## The statement in full

**Given**
- a growth rule: a birth waits for its parents, reads what they wrote and nothing else, and may turn out not to happen;
- a tie: two births a and b, the *ends*. Whichever is born first writes the start's coin as its answer. The other reads that answer and the setting beside it, and writes the same or the opposite, as the start says for the two settings. A setting is whatever the end's parents make it;
- neither end descends from the other, and only the ends read the coin;
- logs grown until nothing is ready, with both ends born.

**Then**
1. `same_log`: grow a log with a first and coin c. Grow another with b first and the coin turned over exactly if the ends disagreed. They are one and the same log: the same events, the same records;
2. `the_order_never_shows`: take every start with the coin on either side. For any two clocks, each picking for each start which end is born first, every yes-or-no question about the finished log has the same count. That includes which events exist, how many, and every record;
3. `one_run_shows_a_disagreement`: with the same start and the same coin, the two finished logs are the same exactly when the ends agree.

## How it was done

**1. With one end first, a tie is one more link.** Then the second end has the first as an extra parent, and the rule reads parents only. So all of 4.4.38 holds: whatever order the other births come in, the finished log is one (`write_reads`).

**2. A finished log reads the same both ways.** In it every birth has written exactly what the rule gives when it reads the log as it stands. Read it with b as the first end: b's answer is a coin, and a's is that coin, turned if they disagree. That fits too (`turned`). *Shape:* a coin on a glass table, seen from above and from below.

**3. Two logs that both fit are one.** A growing log can only write what a fitting log already holds (`settled_holds`). Used both ways, it makes the two logs equal.

**4. The coin comes in both sides.** Whether the ends agree doesn't depend on the coin, because it hangs on what their parents wrote (`coin_blind`). So turning the coin over trades two starts, and the pile of logs is the same pile. *Shape:* the crossing arrows.

No growth rule, no order and no family size is looked at on its own.

## What the script adds

- 150 random growth rules, grown in random orders: the turned log is the same log in all 1200 runs. The ends disagree in 718 of them, and in 322 of those other events exist in the other order (G1 to G3).
- **Past Bell's 2.** With quantum theory's shares 8, 8, 9 and 1 in 10, the *bare number of births* scores 14/5. In every run that number is the same in both orders, while in 28 of 80 runs different events exist (G5). A log can hide its order run by run in its size, and only over many runs in its events.
- **More than one tie.** Two ties at once, each free to steer the other's settings, still give one table for all four orders, for 60 random growth rules (G4). That isn't proved.
- **It can fail.** With a bent coin, or a coin that another birth has read, the order shows (G6).

## What each theory gives, and what is put in

| | |
|---|---|
| **From relativity** | neither birth order is special, even for which events exist |
| **From quantum theory** | shares past 2, which no log of parents-only births can have |
| **Put in by hand** | the tie, the shares, the even coin, and that nothing else reads it |

For one pair the even coin was drawn from the hidden order on [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md), and ties from meetings on [3.3.3.4.10](../3_3_3_4_10__shared-strand/README.md). Since then all four have been drawn from one shared record: [the tie](../3_3_3_4_13__one-record-nothing-reaches/README.md), [the shares](../3_3_3_4_14__only-the-record-counts/README.md) and [the coin](../3_3_3_4_15__a-coin-nobody-holds/README.md).

## What came of it

**A lead worth following? Yes, the strongest of this run.** The gravity side grows its space from a log like 4.4.38's, where which events exist is an outcome. That log can now carry a tied pair without showing its order. So ties and growth no longer need two separate logs.

**What it could become**
- *Any number of ties.* Done on [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md), which also takes away the tie put in by hand.
- *A tie inside gravity's own accounts.* 4.4.38's part B carries the accounts that bend space, and they read parents only. What it would take: an account that also carries a coin, and a place where two of its births are tied.

## Set down before the proof

Two proved pages can't share a log yet. On [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md) a log grows birth by birth, which events exist is an outcome, and the birth order never shows. But every birth there reads its parents only, and such a log stops at Bell's 2. On [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) tied pairs go past 2 with a hidden order. But the list of events is fixed beforehand. This page puts a tied pair inside a growing log.

**Given**
- a growth rule as on 4.4.38: a birth waits for its parents and reads nothing else, and whether it happens at all may depend on what they wrote;
- two births, the *ends* of a tie, that break this rule: whichever is born first writes the start's coin, and the other reads it, however far away, and writes the same or the opposite, as the start says for the two settings. The settings are whatever the ends' parents wrote;
- neither end descends from the other;
- the coin is even: every start comes once with heads and once with tails. No birth but the ends reads it.

**Then**
1. *turned, not changed:* every finished log with one end first is a finished log with the other end first, with the coin turned over exactly when the ends disagree;
2. *the order never shows:* over all starts, every question about the finished log gets the same count of yeses whichever end is born first. That includes which events exist;
3. in a single run the finished log is the same in both orders exactly when the ends agree.

*Pass:* one Lean theorem for any growth rule and any tie, resting on 4.4.38's growing log, no choice, no real numbers. *Miss:* a list of events fixed beforehand; growth rules gone through one by one; family sizes tuned so that a count comes out.

**What each side supplies.** Relativity: neither birth order is special. Quantum theory: ends that agree and disagree in a way no parents-only rule can, once the shares pass 2. The shares are put in.

**Said beforehand.** One tie, not yet any number. The first plan counted births with family sizes chosen to fit; the statement above needs no sizes. That a hidden order must change something in single runs past 2 is known here already ([3.3.3.4](../README.md)).

## How the bars came out

A pass. The settled statement needs no family sizes, so nothing was tuned.

## Assumptions

- One tie, two-valued answers, and both ends born in the logs compared.
- The clock may look at the start, but not at the coin.
- Logs that can be finished. That a rule finishes isn't proved here.

## Known vs new

| Piece | Status |
|---|---|
| A log whose births read parents only is the same in every order | known as confluence; proved on 4.4.38 |
| Past 2, single runs must depend on the order | known: Hardy 1992, Gisin 2010; here [3.3.3.4](../README.md) |
| An even coin nobody reads hides it | known for a fixed list of events: Valentini 2002; here 3.3.3.4.3 |
| Growth that hides its birth labels | known: Rideout and Sorkin 1999, for growth without ties |
| One log where which events exist is an outcome, with a tie past 2 and an order that never shows, for any growth rule | ours as a statement and a Lean proof; not searched for beyond a few short searches |

## Sources

- D. P. Rideout and R. D. Sorkin, "Classical sequential growth dynamics for causal sets", Phys. Rev. D 61 (1999) 024002.
- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Phys. Rev. Lett. 68 (1992) 2981.
- N. Gisin, "Impossibility of covariant deterministic nonlocal hidden-variable extensions of quantum theory", Phys. Rev. A 83 (2011) 020102, arXiv:1002.1392.
- A. Valentini, "Signal-locality in hidden-variables theories", Phys. Lett. A 297 (2002) 273–278.

Cited from general knowledge, not reread for this page.

## Files

[`growing.py`](growing.py) (a log that grows, with ties), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) gl1.
