# One hidden order for growth and for writing (Dec 25, 2026)

**Tree [4.4.38-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.37](../4_4_37__where-events-are-written/README.md) (where the log writes its next event)

> **Names:** "Happened before" is the order of events a signal could join. A "legal order" puts events one after another and never contradicts it. A "birth" writes one event, or two neighbours when an account splits. The "past count" of an event is how
> many events lie behind it, its age on [4.4.33](../4_4_33__paths-and-frames/README.md). The "longest chain" is the most births one can pass on the way back to the first row. A "path" is a path through time, a value on its way from one event to the next. "Account", "room", "gain", "bend" and "turn" are as on 4.4.37. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Three pictures of the same dotted history, each half blue. In the first the blue fills level by level; in the second it runs up one corner; in the third it is ragged](figures/oh1_three_orders.png)

**What this is.** The quantum side needs a write order that nobody can read: which end of an entangled pair is written first ([3.3.3.4.1](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_1__write-order/README.md)). The gravity side grew its log by shared rows. Can both use one order?
Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **9 of 9 pass** in about 20 s, against bars set before the run (below). Pictures: [`figures.py`](figures.py). Lean: [`Lean_4_4_38__OneHiddenOrder.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_38__OneHiddenOrder.lean) (step 2, for any rule that reads its parents only, and for these accounts; no choice, no real numbers).

**What it isn't.** One direction of space, with 4.4.37's rule, which is put in by hand. It gives no reason why the order must be one and not another.

## The answer first

**Yes. And gravity can't tell which order it is.** Growth needs no order at all, only parents. A programmer knows this world: when every part of a network waits only for its own inputs, any schedule gives the same result.

1. **No rows are needed.** *An event is born when the two paths that meet there have been sent.* That is the whole rule of when.
2. **Every legal order writes the same history,** event for event and account for account. So every patch bends the same. The order is as hidden from gravity as it is from the answers of an entangled pair.
3. **"Least behind it first" is an order the entangled pair may use.** Growth doesn't need it and is not disturbed by it. It never contradicts a signal, it can be run as the log grows with no look ahead, and it is the past count of [3.3.3.4.1](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_1__write-order/README.md).
4. **The past count is itself a tick,** the one of [4.4.36](../4_4_36__content-in-the-tick/README.md): next = left + right − before + what is written here.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| Birth with no rows | **Passes**: the finished history holds no trace of the order, and the rule names no rows | **Passes the same test**: swap two far-apart births and nothing written changes |
| Write by past count | **In part**: everyone counts alike, but the count starts from a first row, whose frame it remembers | **Fits**: it is the write order the entangled pair is given there |
| A reading that decides content | **Passes for the table** of geometries, not for a single run | **As for the pair itself**: single runs change with the order, the table doesn't |

**Is it a lead worth following? Yes.** The order an entangled pair needs can be laid over a growing, bending log without changing anything in it.

## Set down before the run

**The candidate.** 4.4.37's rule with no shared rows: *an event is born when the two paths that meet there have been sent. It takes its account from one parent, by turns, and splits if there is room for two.* Its content rides in the account.

1. **No rows needed.** *Pass:* born one at a time, the history is 4.4.37's, event for event, account for account. *Miss:* one difference.
2. **Any legal order gives the same history.** *Pass:* identical for every order tried, wild ones included, and one argument why. *Miss:* one order that differs.
3. **Birth order can be the write order.** *Pass:* "born next: the ready event with least behind it" can be run without looking ahead, extends happened-before, and is the past count. *Miss:* an event born after one with more behind it.
4. **Which clock is it?** *Expected:* the past count can be worked out from what arrives. *Miss:* it needs a look at the whole log.
5. **Where the clocks part.** *Expected:* past count and longest chain order few far-apart pairs in opposite ways, more of them with a clump.
6. **The bend.** *Pass:* with content carried in the accounts, patches bend as on 4.4.37, within 10%.
7. **What would break it.** *Expected miss:* if a place keeps one shared pot, the history depends on the birth order.
8. **Paths against light cones.** *Expected:* the two pasts differ by a thin edge, and its share shrinks with age.
9. **A reading that decides content.** *Expected:* a single run's geometry depends on the write order, the table of geometries doesn't.

All nine came out as passed or expected.

## The journey

### 1. Two paths meet

4.4.37 already made each event look only at its two parents. What was left of the rows was a shared beat: all events of a row at once. It isn't needed. Let any event be born as soon as both its paths have been sent. "By turns", which looked like
a shared clock, is one mark in the account: *last time I went right, so now I go left.*

One thing had to change first. On 4.4.37 the pull of content was looked up at a place and shared out over it. That is a look around, so it went: each account now **carries its own share of the content**, and shares it when it splits. The bends stay
(H6: 1.01 and 1.03 of what is expected with content everywhere, 0.97 and 1.05 on a clump).

### 2. Why the order can't matter

**One argument.** What an event writes depends on its two parents and on nothing else. Take the first event, in any order, that is written differently from another run. Its parents came earlier, so they are the same in both. Then it is the same too. So there is no first
difference, and there is none at all. *Shape:* a jigsaw. The picture is in the pieces and their neighbours, not in the order you lay them.

202 orders were run to the end, 200 of them random and one that races up a single corner before touching the rest: one history, to the last whole number (H1, H2). The idea is known. Causal-set growth asks for it under the name of label invariance, and rewriting
systems have it as confluence. What is ours is that a growth rule that *bends* has it.

**It is proved in Lean, for any rule that reads its parents only.** Two growing logs never disagree on an event that both have written (`histories_never_disagree`), so two finished ones are the same history (`same_history_in_every_order`). Growing in some order and being a legal order are the same thing
(`birth_order_is_legal`, `legal_order_grows`). The accounts of 4.4.37, content included, are such a rule (`accounts_read_parents_only`), from any first row.

**What would break it** (H7). Let the events of one place draw on a shared pot, first come first served. Now 20 orders give 20 histories, between 7,493 and 7,876 events. *Rule of thumb:* whatever two far-apart events share must have been shared out before they part.
4.4.35 had just such a pot; accounts are what it takes to do without.

### 3. Least behind it first

A ready event knows its parents, so it knows how much lies behind it. Always let the one with least be born next. Whatever that birth makes ready has more behind it than the birth itself, so the log never has to go back for one it should have written earlier (H3). *Shape:* water
rising through a landscape. So the birth order *is* the order by past count, and it is found while growing, not worked out afterwards.

How does an event know its count without looking back over the whole log? *Equation:* what lies behind left and behind right overlaps exactly in what lies behind "before". So **next = left + right − before + what is written here** (H4, exact). That is the size tick of 4.4.36
with a push of one for each event. The longest chain obeys it too, with no push at all.

**The past count of a far-apart event is settled before either is read.** It depends only on what lies behind. So a reading at one place can't move the other up or down the order, and there is no loop between what is read and when it is written.

### 4. Which clock?

![Red lines beside level grey ones; in a shaded band the red lines dip](figures/oh2_two_clocks.png)

Other clocks from the same log are just as legal: the longest chain, or any blend of the two. They order 0.4% of far-apart pairs in opposite ways in empty space, and 1.4% with a clump (H5). Where content has slowed the growth, a light cone reaches back over *more* events, so an equal
count comes sooner. By step 2 the choice can't show in the geometry. **So the log still offers more than one order, and gravity adds no reason to prefer one.** What speaks for the past count is that it counts events and nothing else.
Since growth needs no order, the order could also belong to the paths of entangled pairs alone, and everywhere else be mere bookkeeping.

### 5. Paths or light cones

What lies behind an event can be counted in two ways: along its own paths, or as everything its birth had to read. They differ when an event is one of a split pair, since each twin has only one path from the past. The paths miss a thin edge of the light cone, 1.6% on average
at depth 10 and 1.2% at depth 120, and the two orders disagree on 1.2% of far-apart pairs (H8). **The second is the one to use:** a twin's account may come from the parent on the other side, so the paths alone would allow an event to be born before something it reads.

### 6. A reading that moves content

Now join the two sides. Let the two answers of an entangled pair decide where content goes. The value written second depends on the order, so a *single run* can end in a different geometry when the order is swapped: 2 runs in 8 here. But the *table* of geometries is the same (H9). *Why:* the geometry is
worked out from the answers, and the table of answers doesn't notice the order. So what hides the order from the pair hides it from gravity.

## What it could become

1. **A reason for one order.** It would take something that both sides can feel and that differs between clocks. Growth is ruled out here, for every rule in which an event looks only at its parents.
2. **A beginning in place of a first row.** Done on [4.4.39](../4_4_39__one-beginning/README.md): grown from one event, the first row's frame goes, and that of the expansion is left.
3. **Ties.** The same history, with a pair written along it: do ties follow the gap at every distance?
4. **Finishing, in Lean.** The Lean file shows that a small log grows and finishes. That every log with a last row can be finished is run by the checks, not proved.

## Assumptions

- One direction of space, a first row of accounts, and 4.4.37's rule with content carried in the accounts. Content rides at rest; content that crosses from account to account is not covered.
- H1 to H4 and H7 to H9 are exact, on histories of 5,000 to 29,000 events; step 2's argument covers all of them. H5 and the disagreement in H8 are samples of 40,000 pairs. H6 uses rows, for speed, which H1 and H2 allow.
- The pair in H9 is the simplest one: two settings, held fixed, with answers that agree in three runs of four.

## Known vs new

| Piece | Status |
|---|---|
| Growth that doesn't depend on the order of births | Known: label invariance in causal-set growth (Rideout and Sorkin 2000); confluence in rewriting; networks that wait for their inputs (Kahn 1974). Proved here in Lean |
| Always taking the least first never has to go back | Known (shortest-path search, Dijkstra 1959) |
| Counting a union by taking off the overlap | Known |
| **A growth rule that bends by content and has every legal order in common** | Ours; not found in a short search |
| **The past count as the size tick with a push of one per event** | Ours, a short observation |
| **One order for growth and for an entangled pair, hidden from both** | Ours, for this model |

## Sources

- D. P. Rideout, R. D. Sorkin, "A classical sequential growth dynamics for causal sets", Phys. Rev. D 61 (2000) 024002, [arXiv:gr-qc/9904062](https://arxiv.org/abs/gr-qc/9904062) (seen in a search, not reread).
- G. Kahn, "The semantics of a simple language for parallel programming", IFIP 74; E. W. Dijkstra, Numer. Math. 1 (1959) 269 (both from general knowledge).

## Files

- [`births.py`](births.py): the log born one event at a time, with any order.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): H1 to H9.
- [`figures.py`](figures.py) → [`figures/`](figures/): oh1 and oh2, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
