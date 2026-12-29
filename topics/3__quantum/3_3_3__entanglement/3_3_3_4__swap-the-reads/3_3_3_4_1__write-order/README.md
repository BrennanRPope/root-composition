**Tree [3.3.3.4.1-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Can the write order come from the log itself?

> **Names:** "log" is the append-only record of [4.4.19](../../../../4__gravity/4_4__time-study/4_4_19__append-only-log/), not a logarithm.
> "Happened before" is the order of events a message could join. "Write order" is the one line in which the log writes everything, far-apart entries included.
> An event's "past count" is how many events happened before it.

**What this is.** [3.3.3.4](../README.md) left four ways out for an entangled pair in a fixed log. The project now builds on the first: the log writes one
end first, and no answer shows which. This page states that as one small reading, builds the pair on it, prices it, and asks whether the order must be added or is already there. Pass and
miss were written down and committed before anything was run.

**Dec 25, 2026. The order needs no new structure, only a rule that picks one. A log with a beginning already holds candidates; the simplest is how much has happened behind each event.** Every observer counts the same number, it never contradicts "happened before",
and, if the reading below holds, the answers never show it. **Three things keep it from being the last word.** Other clocks made from the same log (the longest chain is one, and any blend of the two is another) order a few far-apart pairs the other way, and no
answer can ever say which is right. The starts have to be spread evenly and stay unread. And "happened before" is taken here from the light cones of the events; the pair's own strand, the link between its two ends, isn't counted in it, so the log has two kinds of link.

Checked: 11 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds; the pair's answers in exact fractions). Lean, with no real numbers and no choice:
[`Lean_3_3_3_4_1__WriteOrder.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_1__WriteOrder.lean).

![Left, events after a beginning with curves joining those that have 10, 40, 90 and 160 events behind them; reading A has 55 behind it, reading B 109. Middle, the share of far-apart pairs left undecided falls from about 2 percent to 0.1 percent as the log grows. Right, a reader of the coin sees a signal of 0.71 and a reader of the rest sees none, but the rest sorts the runs into groups that score 4 or 2, never the quantum 2.83.](figures/wo1_write_order.png)

## The reading, in one line

**No answer shows the write order.** Run the log from the same collection of starts, write two far-apart readings in either order, and every table of answers is the same. It is a reading of the log, not an axiom: the append-only
log already writes in some order, and this says only that nobody can read it off the answers.

## Set down before the run

**The candidate.** Order events by their past count. On a log with a beginning that is a whole number for every event, and every observer finds the same one.

**1. It is a legal order.** *Pass:* whatever happened before e has a smaller count than e, always, by one argument. *Miss:* one exception.

**2. It decides nearly every pair.** *Pass:* among far-apart pairs in a history of N events, the share with equal counts shrinks as N grows. *Expected:* about like 1/N. *Miss:* a share that settles.

**3. It favours nobody.** *Pass:* on the golden history of [4.4.33](../../../../4__gravity/4_4__time-study/4_4_33__paths-and-frames/README.md) the golden boost about the beginning leaves every count exactly as it was, and events
of equal count lie at equal age, within 2% once the count passes 1000. *Miss:* counts that lean toward one observer.

**4. It is the only natural one.** *Expected miss:* the longest chain of events back to the beginning is another clock made of nothing but the log. Where space is lumpy the two should order some far-apart pairs in opposite ways.

**5. The pair doesn't notice.** *Pass:* with the past count as the write order, both columns of the [two-target check](../two_targets.py) pass, for a chain of several pairs too, and the answers are the same tables if the longest chain
is used instead.

**6. What must stay unread.** *Expected:* knowing one bit of the start is enough to signal. *Surprise:* a bit that is safe to read and still tells the second value apart.

## What happened

**1. It is a legal order: a pass, in Lean.** *Equation:* if e happened before f, pastCount(e) < pastCount(f) (`past_count_grows`). *Shape:* everything behind e is also behind f, and so is e itself, so f's past holds e's
with room to spare. Two events with equal counts are therefore always far apart (`equal_counts_are_far_apart`), and writing by past count is always legal.

**2. It decides nearly every pair: a pass.** Between 1.5% and 2.8% of far-apart pairs tie at 250 events, and between 0.1% and 0.23% at 4000 (O2). A tie needs a rule of its own, any rule, and step 5 says the choice can't show. In a history with a mirror symmetry no rule made
from the order alone can split two mirror-image events; the split has to come from what is written. The count is also final when an event is written: whatever comes later and isn't behind it leaves it alone (`past_count_is_final`), so the rule can run as the log grows.

**3. It names nobody: a pass, on the golden history.** The golden boost leaves every count exactly as it was (O3a), and equal counts lie at equal age, within 0.08% once the count passes 1000 (O3b). So this is where the quantum side meets
the gravity side. [4.4.33](../../../../4__gravity/4_4__time-study/4_4_33__paths-and-frames/README.md) found that a log with a beginning gives each place a rest frame of its own and none shared by all. One write order for the whole log looked
like a shared frame coming back. What is shared is an *age*. On the golden history the curves of equal age (left panel) run, at each place, along that place's own "now"; in lumpy space equal count and equal age part (step 4). *What this doesn't say:* at each place the
curve does pick out one "now", and the writer uses it. The history supplies it, not the rule, as the oldest light supplies a rest frame at each place in our sky. And if a log begins from a whole first row, equal counts are flat rows, one frame shared by all.

**4. It is the only natural one: a miss, as expected.** The longest chain of events back to the beginning is as good a clock. The two order 2.2% of far-apart pairs in opposite ways on the golden grid, 3.3% on scattered events and 5.5% with a
clump (O4). So the log offers a write order, and endlessly many: any count of an event's past that grows along "happened before" will do.

**5. The pair doesn't notice: a pass.** Two pairs, a chain of four and a lopsided three give the same exact table in every order, 108 write orders in all (O5a). That check multiplies the half-turn chances reading by reading, so it shows that the odds *rule* doesn't care about the order (known: far-apart
readings commute). A log with a fixed start for several pairs is on [3.3.3.4.2](../3_3_3_4_2__pairs-in-a-square/README.md). The one pair of 3.3.3.4 scores 2.8284 in either order, with 32.2% of the second values changed by the swap (O5b); no clock plays a part in that check. In Lean: if swapping two far-apart *neighbours* in the write order never shows, no legal order shows, for any number of readings (`legal_orders_agree`). That a neighbour swap never shows is the hypothesis there (`SwapChangesNothing`); 3.3.3.4.2 proves it for any number of pairs, and shows that only the order of a tie's two ends matters at all. *Shape:* slide the first event of one order to the front of the other, then do the
same with the rest.

**6. What must stay unread: as expected, with a surprise.** In the simplest log the start of a pair is a coin (up or down) and a number that settles whether the two answers will agree. Read the coin, and B's odds move by 0.71 when A changes setting: a signal
(O6a). Read the *number*, in full, and there is no signal at all (O6b). So, for an even pair, one unread bit is enough to stop signalling. It is **not** enough for the quantum odds: a reader of the number can sort the runs into groups that score 4 (238 of its 338 values) and
groups that score 2, and none has the half-turn odds (O6d). *Two prices, then:* one bit for the relativity column, the whole start of the pair for the quantum one, as 3.3.3.4 said.

## Both halves in Lean

- **The values depend on the order.** Past 2, some run must change (`past_two_some_run_changes`, 3.3.3.4).
- **The counts don't,** and that is one assumption, not two. It isn't a small one: it compares tables over a given collection of starts, so it holds the even start inside it. If the order can't be read off the answers, neither place can signal (`order_unread_gives_no_signal`). *Why:* B's answers written second are the same as B's written first, and then A's choice isn't in the
  log yet.

## Is there a reason the coin can't be read?

**A reason to expect it, not a proof.** [Axiom 2b](../../../../../docs/AXIOMS.md) says each point reads everything against its own zero, and there is no shared one. A pair's coin says which way is up *for the pair*, so reading it takes a zero the pair and the place share. *Equation:* turning
the pair's zero by half a turn flips both answers and gives back the same collection of starts (O6c). Then each answer comes up exactly half the time, whatever anyone chose, and so it does among the starts that share any mark such a turn
leaves alone (`rezeroing_makes_answers_even`). Such a mark is safe to read.

But a re-zeroing in the axiom's own sense changes nothing that can be compared, and this half turn flips answers. It is a turn of the pair *against* the place. The axiom says the rule treats the two starts alike; it doesn't say they are equally common.

What that still takes:

1. **The starts are spread evenly,** as many turned as unturned. That is the typical start of C59, put in and not derived.
2. **Only what such a turn leaves alone can be read.** Axiom 2b suggests this for the start of a pair; it doesn't say it.
3. **An even pair.** For a lopsided one the answers aren't half and half, and this argument is silent. There no signalling rests on the named reading *ensemble additivity* ([AXIOMS](../../../../../docs/AXIOMS.md)): a tick adds up member by member over the runs. (It was the reading behind core result 2.11 until Dec 29, 2026.)

## What it could become

- **One clock, with a reason.** The likely one: the write order is the order in which the log is grown, one rule for both. Today 4.4.35 grows its history in rows, a clock of the longest-chain kind, while this page counts pasts. No table of answers can decide it, so the reason would have to come from elsewhere, for instance from
  [4.4.35](../../../../4__gravity/4_4__time-study/4_4_35__content-sets-growth/README.md), where content is what makes the two clocks part.
- **An even start, earned.** A mixing step that turns any start into an even one. The pilot-wave form of this is known (Valentini); it is a lead on [4.4.29.2](../../../../../docs/LEADS.md).
- **No beginning, no count.** In a log that goes back for ever every past is endless and this order is gone. So this order needs a beginning. (A *difference* of two counts can be finite even then; untried.)

## The two-target check

| Step | Relativity | Quantum |
|---|---|---|
| Any legal write order, by past count or longest chain | passes: the rule names nobody, and no answer shows the order | passes: 2.8284, for one pair |

This is the one-pair check of 3.3.3.4; the clock plays no part in it.

## Assumptions

- One direction of space for the histories. The Lean statements hold for any "happened before" that is transitive and never loops, in any number of directions.
- "Happened before" is the light cones of the events, not only the paths through time of 4.4.33 and 4.4.34. Along 4.4.33's paths alone the counts would be quite different, since those never leave their wedge.
- The writer may use a far entry already written. It reaches it along the pair's own tie, as on 3.3.3.4. This page doesn't derive that link.
- Each reading has a hidden number of its own, spread evenly. Checked by script only: O2 to O6. O5a covers three states and six choices of settings.
- The clock comparison (O4) uses one shape of clump.

## Known vs new

| Piece | Status |
|---|---|
| Using time since the big bang as the hidden order, detectable as an age and not by any quantum experiment | known: Tumulka 2006 |
| A hidden order drawn from what is already there, not added | known as a programme: Dürr, Goldstein, Norsen, Struyve and Zanghì 2014 |
| The size of the past as a clock that respects "happened before" | known: Geroch 1970, for smooth spacetimes; natural for causal sets |
| Swaps of unrelated neighbours join any two legal orders | known combinatorics |
| Hidden orders and the start that must stay unread | known: Valentini 2002 |
| All of it for a log in whole numbers, in Lean, free of choice | ours (a formal version of known ideas) |
| An evenly spread coin that hides a rule reaching across | known structure (it is how shared randomness and one bit imitate a pair: Toner and Bacon 2003); here for this log |
| Reading axiom 2b as a reason to expect the even coin | ours, a suggestion |
| How often the two clocks disagree | ours, a measurement on these histories |

## Corrected

Dec 25, 2026, after a review: one unread coin stops signalling but doesn't keep the quantum odds (O6d is new); the rule names nobody, though its order does use a "now" at each place; the order is one of endlessly many;
what O5a and O5b test; and axiom 2b gives a reason to expect an even start, not a proof.

## Sources

- B. F. Toner and D. Bacon, "Communication cost of simulating Bell correlations", Phys. Rev. Lett. 91 (2003) 187904.

- R. Tumulka, "The 'unromantic pictures' of quantum theory", [arXiv:quant-ph/0607124](https://arxiv.org/abs/quant-ph/0607124) (2006), sections 3.3.1 and 4.4.
- D. Dürr, S. Goldstein, T. Norsen, W. Struyve and N. Zanghì, "Can Bohmian mechanics be made relativistic?", [arXiv:1307.1714](https://arxiv.org/abs/1307.1714) (2014).
- R. Geroch, "Domain of dependence", J. Math. Phys. 11 (1970) 437 (cited, not read).
- A. Valentini, [arXiv:quant-ph/0106098](https://arxiv.org/abs/quant-ph/0106098) (2002).

## Files

[`write_order.py`](write_order.py), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) wo1.
