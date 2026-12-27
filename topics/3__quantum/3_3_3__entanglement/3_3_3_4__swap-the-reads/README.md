**Tree [3.3.3.4-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3 entanglement](../README.md)

# Swap the reads: does it matter which end of an entangled pair is read first?

> **Names:** "log" is the append-only record of [4.4.19](../../../4__gravity/4_4__time-study/4_4_19__append-only-log/), not a
> logarithm. "Happened before" is the order of events a message could join (Lamport's word, relativity's light cone).
> "Hidden order" is an order of writing that nothing readable shows. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

**Dec 24, 2026.** One entangled pair, read at two places too far apart for either to hear of the other. Observers moving at
different speeds disagree about which reading came first. **So write one log twice from the same start, once with A's
reading first and once with B's. The odds come out the same. The values can't, in every run: a log that fixes each value
from what is already written, and scores past Bell's 2, must change some of them. At the quantum score at least 10.4% of
the values change, averaged over the four setting pairs. So a deterministic append-only log that gives each reading one value when it
is written, and whose start doesn't foretell the settings, carries a real order of writing that nobody can read.** The first half is known physics; the count is ours, as far as we found.

Checked: 11 checks, exact ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt)). Lean, free of choice and of
real numbers: [`Lean_3_3_3_4__SwapTheReads.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4__SwapTheReads.lean).
The [two-target check](two_targets.py) is made to be reused: any step of the theory can be put through it.

![Three panels. First, a pair made at one point and read at two places, with two tilted lines showing two observers' nows crossing the readings in opposite orders. Second, the log with A's reading written first and B's on top, B able to read A's. Third, the same earlier log with B's reading first and A's on top.](figures/sr1_the_test.png)

## The journey

**1. Why this test comes first.** Relativity and quantum theory have to hold at the same step, not one after the other. The
smallest fact both speak about is one entangled pair read at two far-apart places. Relativity says no message joins the
readings, so nothing readable may depend on which came first. Quantum theory says the pair reaches 2√2 and neither side
can signal.

**2. The odds pass almost for free.** [3.3.3](../README.md) already had this: with the half-turn rule neither end can signal,
and who reads first doesn't change the odds. Here a fixed log with a hidden number does it exactly, in fractions: the
same table of answers both ways, at a score of 478/169 = 2.82840, just short of 2√2 = 2.82843 (which is no
fraction, so a fraction can only close on it).

**3. Then ask about one run, not the odds.** Keep the earlier log fixed and swap the two writings. If the swap never changed
a value, then A's value would be the one A writes when it goes first. At that moment B's setting is not in the log yet,
so A's value depends on the earlier log and A's setting alone. The same goes for B. Two values like that are Bell's
fixed answers, and they stop at 2 ([C71](../../../../docs/CLAIMS.md), `Entanglement.chsh_mix`). So past 2 the swap must change values in
some runs (`order_free_run_is_two`, `past_two_some_run_changes`). This is Gisin's argument (2010), after Hardy (1992),
said for the writer of a log.

**4. How many?** Compare each run with the one where both places write on their own. The two differ only at setting pairs
where the second value depended on going second, and each such pair can add at most 2 to the sum:

  |S| ≤ 2 + 2·(setting pairs where the second value changes).

That one line covers every deterministic log (`sum_le_two_add_twice_changes`). Averaged over runs and over the four setting
pairs, a score s needs a share of at least **(s − 2)/8** of the second place's values to change, and by the mirror
argument the same share at the other place (`changes_needed`). At 14/5 that is one in ten; at 2√2 it is (√2 − 1)/4,
about 10.4%.

![Least share of values changed by the swap against the score: zero up to 2, then a straight line reaching 10.4% at 2√2 and 25% at 4. The simplest hidden-order log sits higher, at 32%.](figures/sr2_least_changes.png)

**5. The count can't be improved.** Forty runs, written out in Lean, meet it exactly at 14/5, with one value in ten changed, the
same table of answers both ways and no signal (`forty_runs_reach`, `forty_runs_changes`, `forty_runs_same_table`,
`forty_runs_no_signal`). Every other score up to 4 is met too, by mixing: runs that always win score 4 and change one value in four, runs that never change score 2, and a mix of the two
stays on the line (on paper, not in Lean). The simplest log with the full half-turn odds changes about a third. A log this free could also
score 4, so 2√2 is not a gift of the order: it comes from the half-turn rule (C72).

## What the argument uses

1. **One value per reading, fixed by the log so far.** No chance, and no second result.
2. **A setting enters the log only with its own reading.** This one carries the weight: a reading written first can't know
   the setting still to come.
3. **The earlier log doesn't change with the settings chosen later.** Page
   [4.4.26.1](../../../4__gravity/4_4__time-study/4_4_26__writer-signatures/4_4_26_1__hidden-order-bell/README.md) found the operation's own log
   holds exactly 0 bits about such choices, from a typical start (C59).
4. **"The same run" means the same earlier log.**

It does **not** use locality. The writer may read the whole log, near or far. So making the two ends neighbours doesn't
get round it, as step 1 of the ways out shows.

## Ways out, side by side

![Four sketches. A hidden order: an arrow from A's reading to B's. One entry for the pair: both readings feed one entry, and A has no value yet. Settings already in the log: the earlier log knows both choices. Values from outside: both values arrive from outside the log.](figures/sr3_ways_out.png)

**One strand seen in two places.** Take the pair as one thing with two ends. (This *strand* is a link between two places, and not one of the paths through time of the later pages.) This is 3.3.3's "one cell in two places", so it
is not a new object. It answers *how* the second end knows about the first: along the strand the two ends are neighbours,
through a link that space doesn't show, and the link still can't carry a message, because the first end's choice never
shifts the second end's odds. It has known relatives in ER = EPR (an entangled pair as a bridge nothing can cross;
Maldacena and Susskind 2013) and in extra-dimension readings of Bell (Genovese 2022). It doesn't answer *which end was
written first*. Being neighbours lets each reading see the other, and the argument above already allows that. A lens in
the sky, one source seen twice, is a weaker picture: both images copy one past event, a shared start, and shared starts
stop at 2. So the strand needs one of these four:

| Way out | Passes the swap? | What it keeps | What it costs |
|---|---|---|---|
| **A hidden order.** The log writes one end first, and nothing shows which | odds yes, values no | one value per reading, no chance, append-only, the strand | happened-before is no longer the only real order. The hidden one must cover every pair at once, and the earlier log must stay unreadable |
| **One entry for the pair.** Both settings and both values are written together | yes, nothing to swap | no chance, no hidden order, the strand | until the far end is read, the first reader has no value; and pairs that loop may have no answer, or two |
| **Settings already in the log** | yes | one value per reading, no hidden order | the pair's hidden start must be matched to the later choices: 0.046 bits at least, for evenly used settings (Hall 2011; a numerical minimum on 4.4.26.1), where the log's typical start gives 0 |
| **Values from outside,** like the births on [4.4.27](../../../4__gravity/4_4__time-study/4_4_27__random-cells/README.md) | the question falls away: a run with chance in it can't be run again | one value per reading, no hidden order | the log no longer decides everything, and the two values must arrive as one birth in two far places |

Four more accounts are not on the list, and why:

- **All at once, or backwards in time.** A value that depends on a setting still to come. An append-only log rules it out by what it is. It is the mirror of "settings already in the log".
- **Many entries.** Every result is written. It is the one known way to keep determinism, locality and no hidden order together; this log writes one.
- **One log for each place.** Closed by core result 2.15, as under "One entry, priced", unless values stay open or come from outside.
- **A hidden influence with a finite speed.** Not the same as an order, which has no speed. It would show ([4.4.26.1](../../../4__gravity/4_4__time-study/4_4_26__writer-signatures/4_4_26_1__hidden-order-bell/README.md), H1; Bancal and others 2012).

**The hidden order, priced.** An append-only log already has an order of writing. Until now that order could be read as bookkeeping (4.4.21, 4.4.24). Here it
becomes part of the physics, and that is the addition. Three things follow.
*First,* every observer still agrees on happened-before, and it is still the only order anyone can read; but it stops being
the only order there is. *Second,* the order can't be picked pair by pair. Two pairs shared by the same two places can be
given orders that loop with happened-before (picture below), so one order has to run through the whole log. That is a
"now" for everywhere, unseen. *Third,* in every run past 2 the second value moves with the far setting
(`above_two_reads_the_far_setting`). Whoever could read the earlier log in full could therefore use it to signal. So the
order stays hidden only while the start stays hidden. This is known for hidden-variable theories in general (Valentini 2002).

![Four readings at the corners of a square: A1 before A2 at one place, B2 before B1 at the other. Dashed arrows B1 to A1 and A2 to B2 close a loop.](figures/sr4_one_order_for_all.png)

**One entry, priced.** The obvious reply is that the first reader surely saw something. If each side saw a value and the
meeting of the records keeps it, the values are fixed answers again and stop at 2
(`seen_values_kept_by_a_meeting_stay_within_two`). Core result 2.15 says meetings do keep what they are given, so here the
theory rules on itself: the first reader must have *no value yet*, not a value that is later corrected. In the laboratory both
sides' records are made long before light could join them. Salart and colleagues (2008) let each click move a small mirror
within about 7 microseconds, at stations 18 km apart (60 microseconds for light), and the pair still passed 2. So "not
yet" would have to mean after that. If instead the entry counts as written when the first end is read, it holds a setting
nobody has chosen, and happened-before no longer orders entries. A second price is on [3.3.3.4.2](3_3_3_4_2__pairs-in-a-square/README.md): two pairs that loop.
In the check below, "one entry" is the same rule as the hidden order with A first. The two differ in what exists when, not in the rule.

**Values from outside, priced.** One birth value for each reading doesn't help: they are more of what the run starts from,
and the count holds with them included (`births_at_each_place_change_nothing`). The two values must come in together.

**Which one?** The hidden order: it keeps one value per reading and an append-only log, and moves all chance to the start. It needs a writer that can use a far
entry, starts that are spread evenly and can't be read, and an order that never loops. For a log of pairs that order is only one direction for each tie ([3.3.3.4.2](3_3_3_4_2__pairs-in-a-square/README.md)). No table shows it ([3.3.3.4.3](3_3_3_4_3__order-never-shows/README.md)), and a choice at one end shows nowhere outside its future ([3.3.3.4.4](3_3_3_4_4__outside-the-future/README.md)). Such an order also allows only steps that treat a sum as the sum of its parts ([3.3.3.4.5](3_3_3_4_5__hidden-order-forces-adding/README.md)). Real chance would need fewer of these, and no experiment tells the two apart while the start is even.
So this is a choice to hold determinism as a principle, not a finding that it is cheaper. The project builds on this one (Dec 25, 2026, [DECISIONS.md](../../../../docs/DECISIONS.md)); no axiom changes. What it
leads to is on [3.3.3.4.1](3_3_3_4_1__write-order/README.md): for a log with a beginning an order can be read off the log itself (more than one), and for an even pair one unread bit is enough to stop
signalling. The rest of the pair's start must stay unread too, or a reader could sort the runs into groups that beat the quantum score.

**What it changes elsewhere.** On [4.4.21](../../../4__gravity/4_4__time-study/4_4_21__written-edge/README.md) and
[4.4.24](../../../4__gravity/4_4__time-study/4_4_24__down-set-growth/README.md) the order in which unrelated events are born can't be seen
in the values the scalar operation writes. That stays true, and this page says what it means: such a log is order free,
so it stops at 2. A log that carries entangled pairs has to write values that do depend on birth order, while their odds
don't.

## The two-target check

Each step of either line of work, spacetime from order and counting or spacetime from what is shared, is put through
both columns. *Relativity:* the same table of answers in both orders and no signal. *Quantum:* the half-turn odds, within a
thousandth of 2√2. The last column is a price, not a verdict. A step counts when both columns pass, or when a column that
can't be tested yet says why.

| Step | Relativity | Quantum | Score | Values changed by the swap |
|---|---|---|---|---|
| Both answers settled at the start | passes | fails | 2.0000 | none |
| Fixed log with a write order nobody can read | passes | passes | 2.8284 | 32.2% |
| One entry for the whole pair | passes | passes | 2.8284 | none; the first reader has no value until the far end is read |
| A sharp reading rule on a lopsided pair | fails | fails | 2.0000 | none |
| Fewest changes at score 14/5 (a bound) | passes | fails | 2.8000 | 10.0% |
| A log that always wins (nothing stops it but the half turn) | passes | fails | 4.0000 | 25.0% |

To judge a step of your own, give [`two_targets.py`](two_targets.py) a list of earlier logs and the two values each order writes:

```python
from two_targets import Step, judge, table, untested
print(table([judge(Step("my step", starts, a_then_b, b_then_a)), untested("a grid", quantum="it carries no pair yet")]))
```

## Assumptions

- The four points under "What the argument uses". Nothing local is assumed.
- Two places, two settings each, values ±1. More places or settings are not tried.
- Lean: everything named above. Checked by script only: the observers' clocks (W1), the count over all 4096 writers as a
  cross-check (W2), the half-turn odds (W4), the loop (W6). Cited, not redone: Salart's timing, Hall's price of foretold
  settings, Bancal's result that a hidden influence at any finite speed would show.

## Known vs new

| Piece | Status |
|---|---|
| A deterministic account that doesn't care which reading came first is local, so it stops at 2 | known: Gisin 2010; Blood 2010; for elements of reality, Hardy 1992; assumptions sorted out by Rutzinger 2026 |
| Deterministic accounts past 2 could signal if their hidden start were known | known: Valentini 2002 |
| The least average communication for 2√2 is √2 − 1 bits | known: Pironio 2003 (the same excess over 2, counted in bits) |
| At least a share (s − 2)/8 of values change under the swap, and no better bound holds | ours; not found in print, and a short step from Pironio's |
| The argument for an append-only log, in Lean, free of choice | ours (a formal version of known physics) |
| A meeting that keeps seen values closes the "settled later" way out, through core result 2.15 | ours (reading); the loophole itself is Kent's (2005) |

## Sources

- N. Gisin, "On the impossibility of covariant nonlocal 'hidden' variables in quantum physics", [arXiv:1002.1390](https://arxiv.org/abs/1002.1390) (2010).
- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Phys. Rev. Lett. 68 (1992) 2981.
- C. Blood, "Derivation of Bell's locality condition from the relativity of simultaneity", [arXiv:1005.1656](https://arxiv.org/abs/1005.1656) (2010).
- Rutzinger, "Gisin's argument and the limits of causal explanations in relativistic spacetime", [arXiv:2608.18010](https://arxiv.org/abs/2608.18010) (2026).
- S. Pironio, "Violations of Bell inequalities as lower bounds on the communication cost of nonlocal correlations", [arXiv:quant-ph/0304176](https://arxiv.org/abs/quant-ph/0304176) (2003).
- A. Valentini, "Signal-locality in hidden-variables theories", [arXiv:quant-ph/0106098](https://arxiv.org/abs/quant-ph/0106098) (2002).
- A. Kent, "Causal quantum theory and the collapse locality loophole", Phys. Rev. A 72 (2005) 012107, [arXiv:quant-ph/0204104](https://arxiv.org/abs/quant-ph/0204104).
- D. Salart et al., "Spacelike separation in a Bell test assuming gravitationally induced collapses", [arXiv:0803.2425](https://arxiv.org/abs/0803.2425) (2008).
- J. Maldacena and L. Susskind, "Cool horizons for entangled black holes", [arXiv:1306.0533](https://arxiv.org/abs/1306.0533) (2013).
- M. Genovese, "Can quantum non-locality be connected to extra-dimensions?", [arXiv:2211.02884](https://arxiv.org/abs/2211.02884) (2022).
- J.-D. Bancal et al., Nature Physics 8 (2012) 867; M. J. W. Hall, Phys. Rev. A 84 (2011) 022102, [arXiv:1102.4467](https://arxiv.org/abs/1102.4467)
  (the 0.046 bits), after Phys. Rev. Lett. 105 (2010) 250404.

## Corrected

Dec 25, 2026, after a review: the headline names all its conditions; the hidden order is an addition and has three needs; one entry can fail on a loop; the source of the 0.046 bits; real chance
dissolves the swap test and doesn't half-pass it; what must stay unread; four accounts left off the list.

## Files

[`two_targets.py`](two_targets.py) (the reusable check), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt),
[`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) sr1 to sr4.
