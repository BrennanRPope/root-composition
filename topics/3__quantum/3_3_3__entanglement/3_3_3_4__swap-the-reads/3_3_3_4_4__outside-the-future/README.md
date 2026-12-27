**Tree [3.3.3.4.4-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Nothing shows outside the future

**What this is.** The second piece that relativity and quantum theory share, on the log of [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md). Relativity says what counts as the future of a choice. Quantum odds force a far value to change with that choice.
This page proves, about one and the same far value, that it must change in some runs and that its odds never do.

**Dec 25, 2026. Proved, in Lean.** Change anything you like inside a future: settings, wires, even which events happen. Every tally of what is written outside it stays the same. Yet once a pair scores past 2, the value at its far end changes in an exactly known number of runs, and that number isn't zero.

![An orange dot at the tip of an orange cone, the future of the choice, with two events inside it. A dashed orange arrow, the pair's tie, runs from the dot to a blue dot outside the cone](figures/of1_outside_the_future.png)

At the settings that score 478/169, turning the near end changes the far value in 239 of every 338 starts. As many go from yes to no as from no to yes, so the far end can't tell.

![Two pairs of bars, before and after the near end is turned. Between two dashed lines, 239 of 338 columns swap blue for grey in the heads row and grey for blue in the tails row. The blue total is 338 of 676 both times](figures/of2_moves_that_cancel.png)

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_4__OutsideTheFuture.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_4__OutsideTheFuture.lean). Checked besides, by a script that runs small logs start by start: 5 checks, whole numbers only
([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about a second).

## The statement in full

`moves_but_never_shows`. **Given**

- the log of 3.3.3.4.3: any finite list of pairs, a coin and a number below n for each pair, and agreement counts k p a b from 0 to n;
- `before`, any relation on the ends of the pairs, and a **future** F: if x is in F and x is before y, then y is in F;
- a rule that gives each end its setting from what happened before it, and a legal write order in which every end is written at most once;
- one pair with an end y in F and an end x outside F, both written, y first;
- settings a₀, a₁ for y and b₀, b₁ for x that score past 2: k(a₀, b₀) + k(a₀, b₁) + k(a₁, b₀) > 2n + k(a₁, b₁).

**Then,** for every setting b held at x:

1. **the value at x moves:** it differs between "y set to a₀" and "y set to a₁" in exactly 2 · |k(a₀, b) − k(a₁, b)| · (2n)^(pairs − 1) of the (2n)^pairs starts;
2. **nothing outside F shows it:** every yes-or-no question about the record outside F, x included, gets the same number of yeses. That holds for "y set to a₁", and for any other history whose events and settings outside F are the same, whatever it holds inside F, in any legal order;

**and** for b₀ or for b₁ the number in 1 is more than zero.

Part 2 alone, with no pair singled out and no score, is `nothing_shows_outside_the_future`.

## How it was done

**1. Write the future last.** Take any legal order and pull everything outside F to the front, keeping each part's own order. This is legal too: the only thing that could go wrong is an event outside F that comes after one inside, and a future has none (`future_last_is_legal`). *Shape:* slide the cone to the top of the page.

**2. Use the order theorem.** [3.3.3.4.2](../3_3_3_4_2__pairs-in-a-square/README.md) proved that all legal orders give the same table. So the table outside F can be read off the order that writes F last. By then the record outside F is finished, and what is written inside F can't touch it.
*Equation:* table(any legal order) = table(outside F, then F) = table(outside F).

**3. Compare two histories.** Their parts outside F have the same events and the same rule, so they give the same table. That is part 2, for all of F at once. No pair and no event is looked at on its own.

**4. Count the starts that move.** The far value is the near one, turned over when the pair's number isn't below k (`pair_values`). So it moves exactly when the number lies between the two marks k(a₀, b) and k(a₁, b), on either side of the coin (`far_value_moves`). *Shape:* the second picture, the columns between the dashed lines.

**5. Why the count can't be zero for both b₀ and b₁.** If both gaps were zero, a score past 2 would say 2 · k(a₀, b₀) > 2n, and no count is above n.

**What came of the length.** The bar was about 250 lines, and past it a second look. The first complete version had about 300. The second look found two steps written out here and on 3.3.3.4.3 alike; they are now two lemmas on that page (`one_pair_asked`, `pair_values`), used by both. That brought it back to about the bar, with the example in it.

## An example with wires, not flat in one direction of space

On the crossed order of 3.3.3.4.3 each pair's first end lies behind the other two pairs' second ends, and those ends choose their settings by the answers behind them. Turn the first end of the first pair from (1, 0) to (1, 1). Its future holds itself and two second ends; its own partner is outside.
With the partner held at (12, −5) its value changes in 239 of every 338 starts, at (12, 5) in 1 of 338, and no tally outside changes (`on_the_crossed_order_a_choice_never_shows`).

The script checks small cases on its own: two pairs, every relation between their four ends that has a legal order, every future. In 2464 pairs of histories no tally outside changes, while in 806 of them some value does (O1, O2). Leave out something that belongs to the future, and tallies do change (O3).

## What each theory gives here, and what is put in

| | |
|---|---|
| **From relativity** | which events come after which, and so what a future is. Not how matter bends space |
| **From quantum theory** | shares that score past 2, so that a far value has to move. At whole-number arrows they are quantum theory's own |
| **Put in by hand** | the shares, the even coin, a start nobody reads |
| **What the theorem adds** | both facts about the same far value, for a whole future at once, in one log with a fixed start |

| Step | Relativity | Quantum |
|---|---|---|
| A choice at one end of a pair | passes: no tally outside its future changes (Lean) | passes: the pair keeps its odds, and the far value moves as often as they ask (Lean) |

**The honest wording.** That nothing can be signalled outside the future is known physics, and so is that a far value must move past a score of 2. Part 2 alone also holds for ordinary shared coins. And a score past 2 isn't quantum theory's alone: a made-up box that scores 4 passes just as well. What keeps quantum
theory's score below 2√2 is not on this page.

**A lead worth following? Yes.** The next step is a log that *grows*, whose births alone score past 2, stated through part 2. It would show the two theories in one growing history instead of one that is laid out beforehand. After that, a reason for the shares, so that they need not be put in by hand.

## Set down before the proof

**Given** the log of 3.3.3.4.3 with any agreement shares k/n, any relation "happened before", and a *future* F: a set of events that holds everything that comes after any of its members. Take two histories of the log. Outside F they hold the same events and choose settings by the same rule. Inside F both may differ.
Every event is written at most once. One pair has an end y in F and an end x outside F, and its shares score past 2.

**(a)** Every yes-or-no question about the record outside F counts the same number of starts in both histories.
**(b)** With y written first, and for one of x's two settings b, exactly 2·|k(a₀, b) − k(a₁, b)|·(2n)^(pairs − 1) starts write a different value at x when y's setting goes from a₀ to a₁, and that number isn't zero.

*Pass:* both in one theorem, about the same end x; one argument for the whole of F; no real numbers, no choice; in about 250 lines. *Miss:* (a) only for one pair, or only when both histories hold the same events; a proof that goes pair by pair or order by order; (b) without the exact count.

**Said beforehand.** That nothing signals outside the future is known physics, and so is that a far value must move past a score of 2. Past 2 isn't quantum theory's alone. The piece covers pairs read once at each end, not any history of meetings.

## How the bars came out

Both parts pass, in one theorem, about the same end x, for a whole future at once. The two histories may hold different events inside it. The count is exact. The length is a near miss at first and a pass after the second look, as told above.

## Assumptions

- Ties are pairs, and each end is read once. This is not yet a statement about any history of meetings, where cells meet again and again.
- "Happened before" can be any relation. Where it has loops there may be no legal order, and the theorem then says nothing.
- The rule for settings and the write order don't look at the starts. If someone could read or choose the starts, a signal would be possible.
- The far value moves *in this log*, which has a fixed start and writes y first. A log that writes x first moves y's value instead. That a fixed-start log must move one of them is on [3.3.3.4](../README.md).

## Known vs new

| Piece | Status |
|---|---|
| No signalling: a far choice never changes the odds here | known: Eberhard 1978; Ghirardi, Rimini and Weber 1980 |
| With a fixed start, a score past 2 needs a far value that depends on the other end's setting | known: Bell 1964 |
| Such a dependence stays hidden while the starts are spread evenly | known: Valentini 1991 and 2002 |
| Boxes that score up to 4 and still can't signal | known: Popescu and Rohrlich 1994 |
| One statement for a whole future, any relation, any number of pairs, settings wired to earlier answers and different events inside, with the exact count of moved starts for the same far end, in core Lean without choice | ours as a statement and a Lean proof; a short step from the known results and from 3.3.3.4.2 |

## Sources

- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics 1 (1964) 195–200.
- P. H. Eberhard, "Bell's theorem and the different concepts of locality", Nuovo Cimento B 46 (1978) 392–419.
- G. C. Ghirardi, A. Rimini and T. Weber, "A general argument against superluminal transmission through the quantum mechanical measurement process", Lett. Nuovo Cimento 27 (1980) 293–298.
- S. Popescu and D. Rohrlich, "Quantum nonlocality as an axiom", Found. Phys. 24 (1994) 379–385.
- A. Valentini, "Signal-locality, uncertainty, and the subquantum H-theorem", Phys. Lett. A 156 (1991) 5–11; "Signal-locality in hidden-variables theories", Phys. Lett. A 297 (2002) 273–278.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) of1, of2.
