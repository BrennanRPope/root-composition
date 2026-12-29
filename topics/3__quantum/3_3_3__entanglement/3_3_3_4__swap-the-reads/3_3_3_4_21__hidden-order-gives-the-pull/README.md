**Tree [3.3.3.4.21-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order gives the pull

**What this is.** Neighbouring clocks pull on each other, and core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) says the pull is a straight line: so much for each step of gap. Until Dec 29, 2026 that result leaned on a named reading, *ensemble additivity*, which is the same as no signal through a pair of neighbours. Since then it rests on what this page is about. This page gets the straight line from something the quantum pages already use: nobody can tell which of two far-apart steps came first. Parent: [3.3.3.4](../README.md).

**Dec 25, 2026. Proved, in Lean, for every dial in one argument.** Take any pull that keeps its own zero, and let a clock use it: the clock goes on as it went, and the pull is added. Use the same clock at two far-apart ends of a shared record. The record hides which end ticked first **exactly when the pull sends no signal**, and exactly when it is a straight line in steps.

![Three panels. Above, a far clock coasts from before to now to next in equal steps. In the middle, a straight pull keeps the three readings in line. Below, a bent pull leaves the middle one off the line, and that gap tells which end went first](figures/hm1_coasting_clock.png)

*The picture:* a clock that nothing pulls just coasts, one equal step after another. Lay a ruler across the three readings of the pull at *before*, *now* and *next*. If the pull is straight they line up. If it bends, the middle one falls off, and the record gives away the order.

![Two rulers. On dial zero the values 0, 1, 2, 3 are evenly spaced. On dial one the values 0, 1, 3, 7 spread out. Dotted lines join the values with the same count of steps](figures/hm2_same_steps_two_dials.png)

*And on another dial:* the values along one step spread out, but the count of steps does not. A clock that coasts takes equal steps on every dial. So the ruler of the first picture is laid along the count, and one proof does for all dials.

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_21__HiddenOrderGivesThePull.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_21__HiddenOrderGivesThePull.lean), with worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_21__HiddenOrderGivesThePull.lean). Checked besides by a script ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds).

## The statement in full

**Given** values counted in steps (`OwnZeroTick.StepCoords`, the setting of 2.11): a set with a composition ∘, a zero e, an undo ⊖, and a count that turns ∘ into adding. On any dial, take a step that can be undone. The values it leads to, forward and back, each kept with its count of steps, are such a set (`OwnZeroTick.valuesWithCountsOnDial`). Where the values never repeat, these are the values themselves. Where they do, as for the step 1 on dial −2, only the count tells them apart.

**Given** any pull P(x, l, r) on them that keeps its own zero (axiom 2b): P(c ∘ x, c ∘ l, c ∘ r) = P(x, l, r).

**Its tick** (`tick`) writes the clock's next value: now ∘ (now ∘ ⊖before) ∘ P(now, left, right). At dial zero that is 2·now − before + P.

**Then these are the same:**
1. **the order is hidden** (`HidesItsOrder`): on every table with a value for each thing read here and each thing read there, the tick here and then there writes the same value as the tick there and then here;
2. **no signal** (`OwnZeroTick.PairNoSignal`), the condition 2.11 rested on until Dec 29, 2026 (`tick_hides_order_if_and_only_if_pull_has_no_signal`), with its totals counted in steps, as 2.11 has them. In the dial's own values a pull can signal off dial zero (`OwnZeroTick.dialMeet_noSignal_iff`);
3. **the straight line**: P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r), with t built by ∘, ⊖ and e alone, 2.11's conclusion (`tick_hides_order_if_and_only_if_pull_built_from_gaps`). At dial zero: P(x, l, r) = q + n·(l − x) + m·(r − x).

**Own motion is not a condition on the pull.** A step keeps its own zero and its own motion (axioms 2b and 2c) exactly when it is the tick of a pull with its own zero (`step_keeps_zero_and_motion_if_and_only_if_tick_of_pull`).

## Which pulls the hidden order covers, and which it doesn't

It depends on what the pull is written into. All of these are for pulls with their own zero.

| The step used at both ends | What a hidden order says | What slips through |
|---|---|---|
| **the tick:** go on as before, and add the pull | exactly the pulls that send no signal, on every dial | nothing |
| **the bare pull,** with no clock | no signal, if the pull tells gaps apart on one side: different gaps there, the other side level, give different pulls (`pull_alone_has_no_signal_when_order_hidden`). Every pull that sends no signal hides (`pull_alone_hides_order_when_no_signal`) | a pull that reads only odd or even (`hidesItsOrder_oddOrEven_and_not_pairNoSignal`). Written into a tick, it is caught (`not_hidesItsOrder_tick_oddOrEven`) |
| **a step that forgets** how the clock was moving | not enough by itself | "take the larger of my clock and my neighbour's" (`larger_clock_hides`). It doesn't keep its own motion, so it is no tick of a pull |
| **the bare pull against a far step that adds,** sizes only, at dial zero | exactly the lines with nothing left at rest (`hidden_order_gives_line`) | nothing |

So 2.11's pulls are all covered, for any clock that goes on as it went and adds the pull. The last line is [3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md)'s theorem applied to a pull.

## How it was done

**1. The first try, and its weak spot.** The version with a far adding step came straight from 3.3.3.4.5. But where does the far adding come from? On [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) arrows add because of the tick, and the tick rests on 2.11. Using that here would go in a circle.

**2. So put nothing about adding in.** Let the far step be the *same unknown step*. With the bare pull as the step, one more condition was needed: that the pull can tell gaps apart.

**3. The whole tick needs no such condition.** A far clock whose neighbours are level coasts, from u through z to 2z − u, *whatever the pull is*. Coasting is the far adding, and it needs no pull.

**4. One table.** Here nothing has moved. Each neighbour here is tied to a far clock that coasts. Tick in both orders and compare (`coasting_gives_midpoints`):

Q(2z − u) + Q(u) = 2·Q(z), for the pull Q as a function of the two gaps, in steps.

*Shape:* the pull's middle is halfway between its ends, for every pair of ends. That is a straight line (`OwnZeroTick.midpoint_affine`, already proved).

**5. Every dial at once.** The first proof was at dial zero and seemed to ask for more than 2.11 does: own motion. Two changes closed both gaps. The table and the tick only ever compose, undo and count, so the count of steps can stand in for the numbers (`toSteps_tick`). And own motion turned out to say only that the pull is written into a clock that coasts.

## What each theory gives here, and what is put in

| | |
|---|---|
| **From relativity** | a step says the same thing wherever the zero sits and however the frame drifts; no order between far-apart steps |
| **From quantum theory** | one shared table for two ends |
| **Put in by hand** | the shared table; that a step reads its last two values and two neighbours; the same step at both ends |
| **What comes out** | the straight pull that syncs clocks, 2.11's conclusion, on every dial |

## What came of it

**A lead worth following? Yes.** The rule that far-apart steps hide their order was found on the quantum side, and the condition under 2.11 on the gravity side. For a clock's tick they turn out to be one condition. Either can be put in, and the other comes out.

**No circle.** The proof that a hidden order gives no signal uses the pull's own zero, the shared table and arithmetic. It never assumes no signalling or ensemble additivity, and doesn't use 2.11's conclusion. The step from no signal to the straight line is 2.11's own last step (`OwnZeroTick.pull_is_meeting_on`), which takes no signalling as its condition.

**What it could become**
- *2.11 resting on the hidden order instead of ensemble additivity.* For single values on the record nothing in the mathematics stands in the way now: the two are equivalent for the tick of every pull 2.11 speaks of. What it would take is the maintainer's word, since it changes what a core result rests on. No axiom page changes with this page. *Adopted Dec 29, 2026:* 2.11 rests on the hidden order now, by the shorter proof on [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md).
- *Clock readings that are averages.* Ensemble additivity speaks of averages over many runs; the table here holds single values. What it would take: a bridge from one to the other, or keeping the old reading for averages only. *The bridge is built* on [3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md) for a clock's tick, on one condition: the order has to be hidden on the averages themselves, taken over counts of steps. Hidden on single readings only, it leaves the averages free.
- *More than one kind of step on a dial.* Here, as in 2.11, all values come from one step. What it would take: the same table on every value of a dial that has an undo.

## Set down before the proof

A pull P(x, l, r) takes a cell and its two neighbours, whole numbers with a sign, and gives a whole number. It *keeps its own zero* when P(c + x, c + l, c + r) = P(x, l, r) (axiom 2b). On a joint table it acts on each far branch by itself (axiom 3a, read on records).

**Part A, with a far step that adds.** *Given* a pull that keeps its own zero, and a far step that turns two branches (u, v) into (u + v, u − v), where the sizes of the entries never show which was written first. *Then* P(x, l, r) = n·(l − x) + m·(r − x), with nothing left over at rest; and the other way round.

**Part B, with no far step put in.** *Given* a pull that keeps its own zero, and the **same** pull applied at the far end, where the record never shows which end went first. *Given also* that the pull feels one neighbour: two different gaps on that side, the other neighbour level with the cell, never give the same pull. *Then* P(x, l, r) = P(0, 0, 0) + n·(l − x) + m·(r − x); and every such line hides the order, whatever n and m are.

**Part C.** The pull of part B sends no signal through a pair in 2.11's own sense (`OwnZeroTick.PairNoSignal`). So 2.11's reading would follow from a hidden order.

*Pass:* A and B in Lean, one argument each with no cases on the numbers, no choice, no real numbers; the file does not use 2.11 or anything proved from it to get A or B; about 100 lines.
*Miss:* a pull that meets B's conditions and isn't a straight line; a proof of B that needs adding far away; A or B leaning on 2.11, which would be a circle.

| | |
|---|---|
| **From relativity** | that far-apart steps have no order, and that a point reads against its own zero |
| **From quantum theory** | a joint table of signed arrows |
| **Put in by hand** | the joint table, "each branch by itself"; for A, one adding step far away; for B, that the pull feels a neighbour |

**Said beforehand.** The physics of part A is known: rules that don't add can signal once things are tied (Gisin 1990; Polchinski 1991 on the price of keeping the signals out). The equation behind part B is known too: an operation that trades places with itself is called medial or bisymmetric (Aczél 1946), and with cancelling it is a straight line over a commutative group (Toyoda 1941). A trial of every own-zero pull on the numbers 0, 1, 2, all 19,683, was run before this was written: 45 hide the order from themselves, 24 of those feel a neighbour, and all 24 are straight lines. The other 21 say that "feels a neighbour" is needed or that something else must do its job. No axiom page changes with this page.

## How the bars came out

- **Part A: a pass,** as set down.
- **Part B: a pass,** as set down, for all whole numbers. In the first round the page's main theorem was a second, different statement, found on the way: the whole tick as the step, own motion as a given, and no "feels one neighbour". Neither gave the other. The second round, below, took own motion off the givens.
- **Part C: a pass for the whole tick,** which is where it is used. For the pull of part B it follows the same way from the straight line, and isn't written out.
- The Lean file is longer than the hundred lines guessed, since it holds both statements and an example for each condition.
- The proof needs no adding far away, and nothing that rests on 2.11's reading.

Two checks missed first and were put right. The one for part A had left out the difference branch, and counting by threes that lets a constant through (11 rules hid, not 9). The other was a wrong guess: that any step without its own motion would let bent rules through. Counting by threes it lets none through. Whole numbers do, and "take the larger clock" is the example.

Parts B and C are now cases of the second round's theorems, below.

## Set down before the second proof: every dial, and any pull

The first proof is on whole numbers at dial zero, and it is about a step with its own motion. Core result 2.11 is about any pull P with its own zero, on any values that can be counted in steps: a set with a composition ∘, a zero e, an undo ⊖, and a count s that turns ∘ into adding (`StepCoords`). The multiples of one step on any dial are such a set, once going back is possible.

**The tick of a pull.** For any such P, its *tick* writes: now, moved on by the last change, moved by the pull. In symbols, now ∘ (now ∘ ⊖before) ∘ P(now, left, right).

**Part D.** *Given* any pull with its own zero, on any values counted in steps. *Then* these are the same: (1) its tick hides the order from itself; (2) the pull sends no signal through a pair, in 2.11's own sense (`PairNoSignal`, and with it ensemble additivity, `LocalPairTick`); (3) the pull is its rest composed with a value built from the two gaps, 2.11's conclusion.

**Part E.** *Given* any step with its own zero and its own motion, on any values counted in steps. *Then* it is the tick of a pull with its own zero; and every such tick has both. So own motion is no extra condition on the pull. It says that the pull is written into a clock that coasts.

**Part F.** The bounds stay: the pull alone as the step needs to tell gaps apart (odd or even slips through), and a step that forgets how the clock was moving needs more than own zero (the larger clock slips through).

*Pass:* D, E and F in Lean, in one argument for all values counted in steps, never dial by dial; an example of such values on a dial other than zero; no choice, no real numbers; part D's (1) ⇔ (2) proved without 2.11's conclusion and without assuming ensemble additivity. The old theorems at dial zero go wherever the new ones contain them.
*Miss:* an own-zero pull whose tick hides the order and which signals, or the other way round; an argument that needs the dial's number; a set of values that 2.11 speaks of and this doesn't.

**Said beforehand.** The count s carries every dial to whole numbers, so the arithmetic is the first proof's. What is new is the setting, and that (1) and (2) are one condition. Nothing here says that nature's far-apart steps hide their order, and whether 2.11 should rest on that instead is not decided here.

## How the second bars came out

- **Part D: a pass,** all three, in one argument that never asks for the dial.
- **Part E: a pass,** and as an "exactly when".
- **Part F: a pass.** Both examples stand, and odd-or-even is now also shown to be caught by a tick.
- **What 2.11's setting needed.** It speaks of the multiples of one step on any dial, but a count that runs both ways needs the step to have an undo, and no example off dial zero had been written down. `valuesWithCountsOnDial` builds one for every dial and every step that can be undone: the values, each kept with its count. With whole numbers alone hardly any step can: on dial 1 the undo of 1 is minus a half.
- **What went.** The theorem at dial zero (`same_step_gives_line`), its two helpers and `same_step_sends_no_signal` are cases of the new ones, and so is the bare pull's `same_pull_gives_line`. They are gone, so each fact has one proof.

## Assumptions

- Values counted in steps, all from one step that can be undone, and a line of clocks with two neighbours each.
- There is one joint table to begin with, with a value for each thing read here (before, now, left, right) and each thing read there.
- For the tick, the two orders must write the same value, sign included. For the version with a far adding step, sizes are enough.
- The same pull is used at both ends, and the clock reads its last two values.
- That far-apart steps never show their order is proved for the log's own steps ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md)). As a demand on every tick it is a given here.
- The script's checks on numbers 0, 1 and 2, and on six dials, are trials and not proofs. The Lean theorems don't rest on them.

## Known vs new

| Piece | Status |
|---|---|
| Rules that don't add can let far-apart partners signal | known: Gisin 1990; Polchinski 1991 on the price of keeping the signals out |
| Operations that trade places with themselves are straight lines, given enough to cancel | known: Aczél 1946; Toyoda 1941 |
| Two ends with their own times need steps that trade places | known: Dirac 1932; Bloch 1934; for which many-time equations allow it, Petrat and Tumulka 2014 |
| Midpoints make a straight line | known: Jensen's equation |
| The powers of one step on a dial, forward and back, are the whole numbers over again | known: textbook, an infinite cyclic group when the values don't repeat |
| A clock's tick hides its order from itself exactly when its pull sends no signal, and exactly when the pull is a straight line in steps, on every dial, with coasting as the only adding | ours as a statement and a Lean proof. Three web searches on Dec 25, 2026 (many-time consistency with nonlinear steps; cellular automata that commute, with medial or bisymmetric rules; lattice updates with drift symmetry and no signalling) didn't turn it up; result lists were read, not every paper. Not new physics |

## Sources

- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein–Podolsky–Rosen paradox", Phys. Rev. Lett. 66 (1991) 397–400.
- J. Aczél, "The notion of mean values", Norske Vid. Selsk. Forh. 19 (1946) 83–86.
- K. Toyoda, "On axioms of linear functions", Proc. Imp. Acad. Tokyo 17 (1941) 221–227.
- P. A. M. Dirac, "Relativistic quantum mechanics", Proc. R. Soc. Lond. A 136 (1932) 453–464.
- F. Bloch, "Die physikalische Bedeutung mehrerer Zeiten in der Quantenelektrodynamik", Phys. Z. Sowjetunion 5 (1934) 301–315.
- S. Petrat, R. Tumulka, "Multi-time Schrödinger equations cannot contain interaction potentials", J. Math. Phys. 55 (2014) 032302, arXiv:1308.1065.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) hm1, hm2.
