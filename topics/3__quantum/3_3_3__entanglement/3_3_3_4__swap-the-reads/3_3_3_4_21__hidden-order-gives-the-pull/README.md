**Tree [3.3.3.4.21-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order gives the pull

**What this is.** Neighbouring clocks pull on each other, and core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) says the pull is a straight line: so much for each step of gap. That result leans on a named reading, *ensemble additivity*. This page gets the straight line from something the quantum pages already use: nobody can tell which of two far-apart steps came first. Parent: [3.3.3.4](../README.md).

**Dec 25, 2026. Proved, in Lean, in one argument.** Take any step that writes a clock's next value from its last two values and its neighbours, and that has no zero and no motion of its own to show. Use the same step at two far-apart ends of a shared record. The record hides which end went first **exactly when the pull is a straight line**.

![Three panels. Above, a far clock coasts from before to now to next in equal steps. In the middle, a straight pull keeps the three readings in line. Below, a bent pull leaves the middle one off the line, and that gap tells which end went first](figures/hm1_coasting_clock.png)

*The picture:* a clock that nothing pulls just coasts, one equal step after another. Lay a ruler across the three readings of the pull at *before*, *now* and *next*. If the pull is straight they line up. If it bends, the middle one falls off, and the record gives away the order.

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_21__HiddenOrderGivesThePull.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_21__HiddenOrderGivesThePull.lean). Checked besides by a script ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about a second).

## The statement in full

**Given** a step N(b, x, l, r), whole numbers in and out: the next value of a clock that read b before and x now, and whose neighbours read l and r now. It *keeps its own zero and motion* (axioms 2b and 2c, `KeepsZeroAndMotion`): move the zero by c and let the frame drift by v a tick, so that *before* moves by c − v, *now* by c and *next* by c + v, and the step says the same thing.

**Given** a joint table with a number for each thing read here and each thing read there.

**Then these two are the same** (`same_step_gives_line`):
1. on every table, the step here and then there writes the same number as the step there and then here;
2. N(b, x, l, r) = 2x − b + q + n·(l − x) + m·(r − x), for some rest q and strengths n and m.

`same_step_sends_no_signal`: such a pull sends no signal through a pair, in 2.11's own sense. So for these steps, on whole numbers at dial zero, the no-signal condition that 2.11 rests on follows from a hidden order. 2.11 itself is stated for every dial and for any pull, without own motion or a second-order step.

**With an adding step far away** (`hidden_order_gives_line`): take a pull that keeps its own zero (axiom 2b), and let the far step turn two branches (u, v) into (u + v, u − v), and look only at sizes. Then the order is hidden exactly when P(x, l, r) = n·(l − x) + m·(r − x), with nothing left at rest. This is [3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md)'s theorem applied to a pull.

**With the pull alone as the step** (`same_pull_gives_line`): take a pull that keeps its own zero and *feels one neighbour*: two different gaps on that side, the other neighbour level with the cell, never give the same pull. If the same pull at both ends hides which went first, it is a rest plus a straight line in the two gaps. And every such line hides, whether or not it feels a neighbour.

## How it was done

**1. The first try, and its weak spot.** The version with a far adding step came straight from 3.3.3.4.5. But where does the far adding come from? On [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) arrows add because of the tick, and the tick rests on 2.11. Using that here would go in a circle.

**2. So put nothing about adding in.** Let the far step be the *same unknown step*. With the pull alone as the step, one more condition was needed: that the pull can tell gaps apart. Without it a rule that reads only odd or even slips through (`odd_or_even_hides`).

**3. The whole tick needs no such condition.** It is a different step, and it asks for own motion instead. A step that keeps its own zero and motion can only be 2x − b plus a pull (`zero_and_motion_leave_a_pull`). So a far clock whose neighbours are level coasts, from u through z to 2z − u, *whatever the pull is*. Coasting is the far adding, and it needs no pull.

**4. One table.** Here nothing has moved. Each neighbour here is tied to a far clock that coasts. Write both orders and compare (`coasting_gives_midpoints`):

Q(2z − u) + Q(u) = 2·Q(z), for the pull Q as a function of the two gaps.

*Shape:* the pull's middle is halfway between its ends, for every pair of ends. That is a straight line (`OwnZeroTick.midpoint_affine`, already proved).

## What each condition is for

- **Own motion.** Without it a bent rule hides. "Take the larger of my clock and my neighbour's" keeps its own zero and hides the order, and is bent (`larger_clock_hides`). It forgets how the clock was moving, so it can't coast.
- **Bent pulls show.** The cube of the gap, the product of the two gaps, its size, and odd or even all give the order away on a table where the far clock only coasts (checked).
- **The other way round.** Every straight line hides, whatever its rest and its two strengths. So nothing here picks the strengths, or says that the pull is toward and not away.

## What each theory gives here, and what is put in

| | |
|---|---|
| **From relativity** | no zero and no motion of its own to show; no order between far-apart steps |
| **From quantum theory** | one shared table for two ends, with entries that carry a sign |
| **Put in by hand** | the shared table; that the step reads its last two values and two neighbours; the same step at both ends |
| **What comes out** | the straight pull that syncs clocks, which core result 2.11 states, here at dial zero |

## What came of it

**A lead worth following? Yes.** The rule that far-apart steps hide their order was found on the quantum side. Here, on whole numbers, it fixes the form of the pull that the gravity side uses to sync clocks. One statement now does a job for both.

**The circle is not there.** The proof uses axioms 2b and 2c, the shared table and the hidden order. From 2.11's file it takes a definition and two facts about whole numbers, none of which lean on ensemble additivity.

**What it could become**
- *2.11 resting on the hidden order instead of ensemble additivity.* What it would take: the maintainer's word, since it changes what a core result rests on. It would trade a reading for the demand that a record never shows the order of far-apart steps, for every step and not only for the log's own. No axiom page changes with this page.
- *Clock readings that are averages.* Ensemble additivity speaks of averages over many runs; this page speaks of the numbers on the record. What it would take: a bridge from one to the other, or keeping the old reading for averages only.
- *Every dial, and every pull.* 2.11 is stated for every dial, counted in steps; this page is at dial zero. What it would take: the same table in the dial's steps. It is also stated for a pull by itself, while the main theorem here is about the whole tick.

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

**Said beforehand.** The physics of part A is known: rules that don't add would signal (Gisin 1990, Polchinski 1991). The equation behind part B is known too: an operation that trades places with itself is called medial or bisymmetric (Aczél 1946), and with cancelling it is a straight line over a commutative group (Toyoda 1941). A trial of every own-zero pull on the numbers 0, 1, 2, all 19,683, was run before this was written: 45 hide the order from themselves, 24 of those feel a neighbour, and all 24 are straight lines. The other 21 say that "feels a neighbour" is needed or that something else must do its job. No axiom page changes with this page.

## How the bars came out

- **Part A: a pass,** as set down.
- **Part B: a pass,** as set down, for all whole numbers (`same_pull_gives_line`). The page's main theorem is a second, different statement, found on the way: the whole tick as the step, own motion as a given, and no "feels one neighbour". Neither gives the other.
- **Part C: a pass for the whole tick** (`same_step_sends_no_signal`), which is where it is used. For the pull of part B it follows the same way from the straight line, and isn't written out.
- The Lean file is longer than the hundred lines guessed, since it holds both statements and an example for each condition.
- The proof needs no adding far away, and nothing that rests on 2.11's reading.

Two checks missed first and were put right. The one for part A had left out the difference branch, and counting by threes that lets a constant through (11 rules hid, not 9). The other was a wrong guess: that any step without its own motion would let bent rules through. Counting by threes it lets none through. Whole numbers do, and "take the larger clock" is the example.

## Set down before the second proof: every dial, and any pull

The first proof is on whole numbers at dial zero, and it is about a step with its own motion. Core result 2.11 is about any pull P with its own zero, on any values that can be counted in steps: a set with a composition ∘, a zero e, an undo ⊖, and a count s that turns ∘ into adding (`StepCoords`). The multiples of one step on any dial are such a set, once going back is possible.

**The tick of a pull.** For any such P, its *tick* writes: now, moved on by the last change, moved by the pull. In symbols, now ∘ (now ∘ ⊖before) ∘ P(now, left, right).

**Part D.** *Given* any pull with its own zero, on any values counted in steps. *Then* these are the same: (1) its tick hides the order from itself; (2) the pull sends no signal through a pair, in 2.11's own sense (`PairNoSignal`, and with it ensemble additivity, `LocalPairTick`); (3) the pull is its rest composed with a value built from the two gaps, 2.11's conclusion.

**Part E.** *Given* any step with its own zero and its own motion, on any values counted in steps. *Then* it is the tick of a pull with its own zero; and every such tick has both. So own motion is no extra condition on the pull. It says that the pull is written into a clock that coasts.

**Part F.** The bounds stay: the pull alone as the step needs "feels one neighbour" (odd or even slips through), and a step that forgets how the clock was moving needs more than own zero (the larger clock slips through).

*Pass:* D, E and F in Lean, in one argument for all values counted in steps, never dial by dial; an example of such values on a dial other than zero; no choice, no real numbers; part D's (1) ⇔ (2) proved without 2.11's conclusion and without assuming ensemble additivity. The old theorems at dial zero go wherever the new ones contain them.
*Miss:* an own-zero pull whose tick hides the order and which signals, or the other way round; an argument that needs the dial's number; a set of values that 2.11 speaks of and this doesn't.

**Said beforehand.** The count s carries every dial to whole numbers, so the arithmetic is the first proof's. What is new is the setting, and that (1) and (2) are one condition. Nothing here says that nature's far-apart steps hide their order, and whether 2.11 should rest on that instead is not decided here.

## Assumptions

- Whole numbers with a sign, at dial zero, and a line of clocks with two neighbours each.
- The main theorem asks for a step that reads the cell's last two values and keeps its own motion as well as its own zero. 2.11 asks only for own zero.
- There is one joint table to begin with, with a number for each thing read here (before, now, left, right) and each thing read there.
- For the main theorem the two orders must write the same number, sign included. For the version with a far adding step, sizes are enough.
- That far-apart steps never show their order is proved for the log's own steps ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md)). As a demand on every step it is a given here.
- The strengths are the same at both ends.

## Known vs new

| Piece | Status |
|---|---|
| Rules that don't add would let far-apart partners signal | known: Gisin 1990; Polchinski 1991 |
| Operations that trade places with themselves are straight lines, given enough to cancel | known: Aczél 1946; Toyoda 1941 |
| Two ends with their own times need steps that trade places | known: Dirac 1932; Bloch 1934; for which many-time equations allow it, Petrat and Tumulka 2014 |
| Midpoints make a straight line | known: Jensen's equation |
| A second-order step with no zero and no motion of its own hides its order from itself exactly when its pull is a straight line, with coasting as the only adding | ours as a statement and a Lean proof. Three web searches on Dec 25, 2026 (many-time consistency with nonlinear steps; cellular automata that commute, with medial or bisymmetric rules; lattice updates with drift symmetry and no signalling) didn't turn it up; result lists were read, not every paper. Not new physics |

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

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) hm1.
