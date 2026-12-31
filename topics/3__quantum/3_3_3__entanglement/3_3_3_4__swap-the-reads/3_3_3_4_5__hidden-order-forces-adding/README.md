**Tree [3.3.3.4.5-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order forces adding

**What this is.** The third piece that relativity and quantum theory share. The first two ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md), [3.3.3.4.4](../3_3_3_4_4__outside-the-future/README.md)) are about what is read at the ends of a pair. This one is about what may be *done* there: if nobody can ever tell which
of two far-apart steps was written first, the step must treat a sum as the sum of its parts.

**Core result 2.16 since Dec 29, 2026** ([AXIOMS](../../../../../docs/AXIOMS.md)), on three named readings: *a hidden order*; *a far step that adds*, which is put in by hand; and *any two pages can share a table*, which is proved for pages of two whole numbers each and put in by hand for longer ones. Since Dec 31, 2026 the far step may be any true mix of two pages, not only the sum and the difference this page works with: that is on [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md#any-true-mix-will-do).

**Dec 25, 2026. Proved, in Lean, for any rule at all.** Two pages of whole numbers are shared by two far-apart writers. Far away, the pages are replaced by their sum and their difference. Here, a rule is applied to each page by itself. An inspector sees only sizes, never signs. If the inspector can never tell which writer went first, the rule adds.

![Two pages, 1 and 2, written on in both orders. Doubling gives the sizes 6 and 2 either way. Times itself gives 9 and 1 one way and 5 and 3 the other](figures/hf1_two_orders.png)

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_5__HiddenOrderForcesAdding.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_5__HiddenOrderForcesAdding.lean). Checked besides by a script that tries rules one by one: 5 checks, whole numbers only
([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about a second).

## The statement in full

`hidden_order_forces_adding`. **Given**

- arrows, which are lists of whole numbers with any number of entries, and **any** rule f that turns an arrow into an arrow, with as many entries as it likes;
- a joint table: one arrow on each of two far branches, u and v;
- two events, neither before the other. The one here applies f to each branch by itself. The one far away turns (u, v) into (u + v, u − v);
- a reading of each number that hides no more than its sign: two numbers read alike only if their squares are equal. Squares are one such reading, sizes another.

**Then these three are the same thing:**

1. **the order is hidden:** any two legal write orders of the two events give the same readings, on both branches and every entry together, for every table;
2. **the rule adds:** f(u + v) = f(u) + f(v) for all u and v;
3. **the rule trades places with everything far away:** applying f and then any whole-number matrix to the branches gives exactly what the matrix and then f give, for any number of branches, signs included.

So a rule that passes one small test, two branches and sizes only, passes every test of this kind.

## How it was done

**1. Write the two events both ways.** A log of the two events runs over the table (`run`). Comparing the two orders on the first branch gives one fact for every pair of arrows: f(u + v) has the *size* of f(u) + f(v), entry by entry (`same_size_of_sum`). *Shape:* the left and right pictures above, read off at the ends of the arrows.

**2. From sizes to signs, in one line.** Write a = f(u), b = f(v), c = f(u + v). The fact holds for any two arrows, so use it three times: on u and v, on u + v and −v, on u + v and −u. The last two say (c − b)² = a² and (c − a)² = b². *Equation:*

(c − a − b)² = [(c − a)² − b²] + [(c − b)² − a²] − [c² − (a + b)²] = 0.

*Shape:* u, v and u + v are the sides of a triangle, and each corner gives one bracket (`size_of_a_sum_forces_the_sum`). No cases, and no condition on f.

![Three panels: two arrows and their sum as the diagonal of a parallelogram; a rule that adds carries it to another parallelogram; a rule that doesn't sends the sum past the far corner](figures/hf2_parallelograms.png)

**3. From two branches to any matrix.** A rule that adds carries whole-number multiples along, and so every whole-number mix of arrows, by counting up along the list of branches (`adding_trades_places`).

**4. Back to the log.** The far step of part 1 is one of those matrices. Two unrelated neighbours in the log can then be swapped, and [3.3.3.4.1](../3_3_3_4_1__write-order/README.md)'s `legal_orders_agree` says that no legal order shows (`trading_places_hides`). That closes the circle.

## What each condition is for

- **A hidden order.** If the order may show, "times itself" is a fine rule. With the order hidden it fails (`times_itself_shows`, A3).
- **A far step that adds.** If far steps only move branches about, every rule hides (`any_rule_hides_from_moved_branches`). So adding far away is what forces adding here. Any true mix does it, read with signs ([3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md#any-true-mix-will-do)).
- **A reading that sees sizes.** If it told only zero from not zero, the cube would hide too (A4).
- **Sizes, not shares.** *A bound to keep:* if the inspector sees only each size's share of the total, the rule "the rest on dividing by three, read as 0, 1 or −1" slips past two branches without adding. Two more branches catch it (A5, by script).

## How it meets the operation

The operation on dial k is a ∘ₖ b = a + b + k·ab. **At dial zero it is adding,** entry by entry. So part 2 can be read as: a hidden order allows here exactly the rules that carry the operation at dial zero to itself (`adds_iff_carries_dial_zero`). Among straight lines y = mx + b, those are the ones with intercept b = 0: a stretch hides, a shift shows
(`line_adds_iff`). That is a rewording, not a derivation: the far step puts dial zero in by hand, and nothing here says what a far step on another dial would force.

## What each theory gives here, and what is put in

| | |
|---|---|
| **From relativity** | that two far-apart events have no order. Nothing about bending |
| **From quantum theory** | a shared table of signed arrows whose branches can be added far away, and readings that don't see the sign |
| **Put in by hand** | signed whole-number arrows; that any two pages can share a table, for pages longer than two whole numbers; "each branch by itself"; one adding step far away |
| **What comes out** | that every step here adds, and then trades places with every far step |

| Step | Relativity | Quantum |
|---|---|---|
| A rule here, a sum and difference far away | passes only if the rule adds (Lean) | the steps of quantum theory add, so they pass (Lean, for whole-number arrows) |

**The honest wording.** The physics is known: a quantum theory whose steps don't add can let far-apart people signal, and keeping the signals out has a price. The first two pieces don't rest on this one, because they hold no rules on arrows. What this one explains is *which* steps may trade places without a trace. It gives no odds yet.

It is close to two results already here. `OwnZeroTick.noSignal_iff` ([4.4.29.32.1.4](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md)) says that a pull on one number sends no signal exactly when it is a straight line; it compares totals, where
this page sees only sizes, at both ends. `ProductForced.additive_of_units` ([3.3.3.3](../../3_3_3_3__product-forced/README.md)) gets adding from the operation plus halving.

**It doesn't close claim C105,** which names linearity as the unproven piece under the joint product. Here the joint table is given, and in the repo the joint product leans on adding, so using this page there could be a circle. *What it would take:* a joint table built without the product.

**A lead worth following? Yes.** It gives a reason why steps add, where before that was assumed. Any number of adding steps on separate paths (through time), in any legal order, give one table: that is on [3.3.3.4.6](../3_3_3_4_6__any-number-of-steps/README.md). A step that can be undone far away forces an even coin here: that is on [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md). For the pull that syncs clocks, the far adding isn't needed: a far clock that coasts does it ([3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md)). Next: the squares themselves, and [any table from one meeting](#future-work).

## Set down before the proof

**Given** arrows, which are lists of whole numbers; any rule f that turns an arrow into an arrow; a joint table with two far branches u and v; and two events, neither before the other. The near event applies f to each branch by itself. The far event turns (u, v) into (u + v, u − v). A reading of each number hides no more than its sign.

**Then these are the same thing.**
1. Both write orders of the two events give the same readings, both ends together, on every table.
2. f(u + v) = f(u) + f(v) for all u and v.
3. f trades places with every far whole-number matrix, for any number of branches, arrow for arrow.

*Pass:* one Lean theorem with all three; part 1 stated as two write orders of two unrelated events in a log; one argument, with no cases on the arrows, no real numbers, no choice; about 150 lines.
*Miss:* a rule that doesn't add and still hides on every table; a proof that needs adding, or squares, as a hypothesis; part 1 written as an equation about f.

**Said beforehand.** That a rule which doesn't add can show the order is known physics once things are tied (Gisin 1990; Polchinski 1991 on the price of keeping the signals out), and the equation behind it is known mathematics (Fischer and Muszély 1967). The first two pieces don't rest on this one: they hold no rules on arrows. Put in by hand: signed arrows, the joint table, "each branch by itself", and
one adding step far away. This doesn't close claim C105, since the joint product in the repo leans on adding itself.

## How the bars came out

All three parts are in one theorem, for any rule and any number of entries, with part 1 as two write orders of two events in a log. Nothing assumes adding or squares. The proof came out at about the length the bar set. The rest of the file says what each condition is for, and what the result says for the operation.

## Assumptions

- Numbers are whole numbers with a sign. Fractions come along when the bottom numbers are fixed beforehand, by counting in those units; limits don't.
- "Each branch by itself" is a real assumption: the rule here doesn't look at the other branch, and there is a joint table to begin with.
- **Any two pages can share a table.** The proof tries the rule on every two arrows u and v, as the two pages of one table. For arrows of two whole numbers each, one meeting makes every such table (`SharedTimePath.every_tie_from_one_meeting`, [3.3.3.4.10](../3_3_3_4_10__shared-path/README.md)). For longer ones, such as pages of two or more complex arrows, nothing here makes them, so it is put in by hand.
- The inspector may compare every entry on every branch, at both ends together. Someone at one end alone sees less, and a rule could then hide more easily.
- One far step, the sum and difference, is available. It is quantum theory's plainest one-cell step without its fixed scale. Core result 2.16 asks for less: any true mix.

## Future work

**Does one meeting make every table?** If so, *any two pages can share a table* would no longer have to be put in by hand. *Worked by hand, not proved, and with no check on this page:* it may, up to a common scale. Add spare places until the number of cells divides by four. Write the total of the table's squares as four squares, put that block of four by four down the diagonal, and carry its first column to the table by a reflection. *What is missing:* a proof, and a reason why a rule would treat a scaled table like the table itself. *A bound to keep, known mathematics:* without spare places it can't always be done, at any scale. For six cells the total of the table's squares would have to be a sum of two squares, up to a square factor, and three times a square never is one.

## Known vs new

| Piece | Status |
|---|---|
| Steps that don't add can let entangled partners signal | known: Gisin 1990; Simon, Bužek and Gisin 2001; Polchinski 1991 on the price of keeping the signals out |
| If f(u + v) and f(u) + f(v) always have the same size, then f adds | known: Fischer and Muszély 1967 |
| Maps that add trade places with maps on the other factor | known, textbook |
| The three together for a log of two unrelated events, any rule on whole-number arrows, readings that hide at most a sign, in core Lean without choice | ours as a statement and a Lean proof; not new physics |

## Sources

- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein–Podolsky–Rosen paradox", Phys. Rev. Lett. 66 (1991) 397–400.
- C. Simon, V. Bužek and N. Gisin, "No-signaling condition and quantum dynamics", Phys. Rev. Lett. 87 (2001) 170405.
- P. Fischer and G. Muszély, "On some new generalizations of the functional equation of Cauchy", Canad. Math. Bull. 10 (1967) 197–205.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) hf1, hf2.
