**Tree [3.3.3.4.6-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Any number of adding steps, one table

**What this is.** [3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md) showed that a step here and a far one hide their order exactly when they add. This short page takes that from two steps to any number of them: a whole row of far-apart paths sharing one table, each step a rule that adds. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean.** However the steps are shuffled, as long as causes still come before effects, the finished table is the same, signs and all.

![Four paths with seven numbered steps, drawn twice with different write orders, beside the one table of sixteen numbers that both give](figures/ma1_one_table.png)

This log has 350 legal write orders. All of them give the table on the right.

Lean, 107 lines, with no real numbers and no choice: [`Lean_3_3_3_4_6__AnyNumberOfSteps.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_6__AnyNumberOfSteps.lean). Checked besides, by a script that writes whole logs in every legal order: 4 checks
([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds).

## The statement in full

`any_legal_order_one_table`. **Given**

- any number of paths, each carrying one of finitely many entries, and one joint table T: a whole number for each way of choosing an entry on every path;
- any number of steps. Each sits on one path and applies a rule to it, on each branch by itself (a branch is a choice of entries on the other paths). Each rule **adds**: f(u + v) = f(u) + f(v). Different steps may have different rules;
- `before`, any relation that puts two different steps on the same path one way round or the other;

**then** any two legal write orders of the same steps give the same table, starting from any T.

## How it was done

**1. A rule that adds is a matrix.** Write an arrow as whole-number multiples of the unit arrows. By 3.3.3.4.5 a rule that adds carries such a mix along, so it is settled by what it does to the units (`adding_is_a_mix`).

**2. Two paths.** Seen from path A, a step on path B only mixes A's branches by a whole-number matrix. A rule on A that adds doesn't notice that (`adding_trades_places`, from 3.3.3.4.5). So the two steps trade places (`steps_on_two_time_paths_swap`). *Shape:* one works along the rows of the table, the other along its columns.

**3. The whole log.** Two unrelated steps next to each other in the log sit on different paths, so swapping them changes nothing. [3.3.3.4.1](../3_3_3_4_1__write-order/README.md)'s `legal_orders_agree` says that such swaps reach every legal order. *Shape:* a net of events hanging on parallel paths; any way of reading it upward ends in the same picture. The argument never counts the steps or the paths.

**Each condition is needed.** Make one step "times itself", and the order showed in 112 of 120 random logs (S2). Leave the steps of one path without an order, and it showed in 118 of 120 (S3).

## What was here already

- **Not on main.** `legal_orders_agree` takes "a swap changes nothing" as given. 3.3.3.4.2 proves that for a log of pairs, and [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md) proves order independence for growth. Neither has rules acting on a shared table.
- **It doesn't replace 3.3.3.4.5's two-event version.** That one allows arrows of any length, even endless, and a rule that changes the length. This one lists the entries, so that both steps can be rules. Both use the same two lemmas.

## What is put in by hand

**The joint table.** One number for each way of choosing an entry on every path is already the joint product's shape. Placing a step "on its own path" uses exactly that: that one path's entry can be changed while the others stay. So this page can't be used to earn the joint product, and claim C105 stays as it is.
*What it would take:* a log that starts from single paths and builds the shared table itself, meeting by meeting, with "on its own path" said of the log and not of a finished table.

| | |
|---|---|
| **From relativity** | which steps come before which. Steps on far-apart paths may have no order |
| **From quantum theory** | a shared table of signed numbers, and steps that add |
| **What comes out** | one table for the whole log, whatever the write order |

**A lead worth following? Yes, as a floor to stand on.** The next question can now be put to a whole log and not just one pair: if a step can be undone far away, does that force an even coin here? [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md) answers it for one pair. A second one: steps that touch two paths at once, the meetings that make ties. The same argument should cover them, with "different paths" read as "no path in common". That isn't done here.

## Set down before the proof

**Given** a finite list of entries, the same for every path, any number of paths, one joint table of whole numbers with one entry for each way of choosing an entry on every path, and any number of steps. Each step sits on one path and applies to it a rule that adds. "Happened before" is any relation that puts two different steps on the same path one way round or the other.

**Then** any two legal write orders of the same steps give the same table, signs included.

*Pass:* one Lean theorem about legal write orders of a log, one argument for any number of steps, by `legal_orders_agree`; adding is said of each step, and nothing is assumed of the finished table; no choice, no real numbers.
*Miss:* a proof by the number of steps or paths; a condition on the table; steps assumed to trade places.

**Said beforehand.** That adding steps on separate paths trade places is textbook. The joint table is put in by hand: one entry for each way of choosing an entry on every path is already the joint product's shape, so this can't be used to earn that product (claim C105).

## How the bars came out

A pass. Adding is said of each step, nothing is said of the table, and the proof is one argument.

## Assumptions

- Every path carries the same finite list of entries. A path with fewer can leave some at zero.
- Each step sits on one path. Meetings, which touch two, aren't covered.
- Whole numbers with a sign, as on 3.3.3.4.5.

## Known vs new

| Piece | Status |
|---|---|
| Linear steps on different factors of a joint table commute | known, textbook |
| Swaps of unrelated neighbours reach every legal order | known; in Lean on 3.3.3.4.1 |
| The two together for a log with any "happened before", from adding alone, in core Lean without choice | ours as a statement and a Lean proof; not new mathematics or physics |

## Files

[`steps.py`](steps.py) (writing a step), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ma1.
