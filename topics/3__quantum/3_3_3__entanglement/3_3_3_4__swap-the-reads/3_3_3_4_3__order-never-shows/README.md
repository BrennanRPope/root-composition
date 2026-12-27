**Tree [3.3.3.4.3-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# The order of far-apart events never shows, with quantum odds

**What this is.** The first test that relativity and quantum theory share, closed in Lean. Relativity gives an order of events and says that far-apart ones have none. Quantum theory gives the odds for an entangled pair. This page builds one log that has both. It follows
[3.3.3.4.2](../3_3_3_4_2__pairs-in-a-square/README.md), which proved the order half.

**Dec 25, 2026. One theorem holds both halves.** Take any "happened before", any finite number of entangled pairs, and any table of agreement shares given as fractions. There is a log with one fixed start in each run whose answers have exactly those odds, and every
legal write order gives the same table, even when earlier answers choose later settings.

At whole-number arrows as settings the shares are quantum theory's own, the squares of its amplitudes. One menu scores 478/169, past 2, and others come as close below the quantum limit as you like.

![Left: two rows of ten boxes, heads and tails; the first seven in each row are blue, marked "number below k: the ends agree". Right: a right triangle with legs 119 and 120 and hypotenuse 169, beside two almost equal bars, 239 and 239.002](figures/ns1_box_and_legs.png)

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_3__OrderNeverShows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_3__OrderNeverShows.lean). Checked besides, by a script that computes the quantum side on its own: 4 checks, exact
([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

`far_apart_order_never_shows`. **Given**

- `before`, any relation at all on the ends of the pairs. Nothing is asked of it, not even that it be an order;
- a finite list of pairs, each with two ends;
- a number n and, for each pair p and settings a and b, a whole number k p a b from 0 to n: the agreement share is k/n;
- a rule that gives each end its setting from the log so far, looking only at what happened before that end;

**there is** a log of pairs with that setting rule, and a list of (2n)^(number of pairs) starts, such that

- **(a)** for every order that writes each end once and every list v of answers, the number of starts that give the answers v is the product, over the pairs, of k p a b if v's two answers agree and n − k p a b if they don't, where a and b are the settings that those answers
  lead to; and
- **(b)** any two legal write orders give the same whole table: every yes-or-no question about the finished record gets the same number of starts.

One pair at a time, when its two settings are fixed: each equal pair of answers has the part k/2n and each unequal one (n − k)/2n (`each_pair_table`), so each end is even (`each_end_even`), whatever the other pairs are wired to.

## How it was done

**1. Build the log.** Each pair gets a coin and a number below n. The end written first takes the coin, or the coin's opposite when it is the pair's second end. The end written after it looks at that answer and at both settings, and agrees when the number is below k. *Shape:* the left picture, a box of 2n starts with k columns marked. One count does for every
share: k boxes in a row, or the n − k left over.

**2. Fix the answers first.** With wires, a setting depends on earlier answers, so the pairs seem tangled. They come apart once the finished answers are held fixed: these settle every setting, and what is left asks each pair about its own coin and number only
(`answers_pair_by_pair`). *Equation:* count(v) = ∏ₚ countₚ(v). *Shape:* a box with one side for each pair.

**3. Bring in the order.** 3.3.3.4.2 proved that no table shows the write order when each pair's coin is even. Here the evenness is no longer assumed: turning one coin over sends the list of starts to itself (`starts_even`).

**4. Put quantum theory in.** A setting is an arrow with whole-number parts, u or v. The tied pair's amplitude for "both yes" is u · v, and for "yes, no" it is u × v up to sign. Their squares fill the box: (u · v)² + (u × v)² = |u|²|v|² (`squares_fill`). So with a box sized to fit a finite
menu of arrows, the count of starts *is* the square of the amplitude (`quantum_share`), and the log's whole table is quantum theory's (`quantum_odds_and_no_order`). *Shape:* the two squares are the legs of a right triangle.

**5. Score it.** One side reads along (1, 0) or (1, 1), the other along (12, 5) or (12, −5). The triangle behind (12, 5) has legs 119 and 120 and hypotenuse 169, and the score is twice both legs over the hypotenuse, 478/169 (`score_past_two`). What is missing to the limit is
8 − s² = 4 (difference of the legs)² / h². Triangles with legs one apart come as large as you like, so the scores close in on 2√2 from below (`score_near_the_limit`), and never reach it, since no fraction squares to 8.

## Not only flat space

A theorem about "any order" could still be tested on flat orders alone. So here is one that flat light cones in one direction of space can't give (`crossed_is_not_flat_in_one_direction`): three pairs, where each first end lies behind the *other two* pairs' second ends.

![Six events, three below and three above; grey arrows join each lower event to the two upper events that aren't straight above it; orange dashed ties join each lower event to the one above. In the second picture the third tie points down](figures/ns2_crossed.png)

*Why not:* with one direction of space an event is behind another when both of its light-ray coordinates are smaller or equal. Each pair's ends would have to be out of step in one of the two coordinates. Two of the three pairs share a coordinate, and going round them it would have
to keep growing.

On this order, with wires, the theorem gives one log with quantum theory's table for all three pairs, and the same table in two orders that send the third tie opposite ways (`on_the_crossed_order`). The script runs all 48 legal orders: one table, quantum theory's, though in 96% of the starts
some value differs between two of them (N1 to N3).

**The honest wording.** This order isn't proof of bent space: flat space with more directions can hold it. What the theorem says about bent spacetime is that it asks nothing of the order, so the order of events of any spacetime, bent or flat, is covered. It uses no other
part of general relativity.

## What each theory gives here, and what is put in

| | |
|---|---|
| **From relativity** | its order of events, and that far-apart events have none. Not how matter bends space, and no field equation |
| **From quantum theory** | the odds of a tied pair at any two settings |
| **Put in by hand** | the shares: the log is *told* k for each two settings. The even coin. A start nobody reads |
| **What the theorem adds** | that one fixed-start log can hold both at once, for any number of pairs, any order and any wiring |

| Step | Relativity | Quantum |
|---|---|---|
| One log, far-apart ends in either order | passes: one table for every legal order (Lean) | passes: exactly the squares of the amplitudes, for every whole-number menu (Lean) |

**A lead worth following? Yes.** Order is the first thing the two theories share. The next is on [3.3.3.4.4](../3_3_3_4_4__outside-the-future/README.md): a choice shows nowhere outside its future, though a far value must move with it. A later one is *count*: what two regions can share is limited by the number of paths (through time) that run between them.

## Set down before the proof

**The theorem.** For any "happened before", any finite number of pairs, and any table of agreement shares given as fractions, there is a log of pairs with one fixed start such that
(a) its table is exactly those shares, for every list of answers at once, with each end even; and
(b) every legal write order gives the same whole table, settings chosen by earlier values included.

*Pass:* one Lean theorem with (a) proved about a log that is built, not assumed; no real numbers, no choice; the general shares by one counting argument; (b) taken from `every_legal_order_same_table`.
*Miss:* (a) needs an assumption on the order, on the number of pairs or on the settings that relativity wouldn't grant; or (a) holds for one pair and fails when values choose settings.

**Three things that follow, or don't.**
1. *The angles.* *Pass:* settings given by whole-number vectors get exactly the square of quantum theory's amplitude. *Miss:* only some of the shares match.
2. *The score.* *Pass:* one menu of settings scores 478/169, past 2. *Bonus:* menus as close below the quantum limit as you like, the gap given as a fraction.
3. *Not an empty statement.* *Pass:* a "happened before" that flat light cones in one direction of space can't give, with two legal orders of a pair log on it that send a tie opposite ways. *Miss:* the theorem only ever meets flat orders in the examples; then the page has to say so.

**Put in by hand, whatever comes out:** the shares, the even coin, the start nobody reads. **Not claimed:** how matter bends space. What relativity gives here is its order of events.

## How the bars came out

The theorem and items 1 to 3 pass, the bonus included. One thing is weaker than hoped, and the section on flat space says so: the example order isn't flat in one direction of space, but it is no sign of bending.

## Assumptions

- Ties are pairs, each read once at each end. Three-way ties that aren't built from pairs aren't covered.
- "Happened before" enters only through the settings and the legal orders. Where it has loops there may be no legal order, and (b) then says nothing.
- The choice of write order doesn't look at the starts.
- Settings come from a finite menu. In the quantum version they are arrows with whole-number parts, so the odds are fractions; settings in between are reached only as limits.
- "Quantum theory's odds" means the square of the amplitude for the tied pair, taken from quantum theory and not derived here.

## Known vs new

| Piece | Status |
|---|---|
| The tied pair's odds, and the limit 2√2 | known quantum theory; the limit is in Lean on [3.3.3](../../README.md) |
| One bit sent along a pair, with an even shared coin, gives the pair's odds | known: Toner and Bacon 2003 |
| (u · v)² + (u × v)² = \|u\|²\|v\|², right triangles with legs one apart | known, old |
| Orders that one direction of space can't hold, the crossed one among them | known: partial orders of dimension three, Dushnik and Miller 1941 |
| One theorem for any order, any number of pairs, any fractional shares and any wiring, about one log that is built, without real numbers or choice | ours as a statement and a Lean proof; each part is a short step from known results |

## Sources

- B. F. Toner and D. Bacon, "Communication cost of simulating Bell correlations", Phys. Rev. Lett. 91 (2003) 187904.
- B. Dushnik and E. W. Miller, "Partially ordered sets", Amer. J. Math. 63 (1941) 600–610.

Both cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ns1, ns2.
