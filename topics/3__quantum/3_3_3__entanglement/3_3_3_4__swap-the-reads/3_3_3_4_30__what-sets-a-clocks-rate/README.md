# What sets how fast a clock turns?

**Tree [3.3.3.4.30-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3.3.4 Swap the reads

**What this is.** In quantum theory a hand that is left alone doesn't choose its own rate, while every clock of the clock net has one ([3.3.3.4.29](../3_3_3_4_29__clocks-with-an-across-part/README.md)). So what could set it? **How many paths run through its cell.** Let a cell pass on a little of its hand with a quarter turn. Then the sine of the gap moves what stands there from cell to cell, and if what stands there sets the turn, the clock net's own rule comes out in trials, with no number fitted. A hand can't do this alone: a rate worked out from its own square shows the order. A count written on the page can, and then the clock net is only the average of many paths. The count, and one turn for each two paths that run through one cell, are put in by hand. The moves, both answers about the order and the rate are proved in Lean, each under the conditions named below; that the clock net comes out is a trial. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through.)

![Three cells: a hand, what comes over from the neighbour with a quarter turn, and the new hand, as long as before, longer, or shorter](figures/wr1_what_moves.png)

*Picture:* with no gap the small orange arrow stands at a right angle to the black one, and the hand is as long as before. Lean the neighbour over, and the orange arrow points partly along the black one or partly back. How much it does is the sine of the gap.

## 1. The sine comes out

Two cells hold a hand each. A step writes a cell's next hand as so much of its own (*what stays*) and so much of the neighbour's (*what comes over*). Both weights are arrows, so a hand may be turned on the way. What stands in a cell is the square of its hand.

Ask for one thing only: **no gap, nothing moves.**

> **That asks for a quarter turn.** Nothing moves between equal hands, whatever the hands, exactly when what comes over is turned by a quarter turn against what stays (or one of the two is nought).
> (`nothing_moves_between_equal_hands_if_and_only_if_weights_at_right_angles`)

> **Then the sine does the moving.** What a cell gains is a strength times how far the neighbour's hand stands to the side of its own. For hands of one length that is the sine of the gap. To this comes a share of the difference in what stands in the two cells, which evens them out.
> (`amount_moved_equal_sine_and_spread_when_weights_at_right_angles`)

Both hold for every gap, not for small ones only. When both cells use the same weights, the right angle is also what the step needs to hold the total, a common size aside: what one cell gains, the other loses. So nobody wrote a sine into the step. It is what a quarter turn does to the length of a sum.

The path's tick of the last page goes by way of its across parts, so it isn't a step of this kind.

## 2. Who may set the rate

Now let what stands in the cell turn the hand. There are two ways to read *what stands there*.

| What sets the turn | The sine moves it | It sets the rate | Read from one page now | The order stays hidden |
|---|---|---|---|---|
| The hand's own square | yes | yes | yes | **no** |
| A count written on the page, put in by hand: how many paths run through here | yes, on average | yes | yes | **yes** |

> **A hand can't set its own rate.** Take a step on one cell that turns the hand by an amount worked out from the hand's own square. If its order is hidden from a far step that adds and subtracts pages, it turns every hand by one and the same turn. The square then sets nothing.
> (`turn_by_own_square_is_one_turn_for_all_when_order_hidden`)

*Why.* A step that adds is settled by what it does to two arrows of length one, one along and one up. Both have the same square, so both get the same turn. Every other hand is a sum of those two.

> **A count can.** Turn the hand on each page by an amount worked out from the count written on that page, any amounts at all. The order stays hidden from the same far step.
> (`turn_by_count_hides_order`)

The difference is where the number stands. A square is worked out from the hand, and a sum of two hands has another square. A count is part of the page's name, and adding pages doesn't change it.

![A newcomer meets nobody, one, two and three paths, and the hand goes on by none, one, two and three small turns](figures/wr2_who_is_there.png)

*Picture:* what makes the rate go by the count? One small turn for each two paths that run through one cell, put in by hand. A newcomer meets each one who is there. So the hand, which is the step from one page to the page with one more, goes on by as many turns as there are paths.

> **The clock counts who is there.** If each two paths in a cell add one fixed turn at each tick and nothing moves, the gap from a page with n paths to a page with n + 1 goes on by n turns a tick, for as long as you like.
> (`clock_goes_on_by_one_turn_for_each_time_path_in_cell`)

This is what no adding step could do for a clock on the last page: go on at a rate of its own. It doesn't clash with that result, which is about cells that show a hand and no count.

## 3. The clock net comes out

Put the halves together. The gap moves what stands there, by the sine. What stands there sets the turn. So the *turn* changes nearly by the sine at every tick, as in the clock net's rule. Its strength would then be twice what stays, times what comes over, times the turn that a full cell gives. This is by hand, and only nearly so: the hands don't stay equally long, there is the share that evens the cells out, and on a ring the pairs take the step one after another. The trials say how nearly.

![One clock of twelve against a hand whose own amount sets its rate, at three rates](figures/wr3_the_clock_net_comes_out.png)

*Picture:* hands whose own square sets the rate, against the clock net. If a full cell turns its hand by one radian a tick, the hand soon loses the clock. At ten it keeps close, and at a hundred the lines lie on each other. Seven starts, all within 0.7 of a radian, 300 ticks, nothing fitted (S4). The faster a full cell turns, the smaller the amounts that have to move, so the hands stay nearly equally long.

*Which way round?* What comes over is turned one way, and what stands there turns the hand one way. Turn one of them about, and the clocks push each other off instead of pulling together (S5). Nothing here says which it has to be. (Near no gap axiom 3c does, by hand: [3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md).)

![The average hand of 20, 80 and 800 paths against the clock net](figures/wr4_many_paths.png)

*Picture:* now with a count on the page, so that the order is hidden. The average count moves by the sine exactly, however wide the counts are spread (S6). But the average *hand* follows the clock net only for a while, and longer with more paths (S7). There the turn for each two paths is made smaller as paths are added, so that a full cell always turns by one radian a tick. With a fixed number of paths, a faster full cell doesn't help as it did above: 800 paths are off by 0.06 of a radian at one radian a tick, and by 0.91 at ten (S9). With one sharp count it has no direction at all (S8): a hand is what many counts side by side look like.

So this is how the clash of [3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md) could end. The clock net's own rule can't hide its order. A step on many paths can, and the clock net is how a crowd of paths looks from far off.

## 4. What it does for each side

- **For quantum theory:** a condition and an answer. A step between two cells that moves nothing without a gap has its quarter turn forced, and what it moves is then the sine and a spread, for a path alone and for one among many. And a hand can't set its own rate, while a count can.
- **For relativity:** a source for the clock net's rule, which the gravity pages take as given. Here it comes out in trials, with its strength worked out, for a hand's own square as full cells turn faster, and for a count as paths are added at one fixed rate of a full cell. The two were not taken together, and that isn't a proof. What is new here is the pull's shape, the sine, and its strength. *That* neighbouring clocks pull is given already, by axiom 3b. For a clock made of paths that alone gives some two paths a turn ([3.3.3.4.32](../3_3_3_4_32__each-path-adds-its-motion/README.md)). So the step on this page from the turn to a pull is a consistency check for 3b and not a second reason for it.

So no shared piece is offered. The page is listed as a link ([BOTH-SIDES](../../../../../docs/BOTH-SIDES.md)): the relativity half would need the clock net's rule, with a bound on the miss, as a theorem.

## 5. Against what was set down

**Partly, and closer than any page before.** The hand's own square passes three of the four and shows the order. The count passes all four, but the clock net comes out of it only on average and only near a limit. For the hand's own square the miss shrinks about ten times when a full cell turns ten times faster (S4). For the count it shrinks with more paths while the turn for each two is made smaller in step, so that a full cell goes on turning by one radian a tick (S7). With a fixed number of paths a faster full cell makes the average hand lose the clock net sooner, and fade more (S9), so the two limits have not been taken together. No strength was fitted. The three ways to miss that were named: the count is put in, the turn for each two paths is put in, and the agreement was looked at for 300 ticks and for 60, not for ever.

**What it could become**

- **The turn for each two paths, out of the axioms.** It is the main thing put in here. On the axioms' side a *meeting* of two values is the operation itself (core result 2.13 in [AXIOMS](../../../../../docs/AXIOMS.md)). If two paths in one cell meet by it, does that give one fixed turn for each pair, at each tick? If so, a clock's rate would be a count of meetings and nothing would be put in but the paths. (Tried on [3.3.3.4.31](../3_3_3_4_31__turn-for-each-two-paths/README.md): a meeting gives none, and one sentence about own motion would.)
- **The clock net as a theorem.** A bound on how far the hands can get from the clock net after so many ticks, in whole numbers. For a count it has to say how many paths a faster full cell needs. ([3.3.3.4.33](../3_3_3_4_33__paths-follow-clocks/README.md) has one for a count and one gap; it is loose for a clock that swings.)
- **Where more stands, ripples go faster.** The clock net's strength goes by how much stands in the cells, and the strength sets how fast a small ripple crosses it. A crowd that is thicker in one place would then bend ripples, as a curved space does. That much is known for fluids (Unruh 1981) and [5.3.1](../../../../5__fields/5_3_1__fluid-substrate/README.md) has it for a flow. It says how things move in a curved space and not what curves it.

## How it was found

The guess on the last page was that a cell's own square does both jobs, as in two superconductors with a thin gap. By hand, a plain mix moves the square even between equal hands. Asking for quiet there left only the quarter turn, and the sine was suddenly in the answer without having been in the question. Then the ring followed the clock net at the first try. Turning one sign about blew it apart, which is S5.

The hidden order nearly ended it. A turn by the hand's own square doesn't add, and two pages with a hand of one each are enough to see it (S3). What saved it was an old remark on 3.3.3.4.23: write the count on the page. The price is that the clock is then no longer one hand but a crowd's average, and for twenty paths that average is soon lost.

## Set down before any trial or proof

Two readings of "how much stands in a cell", tried in this order:

- **Its own square.** One path, one hand in each cell, and the amount is the square of the hand.
- **A whole count.** Many paths. A page says how many run through each cell, and a hand is written for each page.

Known before the start: two superconductors with a thin gap do this (Josephson 1962), and 3.3.3.4.23 noted that a step that passes one whole count over is straight on such pages. So the physics is not new. What is open here is which of the two readings keeps the hidden order, whether the sine is put in or comes out, and whether the clock net's rule comes out of it.

**Yes**, if one amount passes all four:

1. *The sine moves it.* What one cell loses its neighbour gains, exactly. With hands of equal length the change is the strength times the sine of the gap, exactly and not for small gaps only. The sine isn't written into the step.
2. *It sets the rate.* With nothing moving, a clock goes on turning at a rate that its cell's amount gives, and two cells with different amounts turn at different rates.
3. *It isn't the turn under another name.* The amount can be read from one page now, with no page before, and the turn follows from it.
4. *The order stays hidden* from a far step that adds weighted pages, and the total of the squares is held.

**Partly**, if an amount passes 1 to 3 and shows the order, or if it passes all four but only on average or only near some limit. Then say which, and how fast the misses shrink.

**No**, if in every step tried the sine moves nothing but the turn, or moving and setting the rate can't both hold.

**For relativity**: the clock net's own rule (the turn changes at each tick by a strength times the sines of the gaps) has to come out for the average hand, with its strength worked out from the step's numbers and not fitted. A miss is a strength that has to be fitted, or a gap to the clock net that doesn't shrink as more stands in the cells.

**For quantum theory**: a proved result about a path's or many paths' tick that wasn't on the pages before.

**Ways to miss that would be easy to hide:** the count is put in by hand; the turn that depends on the amount is put in by hand; the agreement holds for a few ticks only. Each has to be said where the result is stated.

## Known vs new

| Piece | Status |
|---|---|
| Two linked cells: the flow goes by the sine of the gap, and the amount sets the rate | known: Josephson 1962 |
| What moves is the sideways part of the two hands | known: the flow of a wave |
| A wave whose own square turns it, on a ring of cells | known: the discrete nonlinear Schrödinger equation. Many paths with a turn for each pair in a cell: the Bose–Hubbard model (Gersch and Knollman 1963); in two cells, Milburn, Corney, Wright and Walls 1997. For the wave's own square in two cells: Smerzi, Fantoni, Giovanazzi and Shenoy 1997 |
| Many paths' average hand follows the clocks' rule and then fades | known: rotors as the limit, and collapse of the phase; its fading and return were seen in cells cut off from each other by Greiner, Mandel, Hänsch and Bloch 2002 |
| A turn by the hand's own square can't be hidden from a far step | known in substance: nonlinear quantum theories can send signals (Gisin 1990). Ours: from a hidden order alone, over whole numbers, in a few lines |
| "Nothing moves without a gap" as the whole reason for the quarter turn, and so for the sine | known: with the same weights both ways it is the condition for holding the total, the quarter turn of a lossless mirror or beam splitter that treats both sides alike (Degiorgio 1980; Zeilinger 1981). Ours: said from equal hands alone, over whole numbers, in Lean |
| The clock net of this repo as the average of paths that count each other | ours as a reading |
| All the Lean, for finite numbers and without choice | ours |

## Assumptions

- Put in by hand: the count on the page (many paths that can run through one cell), one fixed turn for each two paths in a cell at each tick, and that nothing moves without a gap.
- The step between two cells is one that adds, with whole-number arrows as weights for the first and third results and any numbers that add and multiply in any order for the second. On a ring the pairs of neighbours take it one after another.
- "Yes, on average" for the count: in Lean it is said for one path whose hand is written on any finite number of pages (`total_amount_moved_equal_sine_and_spread_when_weights_at_right_angles`). That many paths each taking this step add up to the count's own rule is by hand, and S6 checks it.
- "A hand can't set its own rate" is about a step on one cell that only turns the hand. The far step adds and subtracts two pages, neither step comes before the other, and the reading shows sizes.
- For the rate: the fixed turn has length one, nothing moves, and the turn is seen in the gap between two pages whose counts are one apart.
- That the total of the squares is held isn't said again in Lean: a turn holds each page's square, and the exchange holds the total when its weights' table does (3.3.3.4.24).
- Checked and not proved: S4 to S9. S4 and S5 run a hand whose own square sets the rate, so they show the order. S6 to S9 run a count, in two cells. In S7 and S9 the turn for each two paths is chosen so that a full cell turns by the rate named. S8 shows a piece of arithmetic and could not have come out otherwise.
- In Lean the sine is a sideways part, and no angle is used.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_30__WhatSetsAClocksRate.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_30__WhatSetsAClocksRate.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_30__WhatSetsAClocksRate.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) wr1 to wr4.
