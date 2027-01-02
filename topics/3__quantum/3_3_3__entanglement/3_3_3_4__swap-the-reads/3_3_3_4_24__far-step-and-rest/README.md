**Tree [3.3.3.4.24-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# One result under the pull and under steps on arrows

**What this is.** Core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) says how neighbouring clocks pull on each other. Core result 2.16 says how a step on arrows adds. This page proves a short result that sits under both. **Adopted Dec 29, 2026, as two core results:** 2.11 rests on the named reading *a hidden order* since then, and 2.16 is new, on the same reading and on two more that are put in by hand: *a far step that adds*, and, for longer pages, *any two pages can share a table*. The page first proposed one result with two halves; [why it became two](#what-was-adopted-and-why-as-two) is below. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

## The picture

Something happens here, and something happens far away. Nobody can tell which came first. That alone says a lot about what can happen here.

![Three panels. A far clock coasts: next is two parts now less one part before, which makes one whole, so a rest may stay. Two far pages are added: one part of each makes two, so a rest would show twice. Below, the one result under both: the rule here is a rest plus fixed shares, and the rest needs parts that make one whole](figures/fr1_one_result_two_halves.png)

*Say the far step mixes some pages of a shared table, so much of each.* If the order is hidden, the rule here can only do two things: take **fixed shares** of what it reads, and add a **rest**, the same amount every time. The shares never depend on the far step. The rest does: it stays only if the far step's parts make one whole. A clock that coasts does that. Adding two arrows doesn't.

That is why a clock facing a coasting clock can carry a rest, and an arrow can't when it faces a far step that adds two pages, or a far mirror.

**Are they really two halves?** Of the rule, yes: the far parts make one whole or they don't, there is no third case, and that alone settles whether a rest may stay. Clocks and arrows are one example of each, and other far steps could join either side. Whether a clock and an arrow are one thing seen two ways is another matter: [3.3.3.4.25](../3_3_3_4_25__gaps-carry-arrows/README.md) finds that on a line they are, with two readings put in and not adopted, and that a far look is what tells the two halves apart.

## What changed on Dec 29, 2026

| | 2.11 until then | The one result, and its two uses |
|---|---|---|
| **In plain words** | A pull that keeps each clock's own zero, and adds up member by member, is the clock's rest plus so much for each neighbour's gap. | A rule whose order is hidden from a far step that mixes at least two pages is a rest plus fixed shares, and the rest stays only where the far parts make one whole. |
| **The one statement** | For a pull P with own zero (2b) and ensemble additivity: P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r), t built by ∘, ⊖ and e. | Let a far step add up pages of a shared table with whole-number weights, at least two of them not nought. A rule f here trades places with it exactly when f(w) = f(0) + Σ shareᵢ·wᵢ and (total weight − 1)·f(0) = 0. |
| **Readings half: 2.11 now** | the statement itself | A step that keeps its own zero and motion (2b, 2c) hides its order from itself, at two ends of a shared table, exactly when it goes on as it went and adds P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r). On every dial. |
| **Arrows half: 2.16** | not there | A step that hides its order from a far step that adds up two pages, so much of each, neither amount nought and the two not one whole together, is a table of fixed shares with no rest. If it also keeps the total of the squares, its columns stand at right angles and are equally long. |
| **In Lean** | `OwnZeroTick.pull_is_meeting_local_on` | `trades_with_far_row_if_and_only_if_rest_and_shares`; `step_hides_order_if_and_only_if_tick_of_rest_and_gaps`; `order_hidden_from_true_mix_if_and_only_if_shares` |

**The pull keeps its form, word for word.** What changed is what it is drawn from, and that arrows have a core result of their own.

## What is assumed, before and after

| | 2.11 until Dec 29, 2026 | 2.11 now (readings half) | 2.16 (arrows half) |
|---|---|---|---|
| **Axioms** | own zero (2b) | own zero (2b), own motion (2c) | none of the numbered ones directly |
| **Named readings** | ensemble additivity: a tick adds up member by member | a hidden order: the same step at two far ends of one shared table never shows which went first | the same hidden order, and *a far step that adds*: two pages are added up, so much of each, neither amount nought and the two not one whole together, put in by hand (until Dec 31, 2026: their sum and their difference); and *any two pages can share a table*, put in by hand for pages longer than two whole numbers |

**For readings this is a trade, one for one.** Ensemble additivity went out and the hidden order came in. For the tick of a pull the two are the same condition ([3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md)), so nothing is had for free. What the trade buys: the hidden order is the premise that the arrows half needs anyway, so one reading serves both. What the log's births are proved to have ([4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md)) is less: one history in every order, whatever the pull.

**"A clock goes on as it went" is not a third assumption.** It comes out of own zero and own motion, which are axioms.

**What the trade gave up.** Ensemble additivity speaks of averages over many runs. The hidden order here speaks of single values on a record. [3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md) proves that bridge for a clock's tick, with one condition: the order has to be hidden on the averages themselves, since they are the numbers the pull acts on. The averages are taken over counts of steps. Hidden on single readings only, it leaves the averages free.

**Three readings hold up the arrows half, so what would it take to derive one?**
- *The far step that adds* needn't be put in as such. **Half a clock's tick has one in it** ([below](#any-true-mix-will-do)): if the far path takes the mirror inside its cell ([3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md)), where some stays and some is passed on, and the same is written in either order, then the shares are fixed and no rest is left (`shares_without_rest_when_trades_with_far_mirror`).
  **A whole tick alone looks like too little.** *This part is worked by hand and not proved here.* It is two mirrors, and with the growth divided out its parts seem to make one whole again, so a rest could stay. A far look closes that: with it, no far step that adds up weighted pages leaves a rest, at least two of the weights not nought (proved on [3.3.3.4.25](../3_3_3_4_25__gaps-carry-arrows/README.md)). *Picture:* a look wipes a page, and a rule that writes its rest on a wiped page would give the look away. That a path's whole tick is such a far step is [future work](#future-work).
- *Any two pages can share a table* is proved for pages of two whole numbers each. For longer ones, one meeting may do it up to a common scale; that is [future work on 3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md#future-work).
- *The hidden order.* The births of the growing log write one history in every order (4.4.38), which is less than the reading asks, and a log whose far-apart readings never show their order is built on [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md). Could the shared table of values come from such a log, so that axiom 3a gives the hidden order? [3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md) tried it. **Partly:** where each clock keeps its own readings, the log and the axioms do hide the order, but for any pull with its own zero, bent ones too. For a straight pull two far-apart clocks have to share a step. One shared step at a time is enough, if the order stays hidden with it at each of three places in turn: left, right and now here, each against before there. On a pull that is the same demand as ensemble additivity, so one thing is still assumed in the readings half, and the open question is where two clocks would get that step.

## Any true mix will do

Until Dec 31, 2026 the reading *a far step that adds* named one far step, the sum and the difference of two pages. The one result asks for less, and so does the reading now: **a true mix**, some of each page and not exactly one whole.

*Say the far step writes a·u + b·v.* With a and b not nought, the order is hidden only from a rest plus fixed shares, and (a + b − 1)·rest = 0. If a + b isn't one, the rest is nought. That is `order_hidden_from_true_mix_if_and_only_if_shares`. What else the far step writes is free: one such row is enough.

![Two grids of dots, each dot one choice of how much of page one and how much of page two. Until Dec 31, 2026 two dots were named, the sum and the difference. Since then every dot is allowed but those with one page only or exactly one whole; the coasting clock, 2 and −1, is one of those](figures/fr3_any_true_mix.png)

**Neither condition can be dropped.** With one page only, nothing is added far away and bent rules get by. With exactly one whole, as a far clock that coasts has it (2 and −1), a rest gets by.

**Signs are needed.** Take the amounts −2 and 1, and a rule that always writes 7. Rule first and then the mix gives −14 + 7 = −7; mix first and then the rule gives 7. The sizes agree and the signs don't. So the reading here tells any two numbers apart. For the sum and the difference sizes are enough (`order_hidden_if_and_only_if_shares`).

**Half a clock's tick has a true mix in it.** The two rows of a mirror are (c, s) and (s, −c), with c and s not nought. If both made one whole, c + s = 1 and s − c = 1 would give c = 0. So at least one row is a true mix, and once it is settled how a path's arrow is made from clocks, half a tick would supply the reading itself.

**Two blank pages aren't needed.** The proved case, where one meeting ties two pages of two whole numbers each, leaves out the table with both pages blank. The Lean uses that table to get f(0) = 0. *By hand, not in Lean:* the other tables give it too. Write c = f(0), and let w be any page that isn't blank.
- *A page and its opposite.* Put b·w on one page and −a·w on the other. The far step cancels them, so c = a·f(b·w) + b·f(−a·w). With one page blank, f(b·w) = b·f(w) + a·c and f(−a·w) = a·f(−w) + b·c. Together: a·b·(f(w) + f(−w)) = (1 − a² − b²)·c. So f(w) + f(−w) is one number s, the same for every w.
- *That number is nought.* Take u and v, not blank, whose mix a·u + b·v isn't blank either (w and w do, or 2w and w where a + b = 0). Adding the far step on u, v to the one on −u, −v gives s = (a + b)·s. Since a + b isn't one, s = 0.
- *So the rest is.* Do the same with w and a blank page: s = a·s + 2b·c, so 2b·c = 0, and b isn't nought. So c = 0.

*Shape:* w and −w sit opposite each other round the blank page, and the mix pulls the middle of every such pair to one place, which can only be zero.

It still doesn't say *why* arrows add: the far step adds up pages, and only the amounts are left open.

## Does it serve both sides?

![Two bridges. On 2.11 a road rests from the relativity bank, and from the quantum bank nothing yet. On the one result under 2.11 and 2.16 a road rests from each bank](figures/fr2_a_road_from_each_bank.png)

The build's [both-sides check](../../../../../docs/BOTH-SIDES.md) asks for one proved result on each side that rests on a shared piece.

| | Relativity | Quantum | Sides |
|---|---|---|---|
| **2.11 by itself** | how the gap between clocks moves, which axiom 3c's floor turns into a bound on their strength (`OwnZeroTick.checker_gap_of_pull`) | missing | 1 of 2 |
| **The one result** | how that gap moves, from the hidden order (`checker_gap_when_order_hidden`); the bound isn't drawn from it yet | a step that keeps squares has columns at right angles, equally long, once it and a far path taking half a tick write the same in either order (`step_is_table_of_orthogonal_columns_of_equal_length_when_trades_with_far_mirror_and_squares_kept`) | 2 of 2 |
| *Readings half alone* | yes | missing | 1 of 2 |
| *Arrows half alone* | missing | yes | 1 of 2 |

*Why the far mirror and not the far sum on the quantum side:* against a far sum and difference, [3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md) already gives the shares, and the one result would only be passing by. Against a mirror nothing adds, and the one result does the work.

So 2.11 and 2.16 each stand on one side only, and the shared piece is the one result under both. That is the piece on the both-sides list. It is a theorem, so nobody has to adopt it.

**Known gaps**
- *Each half still leans on the other for its second side.* The readings half would fill its own with a path's average reading, taken from its arrows, shown to tick by this pull. The arrows half would fill its own with a light cone for every step that hides its order.
- *Reality Check:* no target is met through 2.11 or 2.16 on either side. The [score](../../../../../docs/BOTH-SIDES.md#the-score-beside-it-reality-check) stays empty for this piece.
- *3.3.3.4.21's piece still has both sides open.* The clocks' gap was meant to fill one of them. The shorter proof here goes round it.

## The relativity side is clocks, not gravity yet

What is proved here is how the gap between clocks that pull on each other moves. How hard they may pull is a bound that axiom 3c's floor sets, proved on [4.4.29.32.1.4](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md) under the condition that a pull sends no signal, and not yet drawn from the hidden order. No content bends anything here.

The rest is where gravity would come in. On [4.4.36](../../../../4__gravity/4_4__time-study/4_4_36__content-in-the-tick/README.md), if the size of a place ticks by 2.11's form, content has one slot to enter by: the rest. And this page says where a rest can stay: where the far parts make one whole, as a coasting clock's do, and not in arrows facing a far step that adds two pages, or a far mirror. So to reach gravity it would take
1. a proof that the size of a place ticks this way, which 4.4.36 assumes, and
2. a link from arrows to that rest: how much content a path carries, counted from its squares, entering the tick of the place's size. For that, the clocks of the world have to be tied to the clocks that make up a path's arrow, for instance as their total ([3.3.3.4.26](../3_3_3_4_26__total-of-clocks/README.md)).

Both are open. The second is where quantum theory and gravity would really meet.

## What fits neither half

| Result | Where it rests |
|---|---|
| Complex values (C82) | turns are multiplications (C119, from axiom 2b) and core results 2.13 to 2.15 |
| Threads, the ties between paths (C98) | the same |
| Mass as a turn (C144) | the number systems, core result 2.3 (C115): that is all its Lean uses. The reading also takes turns as multiplications (C119) and a frame's tick as a turn (C121), not the pull itself |
| The clock net's sine pull | a modelling choice of the clock-net pages. A bent pull on single readings shows its order, so 2.11 rules it out for them, before the change and after. On arrows it is a straight pull, and holding the arrow's length is what shows the order ([3.3.3.4.23](../3_3_3_4_23__sine-pull-on-arrows/README.md)) |

The first two never needed 2.11, and the third needs it only for a frame's tick, so the change doesn't touch them. Everything else that names 2.11 uses the pull's form, which stays: axiom 3c's floor, a frame's tick as a turn, clusters keeping a common motion, and the ticks of [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) to 3.3.3.4.20.

## How it was found

**1. The first idea was to cut 2.11 in two,** because it does one job for clocks and another for arrows. Every result that names it went cleanly with one half or with neither. But each half turned out to serve one theory only.

**2. Laid side by side, the two proofs were the same proof.** A far clock takes 2 parts of now and takes away 1 part of before. A far sum takes 1 part of each page. A far gap that ticks takes the old gap and one clock's motion and takes away the other's: 1, 1 and −1, one whole again. Only the total matters.

**3. So the proof was done once, for any far step.** Put one arrow on one page, another on a second page, and nothing on the rest. Stretch the picture by both weights, and a single far step reaches the stretched sum:

f(a·u + b·v) − f(0) = a·(f(u) − f(0)) + b·(f(v) − f(0)).

*Shape:* the corners of a parallelogram move together, so the sheet is flat. The blank table then settles the rest: f(0) = (total weight)·f(0).

**4. Then 2.11's own conclusion was drawn from it,** on every dial. 3.3.3.4.21 proves the same fact by a longer road (`tick_hides_order_if_and_only_if_pull_built_from_gaps`). The two share their start, a far clock that coasts (`coasting_gives_midpoints`), and that own zero and motion make a step a tick (`step_keeps_zero_and_motion_if_and_only_if_tick_of_pull`), and the way back is the same count. What this road skips is the no-signal condition, the midpoint lemma (`pairNoSignal_of_midpoints`) and `OwnZeroTick.pull_is_meeting_on`. So the fact has two proofs today, and the [proof index](../../../../../docs/PROOF-INDEX.md) lists them as one result. Both stay for now: 3.3.3.4.21's file comes first, so it can't cite this one, a standing claim (C165) names its proof, and that proof is a few lines on two results that are needed anyway.

**Bars set beforehand, and how they came out**

| Set down before the proof | |
|---|---|
| Any number of far pages, not only two, with one argument | pass |
| The clock half from own zero, own motion and the hidden order, with no fourth condition, on every dial | pass |
| The arrow half without a far step that adds: a far path's mirror is enough, and no circle through 2.11 | pass, along one direction. A mirror is half a tick. The whole tick isn't settled: by hand it seems to need a look besides, as said above. The mirror's Lean uses nothing of 2.11 |
| The build's check finds a quantum and a relativity result on it | pass |
| *Hoped for as well:* the same work fills 3.3.3.4.21's missing relativity side | miss, as said above |

Two weights have to count. With a single far page of weight −1, bent rules slip through ([`checks.py`](checks.py), W4).

## What was adopted, and why as two

On Dec 29, 2026 the maintainer adopted both halves, each as a core result: 2.11 on the hidden order, and 2.16 for arrows. The hidden order went onto the [axioms page](../../../../../docs/AXIOMS.md) as a named reading in three parts, and the far adding as a named reading of its own. So did *any two pages can share a table*, since the proof for arrows tries the rule on every two pages; it is proved for pages of two whole numbers each and put in by hand for longer ones. They are two core results because

- *they stand on different things:* the pull needs own zero and own motion, and no adding put in. The arrows need the adding, and a table for every two pages;
- *each does one job:* 2.11 says how clocks pull, and 2.16 how a step on arrows adds;
- *it keeps a circle out:* half a clock's tick could become the reason for the far adding, and that tick ([3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md)) rests on 2.11. In one result, 2.11 would then rest on itself.

Where 2.11 is used for averages, the order has to be hidden on those averages (3.3.3.4.22). The older proof from ensemble additivity stays, as a fact about averages.

## Future work

- *A whole far tick.* Prove that a far path's whole tick is a far step whose parts make one whole. With the far look of [3.3.3.4.25](../3_3_3_4_25__gaps-carry-arrows/README.md), which asks that a blank page gets nought and so leaves no rest, the arrows half could then stand on a far path that ticks and may be looked at, with no adding put in. That page has it for a far *gap* between clocks.
- *A clock and an arrow as one thing* in more than one direction of space, and without the two readings that 3.3.3.4.25 puts in, neither of them adopted.
- *The bound on how hard clocks pull,* drawn from the hidden order in place of the no-signal condition.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_24__FarStepAndRest.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_24__FarStepAndRest.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_24__FarStepAndRest.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) fr1 to fr3.

| Theorem | What it says |
|---|---|
| `trades_with_far_row_if_and_only_if_rest_and_shares` | the one result |
| `tick_hides_order_if_and_only_if_pull_trades_with_coasting` | the readings half is the one result with weights 2 and −1 |
| `pull_is_rest_and_gaps_when_order_hidden` | 2.11's conclusion, on every dial, from the one result |
| `step_hides_order_if_and_only_if_tick_of_rest_and_gaps` | own zero, own motion and a hidden order are all it takes |
| `order_hidden_from_far_step_if_and_only_if_trades_with_each_row` | a hidden order is trading places, for any far step on two pages |
| `trades_with_far_row_if_and_only_if_shares` | the one result where the weights don't make one whole: no rest |
| `order_hidden_from_true_mix_if_and_only_if_shares` | the arrows half, for any true mix, read with signs |
| `step_is_table_of_orthogonal_columns_of_equal_length_when_order_hidden_from_true_mix_and_squares_kept` | with squares kept, the columns of that step stand at right angles and are equally long |
| `order_hidden_if_and_only_if_shares` | the arrows half, weights 1 and 1, where sizes are enough |
| `shares_without_rest_when_trades_with_far_mirror` | half a tick on the far path, its inner mirror, is enough, if both orders write the same |
| `step_is_table_of_orthogonal_columns_of_equal_length_when_trades_with_far_mirror_and_squares_kept` | with squares kept, the columns of the step here then stand at right angles and are equally long |
| `keeps_own_zero_if_and_only_if_shares_total_zero` | own zero is a separate matter: the shares total nought, so only gaps are read |
| `mirrors_hide_order` | the step of 3.3.3.4.20 is one of the steps this is about |

## Assumptions

- Whole numbers throughout: the values are counted in steps, the weights are whole and at least two of them aren't nought.
- One shared table to begin with, with a value for each thing read here and each thing read there. Pages can be added, value by value.
- Readings half: the same step at both ends, writing the same value in either order, sign included; it reads its last two values and two neighbours.
- Arrows half: each number is read with its sign, against a true mix or a far mirror; against two pages added and subtracted, sizes are enough. The mirror is taken along one direction.
- The clocks' gap: neighbours count alike.
- That nature's far-apart steps hide their order this way is a given here, not a result.
- The script's trials count by 3, 5 and 7 and use random tables. The Lean doesn't rest on them.

## Known vs new

| Piece | Status |
|---|---|
| f(ax + by) = a·f(x) + b·f(y) makes f a straight line, with a constant only when a + b = 1 | known: standard for functional equations (Aczél 1966) |
| Steps that aren't linear can signal once things are tied | known: Gisin 1990; Polchinski 1991 on the price of keeping the signals out |
| Reading 2.11's two jobs as two totals of one far step, one that lets a rest stay and one that doesn't | ours as a statement and a Lean proof. Two web searches on Dec 26, 2026 (weighted functional equations; commuting updates and no signalling) didn't turn it up; result lists were read, not the papers. Not new physics |

## Sources

- J. Aczél, *Lectures on Functional Equations and Their Applications*, Academic Press, 1966.
- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein–Podolsky–Rosen paradox", Phys. Rev. Lett. 66 (1991) 397–400.

Cited from general knowledge, not reread for this page.
