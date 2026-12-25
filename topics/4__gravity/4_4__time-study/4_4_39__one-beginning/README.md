# One beginning (Dec 25, 2026)

**Tree [4.4.39-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.38](../4_4_38__one-hidden-order/README.md) (one hidden order for growth and for writing)

> **Names:** A "row" is one step of depth: events with equally long chains behind them. The "loop" is all of space at one row. "Account", "room", "gain", "bend" and "content" are as on [4.4.37](../4_4_37__where-events-are-written/README.md), "past count" as on 4.4.38. A "turn" here is
> once round the loop. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Two nets of dots in rings round one middle dot. On the left the orange dots sit together on certain rings; on the right they are strewn evenly](figures/ob1_two_loops.png)

**What this is.** 4.4.38's log started from a row of many events. That row was put in by hand twice over: its frame could be read off the later counts, and its first accounts had to be handed out in just the right mix. Can the log start from **one event** instead?
Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** in about 30 s; three of them keep a miss. Bars set before the run are below. Pictures: [`figures.py`](figures.py).

**What it isn't.** One direction of space, so a consistency test and not gravity. The growth rule is still put in by hand, and this page adds a sentence to it: how a split shares.

## The answer first

**Yes, and it needs less put in than before.**

1. **One event is enough.** Its two strands meet each other, so space is a small loop, and the loop grows.
2. **The even mix comes by itself,** if a split shares the room two to one and the gain in halves. 4.4.37 had to hand out its first accounts with care. Now there is one first account, and any will do that was tried.
3. **No row is remembered.** The log can be flat, and its counts single out the beginning, not a frame laid across it. Every place sees the same.
4. **Content still bends** patches by the rule of [4.4.35](../4_4_35__content-sets-growth/README.md): 1.05 of what is expected with content everywhere, 1.06 with content on one stretch.
5. **Any legal order still writes the same history,** although the first strands meet each other.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| One event instead of a row | **Passes**: a far event's count is the geometric mean of an observer's own two counts, from every place | Nothing new: any legal order writes the same history |
| Space as a loop | **In part**: a loop always has one frame in which light sent both ways round comes back together, though no small patch shows it | **Watch**: "the left end first" has no meaning all the way round a loop |

**Is it a lead worth following? Yes.** Two things put in by hand are gone, and the sharing rule that replaces them can be worked out from one demand: grow evenly.

## Set down before the run

**The candidate.** Start from one event. Its two strands leave left and right. With one direction of space and finitely many events they either run off and never meet anything, or meet each other. So let them meet: space is a small loop that grows. The rule stays: an account of room and gain, by turns, a split at room for two.

1. **Halves.** *Expected miss:* accounts that split in halves from one beginning are all alike, so all split at once, and space grows in steps: 1, 2, 4, 8.
2. **Unequal shares.** *Pass:* split one third to two thirds, in room and gain alike, and the sizes spread by themselves. Events per unit of room settle within 3% of the known value for such splitting, 1/(2H) with H the entropy of the split.
3. **Flat when empty.** *Pass:* patches that start after row 20 have no bend: mean within 0.02, scatter within 0.03. *Miss:* waves.
4. **No row, no frame.** *Pass:* a place sends light to a far event and gets it back. The far event's past count is the geometric mean of the place's own counts at sending and return, within 3%, from every place. That is what a count that every steadily moving
   observer agrees on must do. *Contrast:* a log started from a row fails it at early ages.
5. **Every place alike.** *Pass:* at one depth, past counts differ by less than 2% round the loop.
6. **Any legal order.** *Pass:* the history is the same in every order tried, although the first strands meet each other.
7. **Content.** *Pass:* with content everywhere, and with content on one stretch, patches bend by the same rule within 10%.

**How it came out.** 1 missed as expected. **2 missed**, and the miss led to the rule. **3 passed late**: from row 400 on it is inside the bar, from row 100 it is at 0.03, and from row 20 it is at 0.07, where a corner of a patch holds only a few hundred events. 4 to 7 passed.

## The journey

### 1. Halves: a drum beat

Share everything in halves and all accounts stay twins. They fill up together and split together. The loop holds 1, 2, 4, 8 events, for good (B1). *Shape:* a drum beat, one stroke for the whole of space. That is a wave, and nothing put it there but the sharing.

### 2. Two thirds: a miss that taught

Unequal shares should spread the beats. Shared two to one, in room and gain alike, they do, but far too slowly: in 1,500 rows events per unit of room still run ten in a hundred too high and too low (B2). The reason is plain afterwards. If room and gain are shared alike, every account keeps the same ratio of room to gain. **They all still carry the same clock.**

### 3. Different shares for room and gain

So share them differently: **the gain in halves, the room two to one.** Now the loop grows as evenly as whole numbers allow, within one in a hundred for the four gains tried.

![Left: a staircase, a rough line and a straight line. Right: a curve that touches zero at two to one, four to one and eight to one](figures/ob2_even_growth.png)

**Why two to one.** *Shape:* a ruler marked by halving. After a split one event needs one step more of room, the other two steps, before it splits again; and at every split both take twice as long as at the last one, since the gain was halved. So the time of a split is a sum in which each earlier split
counts half as much as the one after it, with a one or a two in each place. Those are the binary numbers. They lie at equal gaps, and they fill the stretch from one doubling to the next exactly, where the next generation takes over (checked: generation 12, 4,096 splits, all gaps equal, last over first two).

*Equation:* with shares s and 1 − s of the room for two, the two waits stand as s to 1 − s. They fill the line evenly, with no gap and no uneven overlap, when that ratio is 2. For 4, 8, … the generations overlap in two, three, … full layers, which is even too. For 1 they all fall on one spot. All thirteen shares tried fit this:
the swing drops at 2:1, 4:1, 8:1 and 16:1 and nowhere else (picture, right).

*Rule of thumb:* halve what sets the pace, and double what sets the start. Two to one is the simplest that works.

### 4. What the counts remember

*Shape:* rings on a pond. From a row, equal counts first follow the row. From one event they follow the event.

The test is one any observer can do. Send light to a far event, get it back, and note your own past count both times. **The far event's count is the geometric mean of your two** (B4: 0.97 to 1.01 of it, from every place tried). A log started from a row of 200 gives 0.56 where the early counts still feel the row.

Why a geometric mean: with one beginning a count is a clock time squared, and a clock time to a far event is, for light sent and returned, √(first · second). That is ordinary flat spacetime seen from inside the light cone of one event, where places part at steady speeds and each may call itself at rest.
It is known as the Milne universe. Here it isn't put in. It is what an empty log with one beginning looks like.

**What is left of a frame.** Closing space into a loop has a price that is also known: light sent both ways round comes back together only for the places that ride with the growth. No small patch shows this. Only a trip round everything does. Space without a loop would need infinitely many events, or an edge.

### 5. Content

![Red dots on a line that dips over a shaded stretch](figures/ob3_one_stretch.png)

Let the accounts on one stretch start to carry content at row 300. Patches there bend, and patches beside it stay flat, by the same rule as before (B7). With content everywhere the loop grows more and more slowly.

*Next question it opens:* the gain can reach nothing, and then the loop stops growing. What an account does with less than no gain is not said yet.

## What would the whole rule be now?

*Start from one event. An event is born where two strands meet. It takes over one parent's account, by turns. Room grows by the gain. At room for two it becomes two events, which share the room two to one and all else in halves. Content is taken off the gain.*

Everything in it is local, in whole numbers, and reads the two parents only. **Put in by hand:** the split at room for two, the turns, the shares, and that content comes off the gain ([4.4.36](../4_4_36__content-in-the-tick/README.md) says how far that last one follows from the size tick).

## Next steps

1. More than one direction of space: what replaces "between left and right" when a place splits?
2. Loops and pairs: which end of an entangled pair goes first can't be "the left one" on a loop.
3. Work out why the first few dozen rows bend slightly the same way (−0.07 from row 20), and whether that is only the coarse start.
4. In Lean: the equal gaps of one generation's splits, which is a statement about whole numbers.

## Assumptions

- The rule above, put in by hand; the sharing two to one is chosen because it grows evenly, not derived from the axioms.
- Space closes into a loop. The other choice with finitely many events, two strands that never meet anything, writes nothing further.
- Light rays and bends are read off as on 4.4.35. All results of the runs are numerical, at the sizes given; the argument of step 3 is exact for rows made very short, and holds here up to the rounding to whole rows.
- That any legal order writes the same history is the argument of 4.4.38, with a Lean file for a first row in a line; the loop is checked in 103 orders.

## Known vs new

| Statement | Label |
|---|---|
| Flat spacetime inside one event's light cone, with places parting at steady speeds | Known: the Milne universe |
| Light sent both ways round a closed space picks out one frame, though no small patch does | Known |
| Halving puts even marks on a line; reading binary digits backwards spreads points evenly | Known: the van der Corput sequence |
| Sizes under splitting in fixed shares settle with density 1/(2H), slowly | Known: Kakutani's splitting, renewal theory |
| Sharing the room two to one and the gain in halves makes a log from one event grow evenly; so do 4:1 and 8:1 and no other share tried | Ours as far as we know; not yet searched for in print |
| A growing log from one event, flat when empty, with counts that every observer relates by the geometric mean | Ours, checked numerically; what it resembles is known |
| Content bends it by the rule of 4.4.35 | Ours, numerical; the rule put in by hand |
