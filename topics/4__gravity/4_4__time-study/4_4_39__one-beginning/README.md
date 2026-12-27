# One beginning (Dec 25, 2026)

**Tree [4.4.39-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.38](../4_4_38__one-hidden-order/README.md) (one hidden order for growth and for writing)

> **Names:** A "row" is one step of depth: events with equally long chains behind them. The "loop" is all of space at one row. "Account", "room", "gain", "bend" and "content" are as on [4.4.37](../4_4_37__where-events-are-written/README.md), "path" (through time) and "past count" as on 4.4.38. A "turn" here is
> once round the loop. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Two nets of dots in rings round one middle dot. On the left the orange dots sit together on certain rings; on the right they are strewn evenly](figures/ob1_two_loops.png)

**What this is.** 4.4.38's log started from a row of many events. That row was put in by hand twice over: its frame could be read off the later counts, and its first accounts had to be handed out in just the right mix. Can the log start from **one event** instead?
Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **11 of 11 pass** in about a minute; three of them keep a miss. Bars set before the run are below. Pictures: [`figures.py`](figures.py).

**What it isn't.** One direction of space, so a consistency test and not gravity. The growth rule is still put in by hand, and this page adds a sentence to it: how a split shares.

## The answer first

**Yes, and it needs less put in than before.**

1. **One event is enough.** Its two paths meet each other, so space is a small loop, and the loop grows.
2. **The even mix comes by itself,** for a wide class of ways to share. 4.4.37 had to hand out its first accounts with care. Now there is one first account, and any will do that was tried. The page uses the simplest share that never strays: the room two to one, the gain in halves.
3. **The frame has moved, not gone.** No frame is laid across space by hand any more. What is left is the frame of the expansion itself: at each event, the motion that comes straight from the beginning. Every place has its own, and every place sees the same. Bends don't show it. Past counts do, and so does light
   that has gone once round the whole loop.
4. **Content still bends** patches by the rule of [4.4.35](../4_4_35__content-sets-growth/README.md): 1.05 of what is expected with content everywhere, 1.06 with content on one stretch.
5. **Any legal order still writes the same history,** although the first paths meet each other. The proof of 4.4.38 covers every rule that reads its parents only, and this one does.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| One event instead of a row | **In part**: every place that rides with the growth sees the same, and none is picked; an observer who crosses the places can tell, from past counts | Nothing new: any legal order writes the same history |
| Space as a loop | **In part**: light sent both ways round comes back together only for those who ride with the growth; no small patch shows it | **Watch**: "the left end first" has no meaning all the way round a loop |

**Is it a lead worth following? Yes.** The first row is gone, with its frame and its hand-made mix. The frame that is left is the one our own universe has too: that of its expansion.

## Set down before the run

**The candidate.** Start from one event. Its two paths leave left and right. With one direction of space and finitely many events they either run off and never meet anything, or meet each other. So let them meet: space is a small loop that grows. The rule stays: an account of room and gain, by turns, a split at room for two.

1. **Halves.** *Expected miss:* accounts that split in halves from one beginning are all alike, so all split at once, and space grows in steps: 1, 2, 4, 8.
2. **Unequal shares.** *Pass:* split one third to two thirds, in room and gain alike, and the sizes spread by themselves. Events per unit of room settle within 3% of the known value for such splitting, 1/(2H) with H the entropy of the split.
3. **Flat when empty.** *Pass:* patches that start after row 20 have no bend: mean within 0.02, scatter within 0.03. *Miss:* waves.
4. **No row, no frame.** *Pass:* a place sends light to a far event and gets it back. The far event's past count is the geometric mean of the place's own counts at sending and return, within 3%, from every place. That is what a count that every steadily moving
   observer agrees on must do. *Contrast:* a log started from a row fails it at early ages.
5. **Every place alike.** *Pass:* at one depth, past counts differ by less than 2% round the loop.
6. **Any legal order.** *Pass:* the history is the same in every order tried, although the first paths meet each other.
7. **Content.** *Pass:* with content everywhere, and with content on one stretch, patches bend by the same rule within 10%.

Two questions were asked after the run, with no bar set beforehand: which other shares work (step 3), and where the frame went (step 4).

**How it came out.** 1 missed as expected. **2 missed**, and the miss led to the rule. **3 passed late**: from row 400 on it is inside the bar, from row 100 it is at 0.03, and from row 20 it is at 0.07, where a corner of a patch holds only a few hundred events. 4 to 7 passed.

## The journey

### 1. Halves: a drum beat

Share everything in halves and all accounts stay twins. They fill up together and split together. The loop holds 1, 2, 4, 8 events, for good (B1). *Shape:* a drum beat, one stroke for the whole of space. That is a wave, and nothing put it there but the sharing.

### 2. Two thirds: a miss that taught

Unequal shares should spread the beats. Shared two to one, in room and gain alike, they do, but far too slowly: in 1,500 rows events per unit of room still run ten in a hundred too high and too low (B2). The reason is plain afterwards. If room and gain are shared alike, every account keeps the same ratio of room to gain. **They all still carry the same clock.**

### 3. Different shares for room and gain

So share them differently: **the gain in halves, the room two to one.** Now the loop grows as evenly as whole numbers allow, within one in a hundred for the four gains tried.

![Left: a staircase, a rough line and a straight line. Right: a pale map with an orange streak up the diagonal, an orange band across the middle, and three blue dots in that band](figures/ob2_even_growth.png)

**Why two to one.** *Shape:* a ruler marked by halving. After a split one event needs one step more of room, the other two steps, before it splits again; and at every split both take twice as long as at the last one, since the gain was halved. So the time of a split is a sum in which each earlier split
counts half as much as the one after it, with a one or a two in each place. Those are the binary numbers. They lie at equal gaps, and they fill the stretch from one doubling to the next exactly, where the next generation takes over (checked: generation 12, 4,096 splits, all gaps equal, last over first two).

*Equation:* with shares s and 1 − s of the room for two, the two waits stand as s to 1 − s. They fill the line evenly, with no gap and no uneven overlap, when that ratio is 2. For 4, 8, … the generations overlap in two, three, … full layers, which is even too. For 1 they all fall on one spot.

**The whole class.** The gain needn't be halved either. The picture on the right shows every way to share, and three kinds come out:

1. **Never strays:** the gain in halves, the room 2:1, 4:1, 8:1 and so on. The number of events stays within two of steady growth, at 700 events and at 47,000 alike.
2. **Even in the long run:** most shares with an unequal gain, such as the room 1:1 and the gain 2:1. They stray by about one in a hundred at 47,000 events, and slowly less. An empty loop is still flat with them, with somewhat more scatter.
3. **Waves that stay:** room and gain shared alike (the diagonal), or the gain in halves with any other room (the band). Ten in a hundred and more.

*Shape:* in the first kind the splits fall like the marks on a ruler. In the second they fall like thrown dice, and evenness comes from there being many. In the third they march in step.

**What picks two to one?** So far only evenness, and that only if it is asked for to the last event. Within the first kind it is the one whose generations don't overlap, and the one nearest to equal parts. That is a reason to prefer it, not a derivation. Anything in the theory that fixes it would be worth more than the choice.

### 4. What the counts remember

*Shape:* rings on a pond. From a row, equal counts first follow the row. From one event they follow the event.

The test is one any observer can do. Send light to a far event, get it back, and note your own past count both times. For anyone who rides with the growth, **the far event's count is the geometric mean of the two** (B4: 0.97 to 1.01 of it, from every place tried). A log started from a row of 200 gives 0.56 where the early counts still feel the row.

Why a geometric mean: with one beginning a count is a clock time squared, and a clock time to a far event is, for light sent and returned, √(first · second). That is ordinary flat spacetime seen from inside the light cone of one event, where places part at steady speeds and each may call itself at rest.
It is known as the Milne universe. Here it isn't put in. It is what an empty log with one beginning looks like.

**Where did the frame go?** Not away. [4.4.33](../4_4_33__paths-and-frames/README.md) found that finitely many paths always bring a rest frame, and one beginning is no way round that. It is now the frame of the expansion, and it shows in two ways that agree:

- **By past counts, at each event.** Equal counts lie across one motion, the one that comes straight from the beginning. From a row, that motion was the same for all of space and set by hand. From one event each place has its own, moving against its neighbour's, and no place is special.
- **By light round the loop.** Sent both ways, it comes back together only for those who ride with the growth (B8: the two trips take equal time within 6%, against 1.2, 1.8 and 3.3 to one for observers at rapidity 0.1, 0.3 and 0.6). This is known for any closed space.

*How long does the loop keep its secret?* The first account sets the size of the loop: once round is a rapidity of three halves of its gain g. So light needs until the past count has grown **e to the 3g** times (B8: 8.1, 20, 85 and 410 against 8.2, 20, 90 and 403). Before that, no light has gone round, and nothing
seen from inside tells a loop from an endless line. *Shape:* a sailor who never leaves the harbour has no way to tell that the sea is round.

Bends don't show the frame at all. An empty loop is flat wherever one looks.

### 5. Content

![Red dots on a line that dips over a shaded stretch](figures/ob3_one_stretch.png)

Let the accounts on one stretch start to carry content at row 300. Patches there bend, and patches beside it stay flat, by the same rule as before (B7). With content everywhere the loop grows more and more slowly.

*Next question it opens:* the gain can reach nothing, and then the loop stops growing. What an account does with less than no gain is not said yet.

## What would the whole rule be now?

*Start from one event. An event is born where two paths meet. It takes over one parent's account, by turns. Room grows by the gain. At room for two it becomes two events, which share the room two to one and all else in halves. Content is taken off the gain.*

Everything in it is local, in whole numbers, and reads the two parents only. **Put in by hand:** the split at room for two, the turns, the shares, and that content comes off the gain ([4.4.36](../4_4_36__content-in-the-tick/README.md) says how far that last one follows from the size tick).

## Next steps

1. More than one direction of space: what replaces "between left and right" when a place splits?
2. Loops and pairs: which end of an entangled pair goes first can't be "the left one" on a loop.
3. Work out why the first few dozen rows bend slightly the same way (−0.07 from row 20), and whether that is only the coarse start.
4. In Lean: the equal gaps of one generation's splits, which is a statement about whole numbers.
5. What fixes the share, if anything does, and what fixes the first gain, which sets the size of the loop.

## Assumptions

- The rule above, put in by hand; the sharing two to one is chosen from a wide class because it never strays, not derived from the axioms.
- Space closes into a loop. The other choice with finitely many events, two paths that never meet anything, writes nothing further.
- Light rays and bends are read off as on 4.4.35. All results of the runs are numerical, at the sizes given; the argument of step 3 is exact for rows made very short, and holds here up to the rounding to whole rows.
- That any legal order writes the same history is proved in Lean on 4.4.38 for every rule that reads its parents only. The accounts there start from a row in a line. That the loop's accounts are such a rule too is read off the code, not proved in Lean; it is checked in 103 orders.

## Known vs new

| Statement | Label |
|---|---|
| Flat spacetime inside one event's light cone, with places parting at steady speeds | Known: the Milne universe |
| Light sent both ways round a closed space picks out one frame, though no small patch does | Known |
| Halving puts even marks on a line; reading binary digits backwards spreads points evenly | Known: the van der Corput sequence |
| Sizes under splitting in fixed shares settle with density 1/(2H), slowly | Known: Kakutani's splitting, renewal theory |
| The three kinds of shares: never strays (gain halved, room 2:1, 4:1, 8:1 …), even in the long run, waves that stay | Ours as far as we know, numerical but for the 2:1 argument; not yet searched for in print |
| Light once round the loop returns when the past count has grown e to the 3g times | Ours for this rule; the geometry behind it is known (flat spacetime with a boost as its period) |
| A growing log from one event, flat when empty, with counts that every observer relates by the geometric mean | Ours, checked numerically; what it resembles is known |
| Content bends it by the rule of 4.4.35 | Ours, numerical; the rule put in by hand |
