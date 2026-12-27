# Does each path add the same bit of motion to its clock?

**Tree [3.3.3.4.32-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3.3.4 Swap the reads

**What this is.** [3.3.3.4.31](../3_3_3_4_31__turn-for-each-two-paths/README.md) ended on a candidate sentence: *paths that stand by in a cell show only as that cell's own zero running, and they do make it run.* In other words, each path adds the same bit of motion to its clock, and not nought. This page asks whether that has to be assumed. **For a clock made of paths it doesn't, if the paths are kept and its neighbours see its hand and not its count.** The setting is assumed and isn't on the axioms page: a clock's motion goes by how many paths run through its cell, by any rule at all. With that, the sentence follows from own zero and own motion (axioms 2b and 2c) and a pull that isn't always nought (3b), as long as some gaps bring one path to an empty cell. It is proved in Lean, and so is that a clock made of paths that aren't kept can miss it. Of the pull it takes only that there is one. So it can't explain why neighbouring clocks pull on each other. The quantum paths of [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) meet this nearly and not exactly, since a bigger crowd of them draws more. Nothing is added to the axioms. Parent: [3.3.3.4](../README.md). (A *path* is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through.)

![Three cells before and after a tick, and the same three cells with one path more: the neighbours do as before, and the path is still in its cell](figures/ms1_one_path_more.png)

## 1. What a clock gains is what the paths bring

Two things were on the axioms page already, and they pull the same way.

- A clock **goes on as it went**, but for a pull that reads the gaps to its neighbours. That is own zero and own motion ([3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md)). The pull can't read how fast the clock goes.
- If the clock is **made of paths**, how far it moves in a tick goes by how many run through its cell. So its motion changes only when paths come or go.

Put them together. At given gaps some paths come over, and what they add to the motion is the pull. The pull doesn't know how fast the clock was going, so it doesn't know how many ran through.

> **The same gaps add the same motion, however many paths ran through.**
> (`motion_gained_is_same_for_any_count`)

![Motion over the count: if one gap brings one path each time, a straight stair; if it doubles the crowd, a stair whose steps get longer and longer](figures/ms2_motion_over_the_count.png)

*Picture, left:* say one gap always brings one path. Then each path is one step of motion, and all the steps are as high. That is the sentence. *Right:* say the same gap doubles the crowd. The motion still goes up by equal steps, but now a step takes more and more paths, and most paths add nothing. So the sentence hangs on one thing.

> **Each path adds the same bit of motion, and not nought, exactly when a crowd draws no more**: when the same gaps bring as many paths over, whoever stands by.
> (`each_time_path_adds_same_motion_if_and_only_if_crowd_draws_no_more`)

(That holds for a clock made of paths with its own zero and motion, if some gaps bring one path to an empty cell and the pull isn't always nought.) It is a gain. A sentence about how a clock's motion adds up has become one about paths moving over, which can be checked.

## 2. Why a crowd draws no more

Leave everything as it is and let one path more stand by in a cell (first picture). The neighbours read what the hands show now, and that hasn't changed, so they do what they did before. The total is kept, and it has one path more. So that path is still in its own cell, and it drew nobody along.

> **If paths are kept, a crowd draws no more.** One ring of three cells is enough to say it on.
> (`crowd_draws_no_more_when_time_paths_are_kept`)

> **So each path adds the same bit of motion.** For a clock made of kept paths, whose neighbours see its hand and not its count, and with the pull and the gaps as above, paths standing by show in nothing but a zero of the cell's own that runs, and each one more makes it run faster or slower.
> (`each_time_path_adds_same_motion_when_time_paths_are_kept`)

**What does it use, and is it a circle?** It uses the clock's own zero and motion, that paths are kept, that neighbours see the hand and not the count, and one thing about the pull: it isn't always nought. It doesn't use the clock net's rule or its sine, core result 2.11's straight pull, a turn for each two paths, or a hidden order. How motion goes by the count was left open at the start, and came out as the straight stair.

Still, the clock net's rule is made of a pull, and *that there is one* goes in here. On [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md) it goes the other way: there the turn for each two paths is put in, and a pull comes out. Used one after the other, as if neither were given, that would be a circle. It is ordered like this:

- **Given:** that neighbouring clocks pull on each other. It is axiom 3b already.
- **Follows, for a clock made of paths:** a turn for some two paths (section 3), and the same turn for each two under the conditions of section 6.
- **A consistency check, not a second source:** that the turn on 3.3.3.4.30 gives a pull again. It can't count as a reason for 3b.
- **New there all the same:** the pull's *shape*, the sine of the gap, and how its strength goes with the turn. Axiom 3b says neither.

**Can the keeping be spared? No.** The clock of the right-hand picture has its own zero and motion, is made of paths, and is pulled. Its neighbours see only its hand. But its crowd doubles out of nothing, and the sentence fails for it: some paths add a bit of motion, and most add none (`clock_made_of_time_paths_that_add_different_motion`). In general, if a crowd draws k more for each that runs through, the motion counts the steps of dial k that built the crowd: the count itself on dial 0, and its logarithm in kind on any other (`motion_counts_steps_when_more_come_to_a_crowd`).

**And there is a clock that meets every condition** (`clock_made_of_kept_time_paths_meets_all_conditions`): one path comes over for each mark of gap, and each adds one mark a tick. On a ring of six, in whole numbers, M2 runs one of the same kind for 60 ticks: each clock's motion is its paths' at every tick, and none is made or lost. Let 25 more stand by in every cell, and every clock runs 25 marks a tick faster, with every gap as before.

## 3. What axioms 3b and 3c say about the turn of two paths

3.3.3.4.31 asked whether the axioms give two paths in one cell a turn, and left these two untried. Here is what they say, on a clock made of paths.

> **Axiom 3b gives some two paths a turn.** Take a clock made of paths whose step has its own zero and motion. If its pull isn't always nought, its motion changes at some tick. Its motion goes by the count, so it can go at two rates, and then there is a turn for some two. The keeping isn't needed for that, and neither is that neighbours don't see the count: hold their counts fixed, and the same proof goes through.
> (`some_two_time_paths_get_a_turn_when_pull_is_not_always_nought`)

So a tick that turns each path alone can't be the tick of such a clock. That each two get *the same* turn is more, and takes section 2.

**Axiom 3c gives no turn and forbids none.** It says that what a tick keeps (the motion squared, plus the pull's strength times the stretch squared) has a least value. Without a pull it has one. With a pull it says two things about the turn, near no gap, where the pull is nearly straight:

- *Which way round.* 3.3.3.4.30 left open whether the turn goes with the quarter turn or against it. Only one of the two pulls the clocks together, and that is the one with a floor.
- *How much.* In two cells the strength in the gap's own swing is at most four. Both ends move, so that is two for each clock's pull on the gap; on a longer line the axioms page has one for each link. (`OwnZeroTick.scaledKept_floor_iff` has both for a straight pull. That it is the paths' pull near no gap is by hand.)

Round the whole circle 3c doesn't choose. Turned the other way, two crowds a tenth of a radian apart move apart, in 40 ticks to nearly half a turn (M5). Near half a turn the same pull holds them together: a start a tenth from it stays within a tenth (M5), so there the kept quantity has a floor again (by hand).

## 4. The quantum paths meet it nearly

The paths of 3.3.3.4.30 are kept, but a hand they pass on is longer when more of them run through its cell. So their neighbours do see how many there are, and a crowd draws more.

![How much one gap brings over between two cells of 200 paths, the more uneven they are: a quarter circle that starts out flat](figures/ms3_uneven_cells.png)

*Picture:* two cells with 200 paths, always at the same turn. The more uneven the cells, the faster the clock between them runs, and the less the same gap brings over: a quarter circle (M4).

Two readings of it:

- **It is flat at the start.** For a clock that runs at a tenth of the fastest rate its paths could give it, the pull is off by half of one percent. One path more in a cell of 160 draws about three more in a thousand. So a slow clock with many paths is very nearly the clock of section 2, tick by tick. Over many ticks there is a second miss that this doesn't speak of: the average hand fades ([3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md), S7 and S9).
- **It can't be mended by another rule for the rate.** Hold the gap and one cell's own count, and change only its neighbour's crowd: another number comes over. Own motion says that the motion gained is the same each time. So a rule that fits exactly would have to give all those counts one and the same motion, and the clock would never change its pace. (By hand, from the first result.)

A pull that weakens near a fastest rate sounds like relativity. **It isn't that.** Call the rate, as a share of the fastest, u. Here the same gap changes it by the root of 1 less u², and in relativity a steady push changes a speed by the cube of that root. (By hand.)

## 5. What it does for each side

- **For quantum theory:** in a clock that meets the conditions of section 6, each two paths in a cell get one and the same turn, and it isn't nought (by [3.3.3.4.31](../3_3_3_4_31__turn-for-each-two-paths/README.md), the same demand). There the turn doesn't have to be put in by hand. For the paths of 3.3.3.4.30 it still is.
- **For relativity:** in such a clock each path adds the same bit of motion, whichever cell it runs through. So what one clock gains, its neighbours lose.

> **The pulls cancel.** On a ring of three clocks made of kept paths, where each two paths in a cell get one and the same turn, the pulls add up to nought at every tick, whatever the clocks show.
> (`pulls_cancel_round_ring_when_time_paths_are_kept`)

On [3.3.3.4.26](../3_3_3_4_26__total-of-the-clocks/README.md) that is proved for straight pulls that are alike at both ends. Here the pull may have any shape, and being alike at both ends isn't asked for: it comes from paths that only change places.

It is listed as a link and not offered as a shared piece ([BOTH-SIDES](../../../../../docs/BOTH-SIDES.md)). Both results speak about a clock made of paths, and the paths we have meet it only nearly.

## 6. Against what was set down

**Partly.** Both halves of the sentence follow, for every rule by which the motion may go by the count, with these conditions:

| Condition | Where it stands |
|---|---|
| a clock's motion goes by how many paths run through its cell | the setting; not on the axioms page |
| the clock's step has its own zero and motion, and reads its neighbours only as they show now | axioms 2b and 2c, in the setting of 3.3.3.4.21 |
| the pull isn't always nought | axiom 3b; nothing else is taken from the pull |
| paths are kept | true of the paths of 3.3.3.4.30 on average, where the total is held; taken as a condition here |
| neighbours don't see how many run through a cell | the paths of 3.3.3.4.30 miss this one, by the quarter circle |
| some gaps bring one path to an empty cell, and none need run there for it | a condition |

So the candidate sentence is no longer needed as an assumption of its own. What stands in its place is the setting, a clock made of paths, with two conditions on the paths: they are kept, and neighbours see the hand and not the count. Together with the pull and the gaps they say more than the sentence, not less. What is gained is that they are about paths moving over, and each can be checked by itself. The first route gave the sentence, so the other two were not tried.

**What it could become**

- **The clock net as a theorem.** The sine that moves paths is proved for the paths of 3.3.3.4.30, and one step of motion for each path is proved for the clock of section 2. They aren't the same clock: the paths with the sine show their count a little. What is missing is a bound over many ticks, on the quarter circle and on how fast the average hand fades. Bounds of that kind are known for many particles that pull on each other weakly; what is open is one for these paths, in whole numbers. With it, the clock net's rule would follow from the paths, and relativity would have a result of its own that rests on them. ([3.3.3.4.33](../3_3_3_4_33__paths-follow-clocks/README.md) has such a bound for one gap, and names the known ones; it is loose for a clock that swings.)
- **Is a clock made of paths?** The setting says so. A reason for it would be the next thing to look for.

## How it was found

The first try took it as given that paths standing by don't move over any more readily than before. The proof went through, but that condition was half the answer. Asked where it could fail, the proof gave back a clock whose crowd doubles. That clock makes paths out of nothing. So the question turned into: what if none are made? Then one more path, seen by nobody, had to be where it was put. A second slip was caught on the way: a cell can't give away paths that it hasn't got, so what is asked of a tick is asked only where enough of them run through.

## Set down before any trial or proof

The setting is a cell whose clock is made of paths: how the clock moves goes by how many paths run through it, by a rule that is left open. Paths *standing by* are counted and don't move over. Routes, the likeliest first:

1. **The pull between neighbouring clocks.** What a clock's motion gains at a tick, its neighbours lose. The same is so of paths that move over. By axioms 2b and 2c a clock goes on as it went, but for a pull that reads the gaps to its neighbours and nothing else (3.3.3.4.21).
2. **A hidden order** from a far step, asked of a tick on more than one cell.
3. **The meeting's own count** (2.13), if motion is counted in the steps of a dial.

**Yes**, if both halves of the sentence follow, for every rule by which motion may go by the count, from the adopted axioms, the setting, and what is proved about paths moving over.

**Partly**, if one half follows, or if both do under a further condition. Then name the condition, say whether the paths of 3.3.3.4.30 meet it, and show what happens without it.

**No**, if a clock made of paths can meet all of the above and the sentence fails for it. Then give that clock.

**Ways to miss that would be easy to hide:**

- *A circle.* The clock net's rule, its sine, or a turn for each two paths may not be used, since they were to come out of this. Each step has to say which axiom it uses.
- *An assumption in the setting.* That a clock is made of paths, and that its motion goes by their count, is not on the axioms page. It has to be counted among what is assumed, and not called derived.
- *An average taken for a page.* Many paths' average hand has a gap and a rate; a page with a sharp count has no direction (S8 on 3.3.3.4.30). A statement about readings has to say which it is about.

**For each side**: what it says about paths, and what it says about clocks.

## Known vs new

| Piece | Status |
|---|---|
| Not telling a common motion, and motion that only changes places, make motion add up | known: Galilean relativity and the keeping of momentum |
| A rule that gains the same at each step of a doubling crowd is a logarithm | known, textbook |
| Two linked cells: the flow goes by the root of the product of the two crowds, a pendulum whose length shrinks as it swings faster | known: Smerzi, Fantoni, Giovanazzi and Shenoy 1997 |
| A steady push changes a speed by the cube of the root of 1 less u² | known: special relativity |
| That a clock made of kept paths, seen only by its hand (with the pull and the gaps of section 6), has one step of motion for each path | ours as a reading; the proof is short |
| All the Lean, in whole numbers, for any motion that goes by the count | ours |

## Assumptions

- That a clock is made of paths: how far it moves in a tick goes by how many run through its cell, by a rule left open. This is the setting, and it isn't on the axioms page.
- The conditions in the table of section 6. "Paths are kept" is asked for on a ring of three cells, where each cell sees the other two, and only where enough paths run through the cell for the tick.
- Counts are whole and clocks show values that can be counted in whole steps (dial 0, or any dial through its own steps). For a page with a sharp count, a hand has no direction (3.3.3.4.30), so for quantum paths this is a statement about averages, and it holds nearly.
- "The pulls cancel" is proved for a ring of three.
- By hand and not in Lean: that no other rule for the rate mends section 4, the comparison with relativity, and what axiom 3c says about the turn.
- Checked and not proved: M4, M5, and the 60 ticks of M2 on a ring of six (that such a clock meets every condition is in Lean). M1 goes through every rule of a small kind.
- The sentence that each path adds the same bit of motion isn't adopted, and AXIOMS.md is not changed.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_32__EachTimePathAddsItsMotion.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_32__EachTimePathAddsItsMotion.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_32__EachTimePathAddsItsMotion.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), under a second. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) ms1 to ms3.
