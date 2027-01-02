# Most ticks, from arrows

**Tree [4.1.7.8.2-O](../../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../../README.md) › [4.1.7.8 the two-target test](../README.md) · also at 3.4

![A ledge, a ramp and the ground, with a post at the top and at the foot of the ramp. On the ledge four arrows point the same way. On the ground the arrows are staggered and sweep past the post. Below, bars: the ledge at rest brings its post 5 turns a second, the ground at rest 4, too few, the ground running 5](figures/ma1_two_posts.png)

*Picture:* a post at the edge of the ledge sees the arrows turn five times a second. The ramp is the same at every moment, so it can't add or lose a turn. The post at its foot must see five as well. But clocks on the ground are slower, and a thing at rest there would bring only four. A thing that runs brings more, because its arrows are staggered and sweep past. **So it runs, just fast enough.** That is the road of most ticks.

**What this is.** [The page before](../4_1_7_8_1__height-in-the-count/README.md) assumes that a thing left to run takes the road on which it counts the most ticks. Does that follow from quantum arrows, which turn with the ticks and add over the roads? **In part.** For the roads used there it comes out exactly, in Lean, once one more quantum rule is named:

> **The crowd rule** (proposed, **[under review](../../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted)**).
> **Arrow.** A thing has an arrow at each place and moment, read against the zero there.
> **Alike.** Take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there.

This page was written with an older wording, without links: *a thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it*. [4.1.7.11](../../4_1_7_11__crowd-rule-link-by-link/README.md) shows that on a level, read from zeros that fit, the two are the same. So everything below stands for arrows read from such zeros, on each of the two levels by itself, and *all alike* is meant so.

It is not an axiom, and nothing adopted rests on it. The physics is known. The main file is [`Lean_4_1_7_8_2__MostTicksFromArrows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8_2__MostTicksFromArrows.lean). Parent: [4.1.7.8](../README.md).

> **Names:** an *arrow* is quantum theory's phase. A *crowd* here has an arrow at every place of a level; on [3.4.2.3](../../../../3__quantum/3_4_2__quantum-action/3_4_2_3__middle-of-a-crowd/README.md) and [4.1.7.5](../../4_1_7_5__near-zigzags-decide/README.md) the word is used a little differently. A *post* is one place, watched as time goes by. *γ* is the time that one of the thing's own ticks takes on a leg.

## 1. How it works

**What rests on what.** The pieces stand on three floors:

| Floor | Piece | In Lean |
|---|---|---|
| Ground | ***Arrow:*** a thing has an arrow at each place and moment | the crowd itself, `crowd : V → K`, as read from zeros that fit |
| First, side by side | ***Alike:*** all alike for whoever goes along | `AllAlikeForWhoRunsAlong`, which takes a crowd and a leg, no count and no turn |
| First, side by side | ***Tick:*** along the road that a thing goes, its arrow turns with its own ticks | `TurnsAnArrow` and `TurnsWithTheTicks`, which take the turn and the count, and don't ask that arrows be alike |
| Second, on both | **A thing runs only balanced roads,** and so the most ticks and the two targets | `arrows_run_only_balanced_roads`, which takes both, and with them that the arrows of all roads down the ramp add |

Both pieces on the first floor need arrows, and neither needs the other. Arrows that all point one way and never turn keep *Alike* and not *Tick*. Arrows that turn with the ticks, but start out pointing every which way from place to place, do the reverse (both by hand). The ground floor is put in too, and is under review with the rule. No adopted text on [the axioms page](../../../../../docs/AXIOMS.md) gives a thing arrows. The nearest are axiom 2b, by which each point has a turn and a size of its own, and claim C161, which reads a cell's value now and before as one arrow. By core result 2.9 such values are complex. But those are a point's, and a point isn't a particle. A proposal under review, *an event's action turns the arrow*, is close to *Tick*. For whole ticks it would give it, if a tick is an event, which is open. For shares of a tick it wouldn't, so the two are kept apart.

| Step | Picture | Equation | Standing |
|---|---|---|---|
| All arrows alike for whoever goes along | a field of clocks set alike; seen from the ground, if it runs, they are staggered | crowd(event + step) = crowd(event) for a step that takes the runner no time | ***Alike,* under review** (`AllAlikeForWhoRunsAlong`) |
| Along the run the arrow turns with the ticks | the hand goes round | turned by count(tick) for each own tick | *Tick,* under review. Allowed in [the test](../README.md#3-what-may-be-used), and no part of the crowd rule (`TurnsWithTheTicks`) |
| At a post | a running crowd brings more turns | turns in a time t: count(tick)·γ·t (`crowd_turns_at_a_post`) | follows |
| Down the ramp the arrows of all roads add | each road brings the turn of a moment ago | sum turned = turned sum (`turning_is_kept_down_the_ramp`) | allowed in the test |
| So | both posts see the same | count(high)·γ(high) = count(low)·γ(low) (`arrows_run_only_balanced_roads`) | follows, exactly |

No road is picked by hand. It makes no difference which roads the ramp has, how many, or how much each counts. A tick doesn't have to turn the arrow far. The counts at the two levels may be any two numbers.

## 2. Result

| Question | Answer |
|---|---|
| Do the allowed pieces do it alone? | **No.** Turning and adding don't say what a *running thing* is. They need a start (by hand) |
| With one more rule, that has no height, no falling and no choice of road in it? | **Yes**, the crowd rule. It speaks of one level at a time |
| Is it the old assumption in other words? | No in what it says: it compares no roads. In strength the two match: for these roads there is such a crowd exactly when the road is balanced |
| Only in a limit? | No limit of large turning. But the crowd is endless, with one exact speed, which is an idealization |
| A circle? | No. That high clocks run faster isn't used, nor that things fall |
| Balance, or most? | The arrows give **balance**. For these roads the two are the same: `counts_the_most_if_and_only_if_balanced` |
| Do the two targets come out on balance alone? | **Yes**, `both_targets_met_on_balance_alone`; and from the crowd rule, `both_targets_met_if_things_run_as_crowds_of_arrows` |

**Balanced is the better word.** On long roads known physics gives only a balanced count and not always the most.

**What is gained and what isn't.** It is a trade, one assumption for one. The old one compares roads and says which is taken. The new one says only what a running thing is, and the road follows. It covers the roads of the page before: level, ramp, level. It doesn't say *where* a thing is found, and it isn't shown for every road.

**Why a thing speeds up on its way down.** Read the balance the other way. Give it that clocks run slower below, and a thing left to run must go faster below (`runs_faster_where_clocks_run_slower`). It compares no roads. It keeps its turning. Why clocks run slower below stays open: falling and slow clocks are tied together, and one of them still has to be measured.

## 3. Ticks as the action

For a thing left to run, its action is minus its mass (times c²) times its own ticks. That is known. So the most ticks is the least action, and one amount per tick is both the action and what turns the arrow. Height needs no action of its own, because it is already in how fast the ticks come.

This joins on to [3.4.2.2](../../../../3__quantum/3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md). There, light meets water: the surface is the same all along, so it can't take a push along itself, and the push along the surface is the same before and after. Here the ramp is the same at all moments, so it can't take a push along *time*. The push along time is count·γ, the turns at a post, and it is the same before and after. Two limits: most and least are true for short roads and give way to balance on long ones, and a thing that is also pushed by something else, as a charge is, has more in its action than ticks. The joining is by hand.

## 4. The tries

Set down beforehand: a pass needed the allowed pieces alone; a part pass, one more rule that says nothing of height, falling or which road is taken and does more than repeat the assumption; and a circle, a limit or a second rule was a fail.

1. **Add one arrow for each moment of setting off.** Known as the sum over paths. The arrows line up at the right moment, but only near it: four times the turning halves the width ([checks](checks_output.txt)). It takes a limit, and a rule that things go where arrows line up. **A miss.**
2. **The crowd and the ramp,** above. Exact. **A part pass.** In the check, ramps drawn at random all give the speed of the road of most ticks, six tenths of light's speed.

*A wording that didn't hold up:* said of things at rest alone, the rule is shorter: all arrows point the same way. Things that run then follow (`alike_for_who_runs_of_alike_at_rest`), but only if every observer reads the same arrows off the whole crowd, and 4.1.7 assumes that for the mark of a step only. That would be a second new rule. So the rule is stated for things that run.

## 5. Checks

- **Not hollow:** every balanced road has such a crowd (`arrows_run_every_balanced_road`), and all the assumptions can be met at once (`assumptions_hold_together`). The arrows there are dual numbers, the simplest that turn by every share of a tick in fractions. They never come round, so they aren't the usual ones. The theorems hold for the usual ones as well.
- **Broken copies fail:** with a ramp that changes from moment to moment the proof no longer compiles; nor does it if the arrows of a running thing are alike along the wrong moments. (Tried by hand.)

## Known vs new

| Piece | Status |
|---|---|
| A wave keeps its frequency where nothing changes in time | Known |
| A thing's clock and its wave stay in step, and so the road of a wave and the road of least action agree | Known: de Broglie, 1923 and 1924. From general knowledge, not looked up here |
| Action as mass times own time | Known |
| On whole ticks and fractions, with any roads down the ramp, exact, in Lean without real numbers or choice, and joined to the two-target test | Ours at most in form. Not searched for in print |

## Assumptions

- ***Arrow,* proposed and under review:** a thing has an arrow at each place and moment. Everything below rests on it.
- ***Alike,* proposed and under review:** all arrows alike for whoever goes along, read from zeros that fit. Relatives are put in elsewhere as well: the smooth start of [4.1.7.5](../../4_1_7_5__near-zigzags-decide/README.md), and the even crowd of [3.4.2.3](../../../../3__quantum/3_4_2__quantum-action/3_4_2_3__middle-of-a-crowd/README.md) (for slow things and straight pulls). *An idealization:* a crowd over all places has one exact speed. A real thing's crowd is wide but bounded, with a small spread of speeds.
- **Allowed in the test:** *Tick,* under review too: a tick turns the arrow by a set amount, here also by shares of a tick. And arrows from different roads add.
- **From 4.1.7:** its four assumptions.
- **How arrows meet height:** the arrow turns with the count at its height. A road down the ramp multiplies an arrow by one fixed number. On the ground there is one crowd with one speed. Both posts go by one time.
- **As on the page before:** the ramp is the same at every moment. Here that is asked of every road down it, and said from zeros that fit on each level.
- Something arrives: the arrows at the foot don't add to nought.
- For the two targets: things fall as measured, and the neutron's arrow counts ticks as a clock does, which is put in by hand and [disputed](../README.md#3-what-may-be-used).

## Future work

- How near the balance holds for a bounded crowd with a small spread of speeds.
- A reason why the arrows of a thing left alone come to be alike.
- Which rule takes one from the turning at posts to where a thing is found.
- How the rule goes with the adopted reading that a particle passes from point to neighbour.
- How nearly the rule holds on finitely many points (axioms 1a and 2a). On [4.1.7.11](../../4_1_7_11__crowd-rule-link-by-link/README.md) it can be said there, but for few speeds. How an arrow at one place is compared with one at another, open here before, is settled on a level there.

## Files

- Lean: [`Lean_4_1_7_8_2__MostTicksFromArrows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8_2__MostTicksFromArrows.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_8_2__MostTicksFromArrows.lean).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the two tries, with ordinary computer numbers, about two seconds.
- [`figures.py`](figures.py) → [`figures/`](figures/): ma1.
