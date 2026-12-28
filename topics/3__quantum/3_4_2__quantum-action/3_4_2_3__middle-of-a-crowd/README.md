# The middle of a crowd of arrows keeps the tick

**Tree [3.4.2.3-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.4 Path sums and the classical limit › [3.4.2 quantum action](../README.md) · also at 4.1.7

![Left, small arrows end to end: a ring, a long orange bend, a second ring, and one blue arrow from the middle of the first ring to the middle of the second. Right, a crowd of arrows at six ticks, going up and down like a ball, wider each time, with a blue dot at its middle](figures/mc1_middle.png)

*Picture:* on the left, one arrow for each place that a path could go through, end to end. Most go round in rings. On the right, a crowd of arrows is thrown up like a ball. It spreads, and **its middle is where the whole-number tick says, at every tick.**

**What this is.** [The page before](../3_4_2_2__balance-of-pushes/README.md) had to assume that a path of its own leaves no push over at its events. Here that is traded for a start that speaks of no later event: a crowd of arrows that starts even about what the clocks show, and a thing's place read as the middle of its crowd. Then no push left over comes out at every later event, for slow clocks and straight pulls. It is exact, on whole numbers, for any net of clocks, and proved in Lean. The turn needn't be large. How many middles there are is another matter ([section 3](#3-what-a-middle-is-not)). The physics is known: the middle of a crowd moves like a thrown thing. No axiom is added. The main file is [`Lean_3_4_2_3__MiddleOfACrowd.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_4_2_3__MiddleOfACrowd.lean). Parent: [3.4.2](../README.md).

> **Names:** *event*, *leg* and *push* are as on [3.4.2.2](../3_4_2_2__balance-of-pushes/README.md). A *crowd* has an arrow for everything that the clocks could show together. It is *even about* a place if it is the same on both sides, once its *slant* is taken off: the steady turning from place to place that a crowd has when it moves. That place is its *middle*. See [NAMING-COLLISIONS](../../../../docs/NAMING-COLLISIONS.md).

## 1. All histories at once

3.4.2.2 has one exact line for what a change does to the action. Where no push is left over at the events that may move, it reads A(balanced + change) = A(balanced) + A(change). Every history with the same ends is the balanced one and a change. So add all their arrows:

> **All histories together are the balanced one's arrow, times one fixed number** (`all_histories_together_turn_as_the_balanced_one`).

The number knows neither the ends nor the balanced history. It holds on any finite net, with a steady pull at each event if there is one. No turn has to be large, and pushes that balance up to whole rounds will do. *Shape:* the crowd of histories is always the same hill of arrows, set down at the balanced one.

**The same line serves the other side.** If each change costs more than nought by itself, the balanced history is the one of least action (in Lean on 3.4.2.2; check E5 counts it out for one thrown ball). That least action is *most ticks* for a slow clock is the known reading, by hand: its ticks are the time, less half its steps squared, plus what height adds. It isn't in Lean here. *Relativity reads that a change costs something. Quantum theory reads that what it costs is the same wherever one is.*

This says how the total turns. It doesn't yet say where the clock is.

## 2. What "goes" could mean

**First try, a miss: where the sum over the paths through a place is largest.** By the same line the sum has one size **for every place** (E2). It singles out nothing. On the light-speed zigzags of [4.1.7.4](../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md) the largest sum even goes through a place far off the straight path (N5).

**Second try: the paths near one path give the whole sum.** This is the known story, and it works nearly.

| Units of action to a whole turn | Places that agree to a quarter turn | Window that gives the whole to 5 percent, either way |
|---|---|---|
| 64 | 9 | 7 |
| 256 | 17 | 14 |
| 1,024 | 33 | 28 |
| 4,096 | 65 | 55 |

If each unit of action turns an arrow four times as far, a quarter as many units make a whole turn, and the spread halves (N1). It finds the right place on bends too: light into water, the longest route at a tight mirror, and the most ticks of a clock (N3). But it is never exact, its window has to be faded by hand, and it needs a large turn.

*A miss on the way:* arrows line up at other places as well, where the push left over is a whole turn from each place to the next (N2). That is the grating of 3.4.2.2.

**Third try: a crowd with a middle.** Take a crowd that is even about what the clocks show, slanted by the step they have just made. That is what a tick starts from too: a reading and a step.

> **After any number of ticks the crowd is even about what the clocks show then, slanted by the step they have just made** (`middle_of_crowd_keeps_tick`).

The start speaks of no later event. That no push is left over *there* comes out. What is proved is that the clocks lead to *a* middle, not that there is no other.

*Why.* One tick at a time. Near a tick that the clocks keep, the cost of a tick is that of the kept tick, that of the change by itself, and two slants: the step made now, at the far end, less the step before, at the near end (`tickAction_add_add`). The balance of pushes is just what turns the one step into the other. So the crowd is at every tick **the same crowd left at rest, carried along** (`crowd_set_off_is_crowd_at_rest_carried_by_tick`). That holds for a crowd of any shape. And at rest, with no rest of the clocks to push it, a crowd that is even stays even (`even_crowd_at_rest_stays_even`).

*Shape:* the crowd changes its shape as it would at home, and rides along.

## 3. What a middle is not

- **It isn't yet where the clock is found when someone looks.** Two hills, one on either side, have a middle with nothing in it. "The clock is there" also takes a narrow crowd, and a rule for what is found, which isn't given here.
- **It isn't always one place.** A crowd that sits on one single place is even about it with any slant at all. So every ticking path that starts there is its middle. From one place alone no path is picked out, as [4.1.7.5](../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_5__near-zigzags-decide/README.md) found too. A crowd that is the same everywhere is even about every place.
- **On some rings it says little, because crowds can vanish there.** A crowd that is nought everywhere is even about every place too. On two places, with half a turn for each unit of action, the crowd 1, 1 is gone after one tick (worked in the test file). On a ring with an even number of places a tick takes half of all kinds of crowd to nought (E6).
- **On an even number of places there is never just one.** A mirror cuts such a ring at two places. So every middle has a second one half the ring away, for each clock.
- **With a turn that comes home too soon, every place can be one.** Lean asks only that the turn comes home after all the places. If it does so sooner, a tick can make crowds alike that weren't. With a turn that is one everywhere, one tick makes all arrows alike (in the test file).

**Where it seems to be as the picture shows (open in Lean):** the ring has an odd number of places, the turn comes home for the first time after all of them, and arrows are of the usual kind. Then a tick can be undone. So no crowd vanishes, and it has as many middles after a tick as before, each counted with its slant. Places alone won't do: a crowd on one single place has one place as its middle, with every slant, and after a tick it has every place, each with one. *Why, by hand:* go back over the same tick with every turn the other way round. The arrows from any other place add up along an even surface, with a push that is no whole turn, so they cancel (step 9 of 3.4.2.2), and what is left is the crowd one began with, times the number of places for each clock. For one clock E6 tries it exactly. It isn't proved in Lean.

## 4. Where it is only near, and what is put in

- **A pull that isn't straight.** The middle strays from the tick a little, and four times the turn cuts that to a quarter (N4: 0.0217, 0.0054, 0.0013). So near a real mass, where the pull bends, it is near and not exact.
- **Near light speed** a step's ticks aren't a square, and the line of section 1 stops. There only the waiting crowd is shown to go straight, on tiles (4.1.7.5).
- **The mass is put in:** how far one unit of action turns the arrow. It sets how sharp the crowd is. On an odd number of places, with a turn that first comes home after all of them, it doesn't set where the middle goes. One part comes out by itself, by hand and in E5: K equal parts that move together turn their arrow K times as fast as one part, because actions add. So bigger things have sharper paths.

## Was it a circle?

- **Is balance hidden in the start?** No. The start has a reading and a step, and the proof uses the tick only at the events in between. The other way round, a middle one place off or a slant one step off fails at every tick tried (E3, E4: on 31 and 7 places, with a turn that first comes home after all of them).
- **Is the slant chosen to fit?** Yes, in the sense that a clock's first step is: it says which way the crowd is thrown.
- **Is an assumption gone?** No, it is traded. "A path leaves nothing over at its events" goes. In its place stand that a thing's place is read as the middle of its crowd, and that the crowd starts even about its reading, slanted by its step. Quantum theory's two rules, that action turns arrows and that arrows add, don't have those. *What is gained:* the start no longer speaks of later events, and both sides then rest on one line.

## What it could become

- **Clocks near light speed.** A line like that of section 1 for ticks and not for squares.
- **A step that picks the sizes of turn.** Nothing here says how far a unit of action turns an arrow.
- **From the middle to what is found.** With odds as the square of the arrow, the average of what is found would be the middle, for a crowd that is even. That takes a rule for looking.

## Assumptions

- **Put in by hand:** the action turns the arrow, arrows of different histories add, and every history counts once. This is quantum theory's own rule.
- **Put in by hand too:** a thing's place is read as the middle of its crowd, and the crowd starts even about what the clocks show, slanted by the step they have just made.
- **Slow clocks:** a step counts by its square.
- **Straight pulls:** each clock is pulled by strength times gap, equally from both ends, and may have a rest. All clocks have the same mass.
- What clocks show are whole numbers on a ring of places, and as many units of action as the ring has places turn an arrow once round. A crowd goes round the ring as well.
- In section 1 a history with its pushes balanced at the free events, up to whole rounds, has to exist. If there are several, it holds for each. The fixed number may be nought.
- In section 2 the crowd may come to nought too, and may have more middles than one. Lean asks only that the turn comes home after all the places, and not that it does so no sooner. One middle, and no crowd lost, is what the trials show on odd numbers of places with a turn that first comes home after all of them ([section 3](#3-what-a-middle-is-not)).
- The checks E1 to E3 and E6 also have a tie to a partner that never moves. That isn't one of the clocks in the Lean statement.
- Nothing is added to [the axioms](../../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| The sum over paths, and that paths near the balanced one decide it when the turn is large | Known: Dirac 1933, Feynman 1948 |
| For actions made of squares, all paths together are one path's arrow times a fixed number | Known: Feynman 1948 and textbooks. On an odd number of places, [Kocia, Huang and Love](https://arxiv.org/abs/1612.05649) (read in extracts). The fixed number is then a quadratic Gauss sum, which is nought on some even rings |
| The middle of a crowd moves like a thrown thing, exactly where pulls are straight | Known: Ehrenfest 1927; for the oscillator called well known in [Lin 2002](https://arxiv.org/abs/quant-ph/0208106) (read in extracts) |
| A crowd that is set off is the crowd at rest, carried along | Known: how a free step looks to someone who moves along; on a finite ring, that a step made of squares takes a shift and a slant to a shift and a slant |
| Arrows that also line up a whole turn off | Known: the grating |
| Both, for any net of clocks on whole numbers, from the line that makes the tick a balance of pushes, in Lean without real numbers or choice | Ours as statements and proofs, short. Not searched for in print beyond the sources above. Not new physics |

Sources without a link are cited from general knowledge.

## Set down before the trials

**Yes:** one meaning of "goes", said without balance in it, gives the path with no push left over, straight or bent. **No:** under every meaning the clock goes elsewhere, or nowhere in particular. **Miss:** only in a limit, only for a straight path, only for one side, or the start already had the answer in it. The guess was that a large turn would be needed and that the third try would add little.

*How it came out:* the third try is the one that is exact, and it needs no large turn.

## Files

Lean, with no real numbers and no choice: [`Lean_3_4_2_3__MiddleOfACrowd.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_4_2_3__MiddleOfACrowd.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_3_4_2_3__MiddleOfACrowd.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), about 20 seconds. E1 to E6 are exact, on rings of places, with arrows as numbers modulo a prime. E1 and E4 try the Lean statements from their plain words. N1 to N5 use ordinary computer numbers. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) mc1. Its right half is drawn from the theorem, a smooth hill that spreads freely, set down where the tick goes, and not worked out on a ring. It shows the arrows as seen by someone who rides along with the middle.
