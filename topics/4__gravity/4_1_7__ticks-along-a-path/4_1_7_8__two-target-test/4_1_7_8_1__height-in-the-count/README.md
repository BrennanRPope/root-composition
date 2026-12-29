# Height in the count: the road with the most ticks

**Tree [4.1.7.8.1-O](../../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../../README.md) › [4.1.7.8 the two-target test](../README.md)

![A stone on a ledge, a ramp and the ground below. Up high clocks run faster, so waiting wins ticks. Setting off late means hurrying, and hurrying loses ticks. Below: the ticks of the whole trip against the moment it sets off, a hill with one top where the two just balance](figures/hc1_most_ticks.png)

*Picture:* a stone goes from the ledge to a mark on the ground, and has to be there by a set time. Waiting on the ledge wins ticks. But then it must hurry, and a hurried clock loses ticks. The most ticks is where the two just balance. So how fast falling things go tells how much faster clocks run up high.

**What this is.** The smallest change found that lets the count of ticks hear the height, tried on [the two-target test](../README.md). It is one assumption:

> **Most ticks.** Of the roads open to it, a thing left to run takes the one on which it counts the most ticks.

With it, both targets of the test are met in Lean. The assumption wasn't among the test's allowed pieces, so this alone was not a pass. [The next page](../4_1_7_8_2__most-ticks-from-arrows/README.md) gets it, for these roads, from a rule about arrows that is proposed and [under review](../../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted). The physics is known. The main file is [`Lean_4_1_7_8_1__HeightInTheCount.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8_1__HeightInTheCount.lean). Parent: [4.1.7.8](../README.md).

> **Names:** a *level* is one height. *γ* is the time that one of a thing's own ticks takes on a leg; in Lean its ratio between two legs is the *dilation*. *g* is how fast things fall.

## 1. How it works

Take one road: along a high level, down a ramp, along a low level. Begin the same descent a little later. Only the two level legs change.

| Step | Picture | Equation |
|---|---|---|
| A little later | the high leg gets longer, the low leg must be run faster | total = count(high leg) + count(low leg) |
| At the most, it is level | what the high leg wins, the low leg loses | count(high)·γ(high) = count(low)·γ(low) (`most_ticks_balance`) |
| Read it for the clocks | the high clock is ahead by just what falling adds | count(high)/count(low) = γ(low)/γ(high) |
| Put in how things fall | falling through h makes a thing's ticks longer by g·h/c² (its speed squared grows by 2·g·h) | count(high)/count(low) = 1 + g·h/c², to first order (`gain_of_clock_is_fall_rate_times_height`) |

Here count(high) is what a clock counts in one tick's wait at that level. Light bends at a water's edge by a like balance: there the crossing point is slid along the surface, here the descent is slid along time. The balance is one argument for all heights, with no layers, no limit and no square root.

## 2. Result

| Target | Result |
|---|---|
| Clocks (G5) | met, `clock_target_met` |
| Neutron (G13) | met, `neutron_target_met` |
| Both from one count | met, `both_targets_met_if_things_take_the_road_of_most_ticks` |

## 3. Is it the answer in other words?

No. The assumption names no height, no clock rate and no g. Alone it gives no gain. It says that clocks and falling go together: if clocks ran alike at every height, nothing would speed up by falling (`no_gain_no_fall`). The size then comes from how things are seen to fall.

What it doesn't do: say **why** things fall, or why clocks run faster up high. It ties the two together, so that one of them, measured, gives the other.

## 4. What it costs

- A road may be compared with other roads between the same ends.
- Anything left to run carries the count, not only a clock.
- The most ticks is what decides. Here only the moment of the descent is varied, and the most is truly the most there. For long roads, such as orbits, known physics says only that the count is balanced.

It joins on to what is there. [4.1.7.2](../../4_1_7_2__straight-path-has-most-ticks/README.md) proves that a straight path has the most ticks and leaves open why a thing left alone should go there. [3.4.2.2](../../../../3__quantum/3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md) assumes a near relative, that a path of its own leaves no push over at its events.

## 5. Why nothing smaller

None of the pieces on record gives the dependence on height without a change.

| Piece | Why it doesn't do |
|---|---|
| [4.1.7](../../README.md) and its pages | a mark hears the step alone, so height never enters |
| [3.4.2.3](../../../../3__quantum/3_4_2__quantum-action/3_4_2_3__middle-of-a-crowd/README.md), the middle of a crowd of arrows | nearest; could stand in for slow things, but brings its own put-ins, and what height adds is by hand |
| Core result 2.8 | how strongly a mass slows clocks is put in |
| [4.4.29.24](../../../4_4__time-study/4_4_29__the-hunt/4_4_29_24__the-critics/README.md) | writes the clock into the neutron's equation |
| [4.4.29.25](../../../4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md), light sent up and down | needs three: energy has weight, light's energy goes with its turns per tick, nothing is lost round a loop |
| [4.2.1](../../../4_2_1__general-relativity/README.md), space flowing like a river | two assumptions |
| A falling observer counts as one of 4.1.7's observers | works in known physics, but needs more: flat frames that fall, held clocks as bent paths, a meaning for "held at two heights", and a second line of space for the neutron |

## 6. Checks

- **Not hollow:** some count and some falls keep all the assumptions at once (`assumptions_hold_together`). That count is built to fit and is no evidence for the assumption.
- **Broken copies fail:** with things falling twice as hard, the proof no longer compiles; nor does it with the top of the neutron's window lowered from 223.98 to 223.70 rad, just below the 223.78 rad that comes out. (Tried by hand.)
- **By hand:** that the ramp's own ticks are the same whenever the descent begins; that roads with fewer ticks than the straight run exist (add bends).

## Known vs new

| Piece | Status |
|---|---|
| A freely falling thing takes the path on which its own clock reads the most | Known: Einstein's geodesic rule |
| What that says about clocks and falling | Known: The Feynman Lectures on Physics, volume II, sections [42-6 and 42-8](https://www.feynmanlectures.caltech.edu/II_42.html) |
| The proof on whole ticks and fractions, in one global step, with both measured numbers read from it, in Lean without real numbers or choice | Ours at most in form. No search for earlier proofs of that form was made |

## Assumptions

- **Most ticks** (`TakesTheRoadOfMostTicks`). With arrows as on [4.1.7.8.2](../4_1_7_8_2__most-ticks-from-arrows/README.md) it follows from the proposed crowd rule, under review.
- **Measured:** things fall at the rate g, taken as even over all heights as the clock target has it, to first order in g·h/c² (`ThingsFall`). An even pull at every height, however great, is the target's own model and not the real Earth.
- **Being held costs nothing:** a ledge or a ramp that holds the thing up adds no ticks and takes none.
- **How the count is made:** it hears a height and a step. It hears no moment, so the descent may be slid.
- The rest is in [the test's tables](../README.md#3-what-may-be-used), with the disputed reading of the neutron as a clock.

## Future work

- Most, or only balanced? One statement of balance for this page, 3.4.2.2 and long roads.
- The balance where the pull isn't even.
- Why clocks run slower lower down, which would leave nothing here to be measured.

## Files

- Lean: [`Lean_4_1_7_8_1__HeightInTheCount.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8_1__HeightInTheCount.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_8_1__HeightInTheCount.lean).
- [`figures.py`](figures.py) → [`figures/`](figures/): hc1.
