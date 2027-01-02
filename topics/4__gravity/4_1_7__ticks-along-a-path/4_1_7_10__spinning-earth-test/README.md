# The spinning-Earth test: one count of ticks, taken round a loop

**Tree [4.1.7.10-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.3

![Clocks go round the Earth both ways; a neutron's two roads go round nine square centimetres on a table that turns with the Earth. One rule for what is left over: twice the spin times the area over light's speed squared. Below, what was measured as a share of what the count gives: clocks 1.06 in a band of a quarter, neutrons 1.03 in a band of five in a hundred, with two earlier readings of 1.05 and 1.14 outside it, atoms 1 to about one in ten thousand](figures/se1_two_loops.png)

*Picture:* walk round the edge of a turning roundabout. Seen from the ground, you cover more ground going with the turn than going against it. More ground, fewer ticks.

**What this is.** An acceptance test: a test that rests on measurements, with pass and fail set down before anyone tried to pass it. Clocks flown east and west round the world came back apart (relativity). The same spin turns a neutron's arrow when its two roads go round an area (quantum theory). One count of ticks, the count of [4.1.7](../README.md), has to give both. **The test is passed,** with nothing added to the count and no rule about spin. The physics is known, a pass was expected, and nothing here is a new prediction. The main file is [`Lean_4_1_7_10__TicksRoundALoop.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_10__TicksRoundALoop.lean).

**What it doesn't show,** before anything else:
- *Two of the neutron's three readings miss.* The one judged is the last. The two before it fall outside the window ([section 3](#3-the-measurements-and-pass-or-fail)).
- *Straight legs only.* The proof is for roads made of straight legs, as many as one likes. It isn't yet for smooth curves.
- *A hidden "now" gets through.* If the whole universe had one true "now", at rest against the stars, with clocks slowed by moving through it, every number here would come out the same. Nothing measured on this page denies it. Only the adopted reading [*a hidden order*](../../../../docs/AXIOMS.md) does: of two steps far apart, neither is first.
- *Two things are assumed and not explained:* why a tick turns the arrow, and why spin is judged against the stars.
- *Arrow* and *Tick* are put in, for the neutron and the atoms: a thing brings an arrow along each of its roads, and carried along the road it turns with the thing's own ticks. No adopted text gives a thing arrows. *Arrow* is the first half of the crowd rule, and *Tick* stands beside that rule. Both are [under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted), so the quantum half of the pass rests on them. The clocks' half doesn't.
- *That the arrows are alike isn't tested.* The second half of the crowd rule, *Alike,* isn't used.

> **Names:** *tick* is as on [4.1.7](../README.md), one step of a path's own count. An *arrow* is quantum theory's phase. A *leg* is a straight piece of a road. The *way-round part* of a count is half of what it makes going back less what it makes going forth.

## 1. The statement

> **Go once round on a spinning thing, and your count of ticks, against one who stayed and beyond what your speed over the ground costs, is off by twice the spin times the area you went round, over light's speed squared. The sign says which way round you went.** A clock shows it as time, and a neutron as a turn of its arrow.

- **Clocks:** two sent opposite ways, at the same pace, differ by 4·Ω·A/c². Once round the equator, 2·Ω·A/c² is 207 billionths of a second.
- **A neutron:** its two roads together make one loop, so they come back 2·Ω·A/c² apart, times the m·c²/h turns that its arrow makes in a second. Here that is about a quarter turn.

*Why.* Seen from where nothing spins, the goal of a leg moves on while the leg is run. **The spin adds to the square of the leg's length four times the triangle that the leg makes with the axis, times the sine of the turn.** Going back, it takes the same away. All else is the same both ways, and drops out.

In Lean:

| Step | Theorem |
|---|---|
| The square of a leg's length, exactly, for a turn of any size | `distance_square_of_carried_leg` |
| Back less forth, times back and forth together, is four times the sine times twice the triangle, over c². Exact | `back_less_forth_times_sum_equal_four_times_sine_times_swept_area` |
| **The way-round part of any road of straight legs is twice the spin times the area, over c², with the leftover stated** | `way_round_part_near_twice_spin_times_area` |
| The area of a loop is the loop's own, wherever the axis is | `area_round_of_loop_is_same_wherever_axis_is` |
| Two clocks sent opposite ways | `clocks_sent_opposite_ways_differ_by_four_times_spin_times_area` |
| One neutron, two roads that part and meet: the same theorem, for the loop they make | `gap_of_two_roads_near_twice_spin_times_area` |
| A count that reads the same both ways, such as a hill's, has no way-round part | `rule_that_is_same_both_ways_has_no_way_round_part` |

**The leftover.** It has two parts: how slow the ticks are, times the area, and how *uneven* the pace is, times the area swept from the axis. Both follow from the speeds, and from how little forth and back differ on a leg (`even_pace_of_even_speed`). That difference goes by the speeds too, but this is worked out in the checks and not in Lean. For the three measurements below it is 5 millionths of the count or less ([checks, part 1](checks_output.txt)).

**One rule or two look-alikes?** One, in the working: the clock's and the neutron's theorems are one theorem, used twice. No measurement here can tell it from two rules that happen to agree.

## 2. What goes in

| Piece | What backs it |
|---|---|
| The ticks of a straight leg: time squared less distance squared | assumed on [4.1.7](../README.md); measured for ions to 5 parts in 10⁹ (goal L5 of [Reality Check](https://github.com/BrennanRPope/reality-check)) |
| Legs come in whole ticks, forth and back | assumed on 4.1.7. That such roads come near every shape isn't proved; one is shown (`assumptions_hold_together`) |
| Distances in space by Pythagoras | put in: 4.1.7 has one line of space |
| Turning a corner costs no ticks | assumed on [4.1.7.1](../4_1_7_1__bent-paths/README.md), and borne out by muons in a ring |
| **Not spinning means not turning against the stars** | **put in. The atoms check it; why it is so isn't explained** |
| *Arrow:* here, a thing brings one along each of its roads | put in, [under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted). It is the first half of the crowd rule, which has an arrow at each place. That isn't asked here. [4.1.7.8](../4_1_7_8__two-target-test/README.md) and [4.1.7.9](../4_1_7_9__level-ground-test/README.md) rest on both |
| ***Tick:*** carried along the road that a thing goes, its arrow turns with its own ticks, m·c²/h times a second | **put in, under review, on top of the row above; why isn't explained** |
| Arrows from two roads add | put in (quantum theory's rule) |
| **Crystals and lasers add nothing uneven of their own to the arrow** | **put in. For atoms it is disputed whether the arrow counts ticks at all**, or shows how they move against the laser light (Wolf et al. 2011, on [4.1.7.8](../4_1_7_8__two-target-test/README.md#3-what-may-be-used)) |
| The neutron goes as fast on one road as on the other | to first order: the spin pushes sideways only |
| How height speeds up a clock, and the flights' logs | unproven here: the clocks' authors' own sum, by general relativity, taken as printed |
| The spin, the latitude, the areas | astronomy, maps, the size of the devices |
| **How the leftover goes with spin and area** | **may not be put in** |

## 3. The measurements, and pass or fail

The windows were set, and read by a reviewer, before the try. The numbers were already in print, so the outcome wasn't a secret. What the test can do is turn away the rivals.

| Line | Measured, as a share of the count's | Window | |
|---|---|---|---|
| **1. Clocks flown round the world,** west less east, with height taken off | 1.06 | 0.76 to 1.24: two error bars, the flights' logs included | met |
| **2. A neutron's two roads** round 8.864 cm², 94.6 degrees, the last of three readings | 1.029 | 0.95 to 1.05: what a beam a tenth of a degree off the plumb line would do | met |
| **3. Cold atoms,** two axes round 11 cm² | off by 0.002 and 0.012 in 221.6 radians | 0.027 radians, three printed error bars | met |
| **4. Derived:** the way-round part is a theorem, before any number goes in | | | met, for straight legs |
| **5. One count:** lines 1 to 3 read the same sum | | | met, by the working. The atoms' forecast uses the formula in the checks, not in Lean |
| **6. Table only:** nothing but section 2's pieces, nothing adjusted | | | met |

**The neutron's other two readings miss.** The 1980 paper prints three, each time set beside the same 91.92 degrees:

| Reading | Share of the count's | |
|---|---|---|
| 104.4 ± 0.4 degrees, from the counts divided by the beam's strength, which was measured apart with one road blocked and then the other. The authors call its many steps its most serious trouble | 1.136 | outside |
| 96.8 ± 0.2, with the phase measured directly. The shield kept the device from turning full circle | 1.053 | outside, by a hair |
| **94.6 ± 0.3,** after the shield was changed so that the device could turn full circle | 1.029 | **judged: inside** |

The last was named as the one to judge before the try. All three were known by then, and so was where each falls against the count, so the choice wasn't blind. The reason for it: it is the authors' newest, taken without the limits they name for the first two. It is also the closest fit. All three are high, and they came down as method and device got better.

**How sharp each is.**
- *Clocks:* blunt. They would show an effect that is off by more than about a quarter, if the authors' correction of their clocks is right. The simple treatment of the same clocks gives 0.84, which passes. The first analysis gave 0.64 ± 0.34, which wouldn't.
- *Neutron:* to about 5 in 100. By its own printed error of 0.3 degrees it would miss by nine error bars. That error is the fit's alone: the authors say that a tilt of a tenth of a degree gives a false 4.4 degrees.
- *Atoms:* to about 1 in 10,000. The atom's mass drops out, so they don't check how far a tick turns the arrow. The neutron does.

## 4. The rivals

![A table of eight rivals against the three measurements. The count gets through all three. Seven rivals are caught by at least one: no spin effect, half, twice and a hill by all three; old time with new waves only by the clocks; an arrow deaf to spin by the neutron and the atoms; spin counted against the Sun only by the atoms. A true now at rest against the stars gets through](figures/se2_count_and_rivals.png)

The test would have been void if one of the first seven had got through all three.

- **A hill** (ticks that go by place only) can leave clocks apart after a loop, since time was spent high up. What it can't do is tell the two ways round apart. The flights weren't one road flown both ways, only much alike: with height taken off, −203 and +94 billionths of a second are left, of opposite signs.
- **Neither side is enough alone.** Light's speed drops out of the neutron's number. So clocks that never slow, with ordinary quantum waves, get past it, and only the flown clocks stop them.
- **Only the atoms** tell a spin counted against the stars from one counted against the Sun, once in 24 hours.
- **The last one,** a true "now", is said above.

## 5. The sources

| | |
|---|---|
| Clocks | J. C. Hafele and R. E. Keating, Science 177, 166 and 168 (1972): forecast −40 ± 23 and 275 ± 21, observed −59 ± 10 and 273 ± 7 billionths of a second, east and west. First analysis: J. C. Hafele, 3rd PTTI meeting, November 1971 |
| Neutron | J.-L. Staudenmann, S. A. Werner, R. Colella and A. W. Overhauser, Phys. Rev. A 21, 1419 (1980), pages 1433 to 1435. The first report, by the first three (Phys. Rev. Lett. 42, 1103, 1979), couldn't be opened. In 1980 its authors called its close agreement "somewhat fortuitous" |
| Atoms | R. Gautier et al., Science Advances 8, eabn8009 (2022), [arXiv:2206.06696](https://arxiv.org/abs/2206.06696) |

**Looked at and set aside.** Clocks on the ground compared round the world by satellite radio close to about 2 percent (Allan et al., IEEE Trans. Instrum. Meas. 34, 118, 1985). But an old ether at rest against the stars gives the same leftover for radio, so that says nothing for relativity by itself. The first cesium clock in orbit (NTS-2, 1977) fits, with the spin's share read as 1.09 of the forecast, but prints no error bar.

## Known vs new

| Piece | Status |
|---|---|
| The leftover round a turning loop, 2·Ω·A/c² | Known: Sagnac 1913 for light, and textbook since for clocks and for waves of matter |
| Clocks flown round the world, and a neutron's phase from the Earth's spin | Known: Hafele and Keating 1972; Werner, Staudenmann and Colella 1979 |
| The exact line for one leg, and the bound for a road of any number of legs, without real numbers or choice, in Lean | Ours as a proof, and short. Not searched for in print |
| One count, three measurements, with windows and rivals set beforehand | Ours as a test |

## Assumptions

- Those of the table in section 2. Two of them, *Arrow* and *Tick*, are under review.
- The legs are run both ways in the same times. Far below light's speed, and an even pace, are conditions in the theorem, with numbers.
- The speeds that go into the leftover are read off the devices, and that last arithmetic is in the checks, not in Lean.
- Nothing adopted rests on this page: no axiom, no core result, no row of [claims.csv](../../../../docs/claims.csv) and no Reality Check score.

## Future work

- Smooth curves: a limit, or a bound for a curve between two roads of straight legs.
- A clock carried round, on the ground, in the air or in orbit, with a printed error of a few percent on the spin's share alone. It would sharpen the relativity side.
- A crowd of arrows all alike round a spinning ring has to come back to itself, so its leftover has to be a whole number of turns. Superfluids step like that when they are spun (known). A test of that kind could put the crowd rule's second half, *Alike,* on trial. As worded now, though, *Alike* is about a level and doesn't reach all the way round a spinning thing ([4.1.7.11](../4_1_7_11__crowd-rule-link-by-link/README.md#4-what-is-settled-and-what-stays-open)), so it would first have to be said how it goes on there.
- Whether the *size* of the leftover can come from what the theory already says of loops: that a turn held round a loop of neighbours can't be synced away (`ClockSync.loop_invariant`).

## Files

- Lean: [`Lean_4_1_7_10__TicksRoundALoop.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_10__TicksRoundALoop.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_10__TicksRoundALoop.lean).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the leftover, the three lines and the rivals, about a second. It fails if any of them comes out other than this page says.
- [`figures.py`](figures.py) → [`figures/`](figures/): se1 and se2.
