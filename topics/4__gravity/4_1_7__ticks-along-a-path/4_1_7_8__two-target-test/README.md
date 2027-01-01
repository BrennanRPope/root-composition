# The two-target test: one count of ticks, read by a clock and by a neutron

**Tree [4.1.7.8-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.3

![Two roads at two heights with a clock on each, and a neutron that takes both. One tick count feeds the clock gap and the arrow gap. Below: measured ticks gained per metre sit at g over c squared for clocks and for the neutron; a count that doesn't hear the height sits at nought](figures/tt1_one_count.png)

*Picture:* a count that hears the height is read twice. The clocks read it on a wait. The neutron reads it on its two level legs.

**What this is.** An acceptance test: a test that rests on measurements, with pass and fail set down before anyone tried to pass it. One piece, a clock's count of ticks along its path, must give two measured numbers, one from relativity's side and one from quantum theory's. A clock higher up runs faster. A neutron that takes a high and a low road at once comes back with its two arrows out of line. **The test is passed in part.** Both numbers come out, but only with one more rule, the crowd rule. It wasn't among the pieces allowed at the start. It is proposed, [under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) and not adopted ([4.1.7.8.2](4_1_7_8_2__most-ticks-from-arrows/README.md)). The way there is on [4.1.7.8.1](4_1_7_8_1__height-in-the-count/README.md). The physics is known, and nothing here is a new prediction. The main file is [`Lean_4_1_7_8__TwoTargetTest.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8__TwoTargetTest.lean). Parent: [4.1.7](../README.md).

> **Names:** *tick* and *mark* are as on [4.1.7](../README.md): one step of a path's own count, and what the path carries. An *arrow* is quantum theory's phase. One whole turn is about 6.28 radians. A *level leg* is the part of a road that stays at one height.

## 1. The two targets

Both are [Reality Check](https://github.com/BrennanRPope/reality-check)'s own.

| Target | Measured | Source |
|---|---|---|
| G5, clocks | A clock higher up runs faster by the difference in potential over c², measured to 2.5 parts in 100,000. The target allows 52 parts in a million, the measured offset and twice its error. Near the ground a clock gains 1.0904 × 10⁻¹⁶ of a tick per tick for each metre | Delva et al., Phys. Rev. Lett. 121, 231101 (2018), Galileo satellites 5 and 6 |
| G13, neutron | Two analyses of the same runs: 223.38 ± 0.30 and 221.85 ± 0.30 rad. Window 221.25 to 223.98 rad, at wavelength 1.8796 Å and area 30.26 cm² | Littrell, Allman and Werner, Phys. Rev. A 56, 1767 (1997), as tabulated in Abele and Leeb, New J. Phys. 14, 055010 (2012). First seen: Colella, Overhauser and Werner, Phys. Rev. Lett. 34, 1472 (1975) |

Read as one number, ticks gained per metre: clocks say g/c², and the neutron says between 0.989 and 1.001 of that.

In Lean they are `MeetsClockTarget` and `MeetsNeutronTarget`, said in the project's own fractions. The [answer sheet](../../../../lean-causal-composition/RootCompositionRealityCheck.lean) for Reality Check proves that they say the same as G5 and G13 there. It is compiled next to Reality Check on every push to main, and not in the ordinary build.

## 2. The one piece and the link

The theory hands in one count: for a height and a step, a number of ticks. Its clock rate at a height is the count on a wait of one tick there. Its neutron number is the count's gap between the two level legs, times the turn of one tick. One tick at height nought counts one, so that a gain is a share of a tick.

> **The neutron's gap is the leg's ticks times what the high clock gains in one tick** (`gap_of_level_leg_equal_ticks_times_gain_of_clock`), if the count at each height is a mark as [4.1.7](../README.md) asks. So two counts whose clocks agree give the neutron the same number (`neutron_number_is_fixed_by_clock_rates`).

No second rule can serve the neutron. This cuts both ways: once one count feeds both, the neutron's number follows from the clock's by arithmetic and what is put in. So the real content is in one place. **The count's dependence on height must come out of the theory**, with g taken from how things fall, and not from a clock or a neutron.

## 3. What may be used

| Piece | Standing |
|---|---|
| Legs come in whole ticks; every observer reads the same mark; the mark adds at rest; one speed of light | assumed on 4.1.7 |
| Height, as a label beside 4.1.7's one line of space | put in |
| How fast things fall, g | put in: declared for the site from the standard gravity formula, with no clock and no neutron in it |
| How far one tick turns the arrow: m c²/h turns a second (mass) | put in |
| Arrows from two roads add | put in (quantum theory's rule) |
| A tick turns the arrow by less than half a turn. Here a tick is 10⁻²⁴ s, under a quarter turn, so the gap of 35.6 turns shows | put in |
| **The neutron's arrow counts ticks as a clock does, along the undisturbed roads:** the same step, speed and time on both level legs | **put in by hand, a reading, and disputed** (below) |
| Wavelength, area, h, neutron mass | declared inputs, as in Reality Check |
| **The count's dependence on height** | **may not be put in** |

The proofs that meet the targets ([4.1.7.8.1](4_1_7_8_1__height-in-the-count/README.md), [4.1.7.8.2](4_1_7_8_2__most-ticks-from-arrows/README.md)) lean on more. These rows weren't in the table when the test was set down:

| Piece, added later | Standing |
|---|---|
| **The crowd rule, first half, *Arrow*:** a thing has an arrow at each place and moment, read against the zero there | put in, **under review**. *Alike* and *Tick* rest on it, and neither on the other |
| **The crowd rule, second half, *Alike*:** take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there. Used on each of the two levels by itself. When the test was tried it was said without links: all arrows alike for whoever goes along. [4.1.7.11](../4_1_7_11__crowd-rule-link-by-link/README.md) shows that from zeros that fit the two are the same | **proposed, under review** ([section 5](#5-how-it-went)) |
| How things fall: through every drop to or from level nought, some thing speeds up as g says, to first order, with an even pull at every height (`ThingsFall`) | put in, as measured. The first table has only the number g |
| Such a thing goes along a level, down a ramp and along a lower level | put in: the kind of road the proofs speak of |
| The ramp is the same at every moment, and each road down it multiplies an arrow by one fixed number. Being held up on a level or a ramp adds no ticks | put in |
| The arrows of all roads down the ramp add, and don't add to nought at its foot | the first table's rule, used for the ramp as well |
| A share of a tick turns the arrow by that share, along the whole crowd | the first table's rule, used for shares and for a crowd |
| A crowd's arrows are told by the count at their own height, and one time serves both levels | put in |

**The disputed reading.** That the roads are the undisturbed ones is the usual first-order reading, and it gives exactly the phase that Reality Check works out from the neutron's wave equation. Counting along the roads as gravity really bends them doesn't: the slower high leg adds half as much again to the gap and arrives much later ([checks, part 4](checks_output.txt)). And whether a neutron counts ticks like a clock at all is disputed. Wolf, Blanchet, Bordé, Reynaud, Salomon and Cohen-Tannoudji (Class. Quantum Grav. 28, 145017 (2011), [arXiv:1012.1194](https://arxiv.org/abs/1012.1194)) argue that in atom interferometers the clock phases of the two roads cancel, so that these show how matter falls against a ruler and not how clocks run. Greenberger, Schleich and Rasel (Phys. Rev. A 86, 063622 (2012), [arXiv:1210.0005](https://arxiv.org/abs/1210.0005)) say that in the neutron interferometer a remainder of the clock effect does show. The test names this reading as put in and doesn't settle it.

*Fringes.* The experiment reads the phase by tilting the device and counting fringes, not from one reading. The target's number is that total.

## 4. Pass and fail, set down beforehand

1. **Lean.** `MeetsBothTargets experiment count` is proved for the declared `experiment`, with no `sorry`, no new axiom and no choice.
2. **Allowed pieces only.** Every hypothesis and typed-in number of the proof is in the table above.
3. **Height is derived.** That the count grows with height, and by how much, is a theorem about the theory's own pieces. It is not a hypothesis and not a formula written into the count's definition.
4. **Delete the numbers.** The gain is proved as g times the height over c² for every g and every height, before any measured number is looked at.
5. **g comes from how things fall,** not from a clock or a neutron.
6. **The guards still hold.** The calibration still compiles and the rigged counts are still turned away.

A try that meets line 1 and misses any other line is a calibration, not a pass.

**Passed in part** was set down later, after most ticks had been tried and before the arrows were: the targets are met with one more quantum rule, named, that says nothing of height, falling or which road is taken, and that does more than repeat most ticks.

**The guards.** A count with the known gain typed in meets both targets, at 223.78 rad (`calibration_meets_both_targets_with_answer_put_in`). Lean reads the phase in whole hundredths of a radian, rounded away from nought, so there it is 22379. So the test can be met, and typing the answer in is what a calibration looks like. Five rigged counts are turned away:

| Rigged count | Clock target | Neutron target | Test |
|---|---|---|---|
| wrong sign | fails | fails | fails |
| double gain | fails | fails | fails |
| one percent short | fails | passes | fails |
| right on a wait, blind on a moving leg | passes | fails | fails |
| right gain, but one tick counts two | passes | not asked | fails, on "one tick counts one" |

So neither target alone is enough. The clock target turns away any gain that is off by more than 53 parts in a million.

## 5. How it went

| Step | Outcome |
|---|---|
| **The count of 4.1.7 as it stands** | **Fails both targets.** A mark there is a rule on the step alone and doesn't hear the height, so two clocks run alike and the neutron's gap is nought (`count_that_does_not_hear_height_fails_both_targets_of_experiment`) |
| **Pieces already in the theory** | None gives the dependence on height without a change ([4.1.7.8.1](4_1_7_8_1__height-in-the-count/README.md#5-why-nothing-smaller)) |
| **One new assumption, most ticks:** of the roads open to it, a thing left to run takes the one on which it counts the most ticks | Both targets met, but **not a pass as first tried**: line 2 was missed, since the assumption wasn't in the table. It was then let in on trial |
| **Adding the arrows of all moments of setting off** | A miss: right only in a limit, and it needs a rule that things go where arrows line up ([4.1.7.8.2](4_1_7_8_2__most-ticks-from-arrows/README.md#4-the-tries)) |
| **The crowd rule, in place of most ticks** | Most ticks follows from it for these roads, and both targets are met. **Passed in part:** one more rule was needed, and it is under review |

Lines 1 and 3 to 6 are met. Line 2 is missed by the first table, and met only with the rows added later, the crowd rule above all. So it is a pass in part. It is as good as that rule, and it goes if the rule is withdrawn.

*By hand:* lines 2 to 5, and that the pieces are the theory's own.

Two earlier pages get one of the numbers with the height put in, so they wouldn't clear line 3. [4.4.29.24](../../4_4__time-study/4_4_29__the-hunt/4_4_29_24__the-critics/README.md) writes the clock into the neutron's equation as a potential energy. Core result 2.8 has clocks run slow near a mass, but how strongly is put in there (section 4 of [AXIOMS.md](../../../../docs/AXIOMS.md)).

## Known vs new

| Piece | Status |
|---|---|
| Clocks higher up run faster | Known: Einstein 1907 to 1911 |
| The neutron's gravity phase | Known: Colella, Overhauser and Werner 1975 |
| The phase of a path as mass times its own time | Known: de Broglie 1924. For neutrons in gravity disputed, as above |
| One count, two measured targets, with lines and rigged counts set beforehand, in Lean without real numbers or choice | Ours as a test. Not searched for in print |

## Assumptions

- Those of both tables in section 3, with the disputed reading among them.
- One line of space, flat, with height as a label. First order in the height.
- The level leg's speed is the neutron's to better than one part in 10¹⁰, so that the leg is a whole number of ticks.
- The pass in part rests on the proposed crowd rule, under review, and on things falling at the measured rate. Nothing adopted rests on it: no axiom, no core result, no row of [claims.csv](../../../../docs/claims.csv) and no Reality Check score.

## Future work

Open questions, none needed for the result:

- The neutron along its real, bent roads: which count gives the measured phase there?
- A second pair of targets that one count should give, such as signals sent up and down.
- Second order in the height, where the two targets ask nothing.

## Files

- Lean: [`Lean_4_1_7_8__TwoTargetTest.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_8__TwoTargetTest.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_8__TwoTargetTest.lean).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the numbers, in exact fractions, about a second.
- [`figures.py`](figures.py) → [`figures/`](figures/): tt1.
