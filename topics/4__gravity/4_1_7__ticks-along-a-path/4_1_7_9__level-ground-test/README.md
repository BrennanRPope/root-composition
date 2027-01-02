# The level-ground test: one count of ticks, read along time and along space

**Tree [4.1.7.9-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.4

![Top: rows of arrows, one at every place. Followed along time, a blue arrow turns slowly. Along one row, orange arrows are out of step and come round after eight places. Bottom: the count and the measurements side by side, for a moving clock and for an electron's stripes, with the rivals outside](figures/lg1_one_count_two_readings.png)

*Picture:* lamps that blink together. Run past them, and they blink slower, and out of step, in a ripple. The slower blinking is relativity. The ripple is the quantum wave.

**What this is.** An acceptance test: a test that rests on measurements, with pass and fail set down before it was tried. There is no hill here and no falling. One count of ticks must give two measured numbers, one for each side: how much slower a moving clock runs, and how far apart an electron's stripes are. **The test is passed, on every line, and five rivals are turned away.** It rests on the crowd rule, that a thing left alone has an arrow at each place and that they match for whoever goes along with it. That rule is proposed, [under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) and not adopted. Why a tick turns an arrow stays open. The physics is known, a pass was expected, and nothing here is a new prediction. The main file is [`Lean_4_1_7_9__LevelGroundTest.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_9__LevelGroundTest.lean). Parent: [4.1.7](../README.md).

> **Names:** *tick* and *mark* are as on [4.1.7](../README.md). An *arrow* is quantum theory's phase, and a *crowd* has one at every place, as on [4.1.7.8.2](../4_1_7_8__two-target-test/4_1_7_8_2__most-ticks-from-arrows/README.md). The *stagger* is how many ticks the crowd is out of step for each step sideways. A *stripe* is one wavelength.

## 1. The statement

> **One count of ticks gives both how much slower a moving clock runs and how far apart an electron's stripes are.**

A thing that runs steadily goes a time x and a place y while its own clock makes n ticks: n² = x² − y², with light's speed as 1.

| Reading | Picture | Equation | In Lean |
|---|---|---|---|
| **Along time:** follow one arrow | its ticks come slower | each tick takes the time a = x/n | `crowd_read_along_time` |
| **Along space:** stop, and look down the row at one moment | the arrows are out of step | the stagger is s = y/n | `crowd_read_along_space` |
| **Both from the same x, y and n** | two shadows of one tick, on time and on space | **s² = a² − 1** | `square_of_stagger_equal_square_of_time_of_tick_less_one` |
| **A stripe** | the stagger has added up to one whole turn, and the arrows are alike again | h/(m·c·s) | `arrows_are_alike_one_stripe_on` |

*Why the crowd is staggered.* Whoever runs along finds all the arrows alike at each moment of theirs. But their moments are tilted against those of someone who stands still. So what the one sees all in step, the other sees out of step.

*Nothing is left to adjust:* a crowd that keeps the rule, and turns with the ticks, has no other slowing and no other stagger (`crowd_has_one_slowing_and_one_stagger`).

*Where the crowd rule does its work:* across space only, by its second half, *Alike.* The slowing is 4.1.7's, and comes out for one arrow that is followed. That all arrows are alike for whoever runs along is what sets the stagger, and so the stripes.

## 2. What is measured

| Target | Measured | Source |
|---|---|---|
| Moving clocks | At 0.338 of light's speed, the square of a clock's rate is 1 − v² to 5 parts in 10⁹ | Lithium ions: Botermann et al., Phys. Rev. Lett. 113, 120405 (2014). [Reality Check](https://github.com/BrennanRPope/reality-check)'s L5 |
| Slow electrons | At 54 volts, 162 to 172 picometres | Off nickel: Davisson and Germer, Phys. Rev. 30, 705 (1927). Reality Check's Q22 |
| Fast electrons | At about 50 kilovolts, 5.373 picometres | Through silicon: H. Kiendl, Z. Naturforsch. 22a, 79 (1967), [open access](https://www.degruyterbrill.com/document/doi/10.1515/zna-1967-0114/html?lang=en) |

In Lean the first two are `MeetsMovingClockTarget` and `MeetsSlowElectronTarget`. The [answer sheet](../../../../lean-causal-composition/RootCompositionRealityCheck.lean) for Reality Check proves that they say the same as L5 and Q22 there.

**The fast wavelength is worked out here,** from the five distances on the plate and the plate's distance that the source prints (its Table 8), with silicon's cell from X-rays and laser light ([NIST, CODATA 2018](https://pml.nist.gov/cuu/pdf/xray_2018.pdf)): tan 2θ = distance ÷ plate distance, and the wavelength is 2·d·sin θ, with d the cell divided by √(h² + k² + l²). No voltage goes in. The source went the other way, from the voltage to the cell.

*Two things about this source.* It measured its voltage to 1 part in 100,000 but prints it only as "about 50 kilovolts". The exact value appears only as a wavelength, after the usual formula, which is what is on trial. So the plain 50 is used, with a line of one percent. And the paper was read as scanned text, not from the page images. The wavelengths worked from the five distances agree among themselves to 9 parts in 100,000. So the spots are matched to the right planes, and no distance is misread in its tens digit or above. That agreement can't show a slip in a distance's last digits, which is within the scatter, or a misreading of the plate's distance or of the cell, which move all five alike. For those there is the wavelength that the source prints: the mean here is 7 parts in 100,000 from it ([section 6](#6-what-it-doesnt-show)). That comparison leans on the usual formula, so it checks the reading and counts for nothing in the test.

## 3. What may be used

| Piece | Standing |
|---|---|
| Legs come in whole ticks; every observer reads the same mark; the mark adds at rest; one speed of light | assumed on 4.1.7 |
| **The crowd rule.** *Arrow:* a thing has an arrow at each place and moment, read against the zero there. *Alike:* take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there | **proposed, under review**. It is what is on trial |
| *Tick:* carried along the road that a thing goes, its arrow turns with its own ticks. One second of ticks turns it m·c²/h times | put in, under review, beside the crowd rule and not part of it |
| The electron's mass and charge, Planck's constant, light's speed | put in, measured |
| A voltage V makes each tick take a = 1 + e·V/(m·c²) | put in. Known physics of energy |
| Arrows staggered alike join alike, so that a stagger shows as stripes, and a crystal sends them back as it does any wave | put in (known: arrows add) |
| The spacing of nickel and of silicon | put in, from X-rays |
| **How the stagger goes with speed, and how far apart the stripes are** | **may not be put in** |

This is how those rows are used in the proofs, where the words above leave it open:

- *The words were older when the test was tried:* a thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it. The proofs use those. [4.1.7.11](../4_1_7_11__crowd-rule-link-by-link/README.md) shows that on a level, read from zeros that fit, the two are the same, and says the stripes for any zeros (`stagger_along_links_on_a_level`).
- *Arrow.* In Lean, something is there: at some event the arrow can be cancelled from a product.
- *Tick:* the arrow turns by shares of a tick too, and along the whole crowd. Some number of ticks turns it all the way round.
- One tick of a thing's own counts one. That is only a unit.

## 4. Pass, fail and rivals, set down beforehand

1. **Moving clocks.** L5, unchanged.
2. **Slow electrons.** Q22, unchanged.
3. **Fast electrons.** At 50,000 volts the count's stripes agree to one percent with the wavelength from each of the five printed distances.
4. **Derived.** The stagger and s² = a² − 1 are theorems, for every speed, before any measured number is looked at. The crowd rule may name the runner's leg, but no stagger, no speed and no a.
5. **One crowd.** Both readings are read off one and the same crowd.
6. **Table only.** Every hypothesis and typed-in number is in the table above. No real numbers, no choice, no `sorry`.

**Fail:** any line is missed, or a second new rule is needed. There is no pass in part. **Void:** a rival gets through lines 1 to 3. Since the source says only "about 50 kilovolts", the rivals must miss line 3 at every voltage from 49.5 to 50.5.

| Rival | Slow clock | Slow electrons | Fast electrons |
|---|---|---|---|
| A. right slowing, stagger v in place of v/√(1 − v²) | right | gets through (166.91) | **off by 8.9 percent or more** |
| B. a stagger a fiftieth too large | right | gets through | **off by 1.7 percent or more** |
| B. a stagger a fiftieth too small | right | gets through | **off by 1.1 percent or more** |
| C. a crowd alike for whoever stands still | right | **no stripes** | **no stripes** |
| D. clocks that never slow, with slow-speed stripes | **fails** | gets through | not asked |
| E. right slowing, slow-speed stripes: s² = 2·(a − 1) | right | gets through (166.90) | **off by 1.5 percent or more** |

A, B and E are why fast electrons are needed. D is why the moving clock is needed. A, B, C and E can be written down as crowds of arrows (`crowd_exists_with_any_slowing_and_any_stagger`), so they are real tries and not only numbers.

## 5. How it went

| | The count gives | Measured |
|---|---|---|
| **Along time:** ticks of a clock at 0.338 of light's speed, for each 100 of one at rest | 94.11 | the same, to 5 parts in 10⁹ |
| **Along space:** stripes at 54 volts | 166.9 picometres | 162 to 172 |
| **Along space:** stripes at 50 kilovolts | 5.355 picometres | 5.373, a third of a percent away |

| Line | Outcome |
|---|---|
| 1, 2, 3, 5 | met: `level_ground_test_is_met_if_things_run_as_crowds_of_arrows`, for both readings off one crowd |
| 4 | met: section 1 |
| 6 | met. No second rule was needed |

The pass takes a stripe to be one whole turn divided by the stagger. That is the test's definition, and `arrows_are_alike_one_stripe_on` is its reason: if the arrow comes round after that many ticks, the crowd is alike again one stripe on. That it does come round is put in (section 3).

So it is a pass, and as good as the crowd rule: it goes if the rule is withdrawn. Lines 4 and 6 are judged by hand. The rivals are turned away in Lean as well, D by the clock and the others by the electrons.

**The way here, misses included.**

- **The first source fell through.** Fast electrons on galena were named first (S. von Friesen, Nature 135, 1035, 1935). Its full report couldn't be read, so it was put aside before anything was compared.
- **The first wording had two holes.** The most natural rival, E, was missing. And the voltage guard was so wide that one half of B slipped through at its edge. A review before the try found both.
- **The outcome of line 3 was known beforehand.** The source's own result, that its cell agrees with X-rays, already means a pass. What was open is whether the listed pieces are enough and whether the rivals fall.

## 6. What it doesn't show

- Why a tick turns an arrow, why arrows add, or why a voltage gives the speed it does.
- A stagger that is off by less than about one and a half percent at high speed. A rival tuned to that gets through line 3. The nearest rival, a stagger a fiftieth too small, would get through if "about 50 kilovolts" could mean 50.62 or more. The guard stops at 50.5.
- That the crowd rule is right. It is an idealization, an endless crowd with one exact speed, and what is open about it is on [the axioms page](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted).

*Beside it, not judged:* at the voltage that the source's printed wavelength stands for, 49,686 volts, the agreement is 7 parts in 100,000. That undoes the usual formula, so it can't count. And muons in a storage ring lived 64.378 ± 0.026 microseconds (Bailey et al., Nature 268, 301, 1977). A lifetime of 2.197 at rest, times the 29.327 by which that speed slows a clock, gives 64.43, two error bars off.

## Known vs new

| Piece | Status |
|---|---|
| Moving clocks run slow | Known: Einstein 1905 |
| The wave of a moving thing, from arrows all alike at rest and the tilt of moments | Known: de Broglie 1924, by this same argument |
| The measurements | Known, sources above |
| One count, two readings, two sides, with lines and rivals set beforehand, in Lean without real numbers or choice | Ours as a test. Not searched for in print |

## Assumptions

- The table of section 3, with the crowd rule among it.
- One line of space, flat, with no height. A steady run.
- "Every speed" means every leg of whole ticks, which are the only legs 4.1.7 has. A speed of exactly half of light's has none.
- Voltages are met to one part in a million, so that a leg can be a whole number of ticks.
- Line 3: that electrons' refraction inside the crystal cancels for a plane plate, as the source argues.
- Nothing adopted rests on this page: no axiom, no core result, no row of [claims.csv](../../../../docs/claims.csv) and no Reality Check score.
- *Not hollow:* all the hypotheses can be met at once (`assumptions_hold_together`), with arrows that never come round. That some arrow turns by every share of a tick and does come round, as the usual ones on a circle do, isn't checked in Lean.

## Future work

- A fast-electron measurement that prints its voltage in full, so that line 3 can be much finer than one percent.
- Both numbers from one kind of particle. Here the clock is a lithium ion and the stripes are an electron's.
- Why a tick turns an arrow.

## Files

- Lean: [`Lean_4_1_7_9__LevelGroundTest.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_9__LevelGroundTest.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_9__LevelGroundTest.lean).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the measured wavelength, the count and the rivals. It fails if a line is missed, a rival gets through or the measured numbers typed into Lean don't match. Under a second.
- [`figures.py`](figures.py) → [`figures/`](figures/): lg1.
