# Gates on scattered events: straight only where events lie dense

**Tree [4.1.7.6-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.1

![Two pictures of a clock's arrows on one random scatter each, going up through four gates. Left, events lie loose: the arrows spread widely and patchily, and paths that miss a gate come to 74 percent of the whole. Right, events lie dense: the arrows stay in a band along the straight path, and the strays come to 40 percent](figures/se1_carried_along.png)

*Picture:* the same clock, waiting as long, on two random scatters of events. **Where events lie loose it smears. Where they lie dense it keeps to the straight path.**

**What this is.** Two small tests in numbers, with their misses, and one thing that is kept on every scatter, proved in Lean. On [square tiles](../4_1_7_5__near-zigzags-decide/README.md) big things go straight, but the tiles are put in by hand, and they are the simplest version of a grid, not the most realistic one. Here the events lie scattered at random instead, with no grid. That treats all observers alike, but it is still a simple stand-in for real space: flat, even, and with one line of space. Two ways in print to add arrows over such a scatter are tried, both with the same borrowed weights. **On average over scatters a clock goes straight. On a single scatter, which is what one history is, it does so only where events lie dense for its wait.** What no stop ever changes is the net: forward arrows less backward ones ([section 4](#4-what-every-scatter-keeps-the-net)). The two tests are numbers only, nothing is adopted, and it is all in one line of space but for the theorem that the net is kept, which holds for any scatter.

> **Names:** a *scatter* is events thrown evenly at random over flat spacetime. A *square* is one radian of the clock's arrow on a side, in time and in space. *Loose* and *dense* are said in events to a square. *Gates* are openings around the straight path at four times on the way, and *strays* are what misses one. The *net* is the area that all the arrows sweep, forward counted plus and backward minus.

## 1. First test: arrows carried along

A path hops from an event to any later one that light can reach. A hop weighs one half, and a stop minus one over the events to a square (Johnston 2008). The start is smooth, the gates are those of the tiles, and strays are a share of the whole's length at the end.

![Share of the whole from paths that miss a gate, for three waits. With 8 events to a square it goes 82, 73, 82 percent. With 32 it falls to 53, with 128 to 41. The average over scatters is 36 percent at the middle wait, and square tiles fall from 59 to 30 to 10 percent](figures/se2_shares.png)

- **On average it works.** The arrows averaged over scatters leave 36 to 37% strays after the wait of 64 tile steps, with 8, 32 and 128 events to a square. Tiles leave 30%, and 36% when each is cut in eight. With 2 to a square the whole has grown 44 times there, and 40 scatters are far too few to average that away: the saved run says 87%, which is noise.
- **On a single scatter it depends on density.** At that wait the strays are 73% with 8 events to a square, 53% with 32, and 41% with 128.
- **Waiting longer doesn't help where events lie loose.** At 8 to a square the strays go from 82% to 73% and back to 82%.
- **Two checks that could have failed it.** A start at one event doesn't go straight (86% strays or more), as it shouldn't. An observer moving at half the speed of light finds the same shares: at the short wait to within 0.14 of a percent on 600 scatters, and at the middle wait to about a percent on 48.

**Why it breaks.** Each event is a lone scatterer. It sends small arrows every way, and on a single scatter these don't cancel. They add to the whole, so the whole's square isn't kept. It grows by a rule that was written down before the runs:

> **growth of the whole's square = e to the power (wait) / (4 × events to a square)**

It held to a tenth of the exponent from a growth of six hundredths to one of several million times. At 128 to a square, where the whole hardly grows, it is right to about two hundredths of the whole ([check S2](checks_output.txt)).

**Where the rule comes from,** by hand. Let the arrow turn one radian in a unit of time, with ρ events to a square.

1. Beyond the average, each event is a point that sends out a wave of strength *arrow there* over ρ.
2. A wave of strength q from one point is q · ½ · J₀(τ) inside its light cone, τ being the clock time from the point. Its square, added up over space, tends to q²/4.
3. Events are thrown one by one, so these squares add. In a unit of time there are ρ events to each unit of space, and each adds the arrow's square over 4ρ².
4. So the whole's square grows at the rate 1/(4ρ) of itself.

It leaves out how scattered arrows scatter again, and it speaks of the square's average. So it is an estimate that the runs bear out, not a proof.

## 2. Second test: later hops less earlier ones

The second way in print carries no arrows along. It takes the table of hop sums from earlier to later events, takes away the same table turned over, and keeps its positive part (Johnston 2009; the Sorkin–Johnston state). That gives odds between any two sets of events, on any single scatter. The gates become a string of questions: is the clock found in the first gate, then in the second, and so on.

![Two pictures of the clock's arrows by the second way, on one scatter each. Loose, with 8 events to a square: odds of 7 percent of being found inside all four gates. Dense, with 32: 32 percent. For the smooth wave the odds are 88 percent](figures/se3_later_less_earlier.png)

| Wait, in radians | Events to a square | Strays, first test | Strays, second test |
|---|---|---|---|
| 10 | 2 | 90% | 92% |
| 10 | 8 | 82% | 83% |
| 10 | 32 | 79% | 77% |
| 10 | on average, or the smooth wave | 78% | 76% |
| 41 | 2 | 84% | 95% |
| 41 | 8 | 73% | 74% |
| 41 | 32 | 53% | 51% |
| 41 | on average, or the smooth wave | 36% | 39% |

- **It is no better.** The two tests don't ask quite the same question, but they stray alike. Both are built from the same weights.
- **The odds are sound, but the clock fades.** No odds pass one, on any scatter. But the odds that any detector finds the clock fall along the way, at 32 to a square and the long wait from 82% to 67%.
- **It doesn't fit an append-only record, as it stands.** Later events change the odds of earlier ones, by one to four points in a hundred. The hop sums of the first test don't have this trouble.
- **The region's edge isn't the cause.** A larger box and a diamond moved the strays by up to three points on average.

## 3. What was missed

The marks were set before running. These were missed:

- **First test:** strays that fall with every longer wait, at one density. The whole kept to a tenth, but for the densest scatters.
- **Second test:** strays that fall on every scatter where events lie loose. Strays within a quarter of the smooth wave's at 32 to a square and the long wait (51% against 39%). Odds of being found that hold along the way. Earlier odds left alone by later events.
- **A mark that was badly set:** a moving clock seen from rest was to stray like one at rest. It went along its slanted path with 48% strays against 53%, but its wait and its start weren't the same, so this shows only that it goes straight too.

The observer's mark was missed by a little on the first 12 scatters, at the middle wait. It held on 48 fresh ones there and then on 600 at the short wait, and the rule itself knows no observer, so the first miss was chance.

## 4. What every scatter keeps: the net

![Left, one loose scatter over time: the arrows that turn forward grow from 1.1 to 4.1 and those that turn backward from 0.1 to 3.0, in shares of the net at the start, while the net, a flat line, stays at one. Right, where the net lies at the end: on one scatter in uneven patches, some below nought; averaged over 700 scatters in a smooth hill inside the straight region, on the curve of a nearly smooth scatter](figures/se4_net_is_kept.png)

*Picture:* a planet pulled toward the sun sweeps equal areas in equal times, because a pull along the line to the sun sweeps nothing. A stop does the same to an arrow.

**The reason in one line.** A stop's weight is a plain number, so it pushes the arrow along itself. A push along an arrow sweeps no area. So the area that all the arrows sweep, forward less backward, is the same after every stop.

**Proved in Lean** ([file](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_6__NetIsKept.lean)), with no real numbers:

- **For any scatter.** Take any events, any plain numbers for the weights of hops and stops, and any order that the log allows. The net among the events already there is the same at every moment after the start (`net_is_the_same_at_every_moment_after_the_start`). An event more adds its own area and changes nothing written before (`one_more_event_adds_its_own_area`), and a stop adds none (`stop_leaves_net_alone`).
- **In one line of space it is an area across a moment.** What the arrow sweeps from far left to far right is twice the net among the events already there (`area_swept_across_moment_is_net`). It is the library's own [signed area from composing steps](../../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/README.md). The light lines that go left make one walk, and those that go right another, and what is swept is the difference of their areas. Two events far apart come in the same order in both, so they drop out. Two that light or anything slower could join come in opposite orders, and count twice.
- **It can fail.** Give a stop's weight a sideways part, and the net changes by that part times the square of the arrow (`stop_that_turns_arrow_adds_sideways_part_times_square`).

**What each side gets.** Quantum theory: something that arrows keep on one scatter, while their squares grow (`area_swept_is_the_same_at_every_moment_after_the_start`). Relativity: every observer finds the same net, at any moment, flat or tilted (`net_is_the_same_for_every_observer`). This second side is thin, since it is about the same arrows. Gravity as Newton had it rests on the same push: a pull of any strength toward a center sweeps equal areas (`pull_toward_center_sweeps_equal_areas`).

**In numbers,** with the first test's arrows and the net alone:

- **Both kinds grow alike.** On loose scatters forward and backward arrows both grow several times over, by the same amount to within about a twentieth. How many of each there are depends on how fine a wave one counts to. The net doesn't.
- **On average the net goes straight, at every density tried.** At the middle wait 98.8 ± 0.5% of it ends in the straight region with 8 events to a square, against 98.6% on a nearly smooth scatter. With 2 to a square it is 100 ± 5% on 9,000 scatters. The arrows' squares put 78 to 80% there.
- **On a single loose scatter it doesn't.** The total holds, but it lands in patches. With 8 to a square 75 to 133% of the net ends in the straight region, so some of what lies outside is below nought. With 32 it is 95 to 104%.

**When it is nought.** The net at any moment is the area between what comes in at each event of the start and what the start gives there (`net_at_moment_is_what_the_start_put_in`). So a start at a single event has no net at all: nothing comes in there, and from then on every arrow lies along one line. Forward and backward are then exactly equal, and that the net is kept says nothing more. The same holds for any start whose arrows all lie along one line. A clock's start turns as it goes, and that is what gives it a net.

**What it isn't.** The net can be less than nought in places, so it gives no odds. That is the same trouble that the wave of a fast particle has in the textbooks. "Straight" here says where the net lies at the end. No gates were tried on it. The marks were set before the runs, but for the one on averages, which was added after the first of them.

**In three lines of space** the theorem for any scatter covers the sum over direct links too. Whether the net is an area swept across a moment there isn't shown: the proof uses the two orders of light lines, and there are only two in one line of space.

## 5. The next lead: density

**What the rule asks for.** A clock goes straight on one scatter while its wait is short beside four times the events in a square. A lighter clock has a larger square, so it has more room.

**A rough estimate, to be taken as one.** Say there is one event to each Planck length and Planck time, the smallest sizes that physics usually speaks of. The rule was found in one line of space, and carrying it that far is a guess.

- **An electron:** the whole's square would grow by e in about 10¹⁷ years, some millions of times the age of the universe. Over that age, the strays that the scatter adds would come to under a tenth of a percent of the whole's length.
- **A proton, taken as one clock:** about fifteen million years, which is too short. The time goes down with the cube of the mass, so by this rule density alone wouldn't do for heavy things.

**Three lines of space are untested.** There the printed sum runs over direct links only, with another weight for a hop, and it is right on average only as events get dense. The count itself changes too: events are counted to a block with three sides in space and one in time, so neither the numbers above nor the rule carry over. Light, which has no stops, crosses a single scatter there almost as if it were smooth (Dowker, Henson and Sorkin 2010). With stops, whether a single scatter behaves, and by which rule the whole grows, isn't known here.

**A later test.** If the rule holds, behavior would change where events lie less dense, and that would be something to look for ([docs/INTUITIONS.md](../../../../docs/INTUITIONS.md#where-events-lie-less-dense-things-should-behave-differently)). Nothing here says yet where that would be, since the scatter is even.

**What it would take:**

1. The first test again in three lines of space, with the growth rule written down first.
2. If density isn't enough there, weights with which a lone event scatters less, or that keep the whole's square on every scatter. None was found in the papers listed here and those they cite on this. One reason is a theorem, and what the paper draws from it (Bombelli, Henson and Sorkin 2009): no rule that treats all observers alike can read a direction off an even scatter, so none can choose a grid with finitely many links at each event. So the plain way to keep the whole, a few arrows in and a few out at each event, favours an observer.
3. Odds from the net. It is kept, but it can be less than nought. What would turn it into odds on one scatter, without looking at later events, is open.

## Assumptions

- Events scattered evenly at random, in flat spacetime with one line of space. Put in by hand.
- Both weights and both ways of adding are borrowed. Only two things about them connect with this theory's own pages: a stop's minus sign is the square of a quarter turn ([4.1.7.4](../4_1_7_4__turns-make-the-tick/README.md)), and ticks squared count the events between two events, on average.
- A hop crosses a gate on a straight line. In the second test a detector is 1.5 wide and 2 long, and passing the gates means asking one row after another.
- The shares of the first test divide by the whole at the end, since nothing keeps the whole.
- Few scatters at the densest settings: three at 128 to a square in the first test, and three at 32 with the long wait in the second.
- For the net: hops and stops weigh plain numbers, no hop goes back in the order of the log, and after the start each event only stops and sends on. In one line of space all hops weigh the same and no two events share a light reading.
- The two tests, where the net lies and how each kind grows are checked in numbers only.

## Known vs new

| Piece | Status |
|---|---|
| The sum over chains with these weights is the known wave on average | Known (Johnston 2008) |
| The odds from later less earlier, on any scatter | Known (Johnston 2009; Sorkin 2011) |
| That this state depends on the whole region | Known (Afshordi and others 2012) |
| Gates around the straight path on a single scatter, by either way | Ours, as numbers. Not found in the papers here or in a few web searches for path sums and gates on causal sets |
| The net of a complex wave is kept (its charge), and a changing push makes both kinds in pairs | Known, textbook |
| A pull toward a center sweeps equal areas | Known (Newton 1687, Book I, Proposition 1) |
| The kept net on every scatter, for any plain weights and any order of the log, and its reading as the area of two walks | Known in kind; this form is ours, short, and in Lean. Two web searches for a kept charge or current on causal sets found no mention, nor did the two closest papers (hop-and-stop sums in curved space, arXiv:2504.12919; defects on causal sets, arXiv:2310.04319) |
| That the averaged net goes straight at every density tried (2, 8 and 32 to a square) | Ours, in numbers, with a reason by hand: a stop sends on a plain multiple of one arrow, which sweeps no area by itself |
| The growth of the whole's square on a single scatter, and its rate | Our estimate, borne out by the runs. Not searched for in print beyond the papers here |
| How little a clock strays at the Planck density | A guess from that rule, in one line of space |

Sources: S. Johnston, Particle propagators on discrete spacetime, Class. Quantum Grav. 25 (2008) 202001, arXiv:0806.3083, and Feynman propagator for a free scalar field on a causal set, Phys. Rev. Lett. 103 (2009) 180401, arXiv:0909.0944. R. D. Sorkin, Scalar field theory on a causal set in histories form (2011), arXiv:1107.0698. N. Afshordi and others, A ground state for the causal diamond in 2 dimensions (2012), arXiv:1207.7101. L. Bombelli, J. Henson and R. D. Sorkin, Discreteness without symmetry breaking: a theorem (2009), arXiv:gr-qc/0605006. F. Dowker, J. Henson and R. D. Sorkin, Discreteness and the transmission of light from distant sources, Phys. Rev. D 82 (2010) 104048, arXiv:1009.3058.

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the numbers above against the saved runs, the plain facts on one small scatter, and the net in exact fractions. A few seconds.
- [`gates.py`](gates.py) with [`gates.c`](gates.c), and [`table.py`](table.py) with [`table.c`](table.c): the two tests, run by hand. They need gcc, and take from seconds to about twenty minutes. [`net.py`](net.py) with [`net.c`](net.c) does the runs of section 4, in a few minutes. All results are in [`runs/`](runs/).
- [`figures.py`](figures.py) → [`figures/`](figures/): se1 to se4, from the saved runs.
- Lean: [`Lean_4_1_7_6__NetIsKept.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_6__NetIsKept.lean), with [unit tests](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_6__NetIsKept.lean).
