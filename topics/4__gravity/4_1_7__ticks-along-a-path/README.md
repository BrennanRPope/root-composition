# The ticks along a path: a straight run

**Tree [4.1.7-O](../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity · follows [4.1.5](../4_1_5__speed-ruler/README.md) (the speed ruler) and [4.1.6](../4_1_6__causal-order/README.md) (causal order) · also at 3.3

![Two straight paths part. When the one that stayed has made five ticks, the one that went off fast has made four. Grey curves join equal counts](figures/tp1_two_step_counters.png)

*Picture:* two people with step counters part. The one who stays reads 5. The other went straight on, fast, and at that moment reads 4. Each trusts their own counter, and everyone who watches agrees on both.

**What this is.** A *path* on this page is one road through space and time, the road of one clock. It isn't yet the path of [3.3.3.4.33](../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_33__paths-follow-clocks/README.md), where paths are contributions that add up until someone looks ([section 4](#4-one-word-two-meanings) says how the two could meet).

Two things are said to go along a path: a clock's count, in relativity, and the turning of an arrow, in quantum theory. This page takes the first step towards showing that they are one count. **Along a straight run of n own ticks, any mark that looks the same to every observer, and adds tick by tick for a path that stays where it is, is one fixed mark, n times over.** If marks are numbers, that is a clock. If they are turns, it is an arrow. It is one statement, proved once, in Lean. The physics is known: it is proper time, and the phase of a path as a multiple of it. What is done here is to derive it from named assumptions, with whole numbers and fractions only. Bent paths come next, on [4.1.7.1](4_1_7_1__bent-paths/README.md). What it is that ticks is still to come. Parent: [4.1](../README.md). Main file:
[`Lean_4_1_7__TicksAlongAPath.lean`](../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7__TicksAlongAPath.lean).

> **Names:** a *tick* here is one step of a path's own count, and nothing else; pages [4.1.5](../4_1_5__speed-ruler/README.md) and 4.1.6 also call an observer's unit of time a tick. A *mark* is what a path carries: a number or a turn. A *run* is a straight piece of path. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

## 1. The statement

Read where a step ends by the two sides of the light cone, x + y/c and x − y/c, for a time x and a place y.

> **A straight run of n own ticks carries one fixed mark, n times over.**
> *Given:* the two readings multiply to n·n and the step goes forward in time (whole ticks); every observer reads the same mark; and for a path that stays where it is, each tick more puts one tick's mark on, starting from nothing.
> *Then:* the run's mark is the mark of one tick, put on n times.
> (`straight_run_carries_one_equal_mark_for_each_tick`)

*Shape:* the ends of all runs of n ticks lie on one grey curve in the picture. One mark belongs to the whole curve, and the point straight above the start says which.

*Why.* A run that goes n ticks at a steady speed is a wait of n ticks, seen by someone who moves (`exists_isFrame_of_plus_mul_minus_eq_mul_self`). The mark looks the same to them as to the one who waits. And for the one who waits it adds. So the statement is exactly this: what holds at rest is carried to every straight run.

**One statement for both.** How marks are put together is left open. So nothing is proved twice:

| Marks | Put together by | Along n ticks |
|---|---|---|
| numbers, a clock | adding | n times the mark of one tick (`clock_of_straight_run_equal_ticks_times_one_tick`) |
| turns, an arrow | one turn after another | the turn of one tick, n times (`arrow_of_straight_run_equal_power_of_one_tick`) |

## 2. What is put in, and why each is needed

Each of these is named, and stands in the statement.

| Put in by hand | In Lean | Without it |
|---|---|---|
| Legs come in whole ticks | `WholeTicks` | half a tick is open. For turns, a quarter turn to the left or to the right agree on every whole tick (`whole_ticks_leave_half_tick_of_turn_open`) |
| Every observer reads the same mark | `SameForEveryObserver` | an observer's own time also adds, and someone at three fifths of light speed gets five quarters for one tick. A run of four ticks can take five (`time_of_observer_adds_and_is_not_same_for_every_observer`) |
| The mark adds at rest | `AddsAtRest` | the product of the two readings looks the same to all, and after two ticks it is four (`size_of_step_is_same_for_every_observer_and_does_not_add`) |
| One speed of light, the same for all | `light` | the two readings are taken at it |

- *Every observer reads the same mark* asks **more** than own motion ([axiom 2c](../../../docs/AXIOMS.md)). Own motion says that no observer is singled out. It doesn't say that a mark on a path looks alike to all.
- *It adds at rest* is asked only of a path that stays. That it adds along a path that moves comes out.
- **A clock can do without whole ticks, if more is asked.** Adding over whole ticks leaves half a tick open, for a clock as for an arrow. If a clock's mark adds over any stretches of time, a run of r ticks carries r times the mark of one, for every fraction r (`clock_settles_every_fraction_of_tick`). For an arrow that way out seems closed ([next steps](#5-next-steps)).
- **Nothing here says how big one tick's mark is.** Pick any that is unchanged when put on nothing, as every number and every turn is, and some rule carries it (`every_mark_is_carried_by_some_rule`). So the assumptions also hold together. How fast an arrow turns is where mass would come in, and it is put in.

## 3. What it does for each side

**For relativity: a clock that moved counts less.** Take a clock that goes forward: one tick's mark is more than nought. When it has gone off straight and makes its n-th tick, one like it that stayed stands at a whole number N. If the first one moved at all, its mark is the smaller (`clock_that_moved_counts_less_than_clock_at_rest`). That a moving clock runs slow is on 4.1.5 for a frame. Here it is said of every clock that meets the assumptions and goes forward, as a count. When two such clocks *meet again* takes a bent path ([4.1.7.1](4_1_7_1__bent-paths/README.md)).

**For quantum theory: when two arrows add, only the difference in ticks shows.** Two paths start in step at two places, each goes straight, and they meet. One makes m ticks and the other d more. That their arrows add is quantum theory's own rule, put in here. The square of the sum is then the square of 1 plus d turns of one tick (`only_difference_in_ticks_shows_when_two_arrows_add`). Neither speed shows, nor how many ticks they share.

![Six pairs of arrows, the second turned on by nought to five ticks more. Below each, a patch from white to black, with the square of the sum: 4, 3.60, 2.56, 1.30, 0.31, 0.01](figures/tp2_only_the_difference_shows.png)

*Picture:* one tick turns the arrow by (4 + 3i)/5, about a tenth of the way round. With the same count the arrows line up. With five ticks between them they all but cancel.

Both results use the one statement, and the build checks that they do ([both sides](../../../docs/BOTH-SIDES.md)).

## 4. One word, two meanings

| | Here: a road | On [3.3.3.4.33](../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_33__paths-follow-clocks/README.md): a contribution |
|---|---|---|
| What it is | one line through space and time, with a count of its own | one thing followed through time; it may have a hand in several cells at once |
| What is done with it | its ticks are counted | its hands are added to others', and the odds are read off the sum |

**Can they be the same thing? One road can be one contribution, but a path with a hand in several cells can't be one road.** At best its hand in a cell is a sum over all the roads that lead there. That is how quantum theory reads it, and section 3 does it for two roads. What isn't shown is that each road brings the turn that its own ticks give.

One warning is known already. On the [checkerboard](../../3__quantum/3_1__why-i/3_1_2__checkerboard/README.md) every leg runs at light speed, so it has no ticks at all, and the arrow turns at the corners. There no single road carries this page's mark. Only a sum over roads could.

So for now the two share a word. Whether they are more is what step 4 below has to find out.

## 5. Next steps

- **Are whole ticks forced for an arrow?** Turns whose parts are fractions can't be halved without end (known: such turns are the four quarter turns and a free abelian group). So an arrow that adds over every fraction of a tick shouldn't turn at all. Whole ticks, or some grain of time, would then be forced and not put in. This rests on turns having parts that are fractions: with constructive reals for parts, an arrow can turn steadily and add over every fraction. It isn't in Lean yet, and is worth one short proof.
- **Step 2, bent paths:** done on [4.1.7.1](4_1_7_1__bent-paths/README.md). Travel along a curve costs time, and only the instant of turning is free. That is put in as two halves that can be judged one at a time.
- **Step 3, the straight path has the most ticks:** done on [4.1.7.2](4_1_7_2__straight-path-has-most-ticks/README.md), by one exact line for all legs at once. On [4.1.7.3](4_1_7_3__outer-arrows-cancel/README.md) the arrows of all paths with one turn are added, and the outer ones cancel. With any number of turns, each path counted once, they don't.
- **Step 4, what ticks?** A trial on [4.1.7.4](4_1_7_4__turns-make-the-tick/README.md): the turns do. Legs at the speed of light have no ticks, and with a weight for each turn all of them together tick. On [4.1.7.5](4_1_7_5__near-zigzags-decide/README.md) the zigzags near the straight path decide the total, so there big things go straight. Both run on square tiles that are put in by hand, the simplest version of a grid and not the most realistic one. On [4.1.7.6](4_1_7_6__gates-on-scattered-events/README.md) the same gates are tried on events scattered at random, in numbers: on a single scatter a clock goes straight only where events lie dense, though the net of forward and backward arrows is kept on every scatter (in Lean). [4.1.7.7](4_1_7_7__a-particles-age/README.md) asks it of a particle that passes from point to point: where it takes none along, the points it passes don't give its time. Why there are turns, and how much one weighs, is open. This is the open question, and until it has an answer this page is known physics, derived. *What it would take:* a process inside the model whose count no observer disputes.
- **Can the count hear the height?** The mark here is a rule on the step alone. [4.1.7.8](4_1_7_8__two-target-test/README.md) asks one count for two measured numbers, a higher clock's gain and a neutron's phase. It is passed in part, with one more rule that is proposed and [under review](../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted).
- **Does the same rule hold with no height?** [4.1.7.9](4_1_7_9__level-ground-test/README.md) asks one count for a moving clock's slowing and an electron's stripes. It passes, resting on that same proposed rule. [4.1.7.11](4_1_7_11__crowd-rule-link-by-link/README.md) says the rule link by link, since no two places share a zero to read arrows against.
- **Does the count hold round a loop?** On a spinning thing the count comes back uneven, by which way round one went. [4.1.7.10](4_1_7_10__spinning-earth-test/README.md) derives it from this page's count, leg by leg, and asks it for two measured numbers: clocks flown round the world, and a neutron on two roads round an area. It is passed, for roads of straight legs. The neutron's half rests on *Arrow*, that a thing has arrows at all, which is the first half of that same rule, and on *Tick*. Both are put in and under review.

## Assumptions

- The four of section 2.
- One line of space, flat. A step is read from its start as a time and a place, in fractions.
- Turns have parts that are fractions and are of length one ([the unit circle](../../../lean-library/FusedAlgebra/Foundations/Lean_7_2_2__ComplexNumber.lean)). The main statement itself takes any marks at all, and any way to put them together.
- That a clock, or an arrow, *has* such a mark is a reading. It isn't derived, and nothing is added to [the axioms](../../../docs/AXIOMS.md).

## Known vs new

| Piece | Status |
|---|---|
| Proper time, and that a moving clock runs slow | Known (Einstein 1905, Minkowski 1908) |
| The phase along a path as mass times proper time | Known (de Broglie 1924; textbook) |
| Light readings that multiply to the square of the proper time | Known; the metric from a causally ordered set of events: K. H. Knuth and N. Bahreyni, [A potential foundation for emergent space-time](https://arxiv.org/abs/1209.0881) (2012) |
| Why proper time and not another invariant | A 2025 derivation of quantum amplitudes *picks* it as "the simplest choice" and says others are possible: K. Sajnoko, K. Dębski and A. Dragan, [The relativistic reason for quantum probability amplitudes](https://arxiv.org/html/2512.10497v1). For a straight run the assumptions above leave no other. Bent paths are where the others come in ([4.1.7.1](4_1_7_1__bent-paths/README.md)) |
| One statement for numbers and turns, on whole ticks, with a counterexample for each assumption, in Lean without real numbers or choice | A retelling of known facts, and short. Not searched for in print |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): four checks in exact fractions, about a second. They test the statements on samples. The proofs are in Lean.
- [`figures.py`](figures.py) → [`figures/`](figures/): tp1 and tp2.
- Worked values of the definitions: [`CausalCompositionTest`](../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7__TicksAlongAPath.lean).
