**Tree [3.3.3.4.23-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# The sine pull, seen on arrows

**What this is.** The clock net pulls neighbouring clocks together by the *sine* of the gap between them ([4.4.29.33](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/README.md)). Core result 2.11 allows only straight pulls, so the two clash ([AXIOMS](../../../../../docs/AXIOMS.md)). This page asks whether the sine is a straight pull after all: one on *arrows*, seen as angles. Parent: [3.3.3.4](../README.md).

**Dec 25, 2026. The pull is; the clock isn't.** The sine is exactly the sideways part of a straight pull on arrows. But a clock is an arrow whose length is held at one, and a straight pull doesn't hold it. Holding it is a second step that isn't straight, and then the order shows. The clock net's own rule can't hide which of two far-apart clocks ticked first, and neither can the straight tick with a push that holds the length: both are proved. Two other ways to hold it were tried by script, and both show the order. **So the clash moves: from the pull to whatever holds the length, and that is put in by hand.**

![Two panels. Above, the pull from my arrow's tip to the neighbour's tip, split into a sideways part labelled the sine of the gap and a part along my arrow. Below, the next arrow falls short of the circle, and a second step puts it back](figures/sp1_sine_is_the_sideways_part.png)

*The picture:* the pull runs along the straight line between two tips. Seen from my arrow, its sideways part is the sine. But a straight line between two points of a circle cuts inside the circle, so here the next arrow is too short. From other starts it can come out too long.

Lean, over any commutative numbers and for any number of neighbours, with no real numbers and no choice: [`Lean_3_3_3_4_23__SinePullOnArrows.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_23__SinePullOnArrows.lean), with worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_23__SinePullOnArrows.lean). Checked besides by a script ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds).

## What was found

| | Its sine | Its length | Does it hide its order? |
|---|---|---|---|
| **The straight tick on arrows** | exact: how fast an arrow turns changes by the strength times the sines (`turning_of_arrow_tick_changes_by_sines`) | not held (`arrow_tick_changes_length_of_one_example`) | **yes**, for all weights, lengths and numbers of neighbours (`arrow_tick_hides_order`). *Proved* |
| **The clock net's own rule**, which adds the sines to the angle | the angle's step changes by the strength times the sines | held | **no.** A pull worked out from the sines in any way, if it hides its order, pulls the same at every gap, taken twice (`sine_pull_twice_equal_pull_of_no_gap_twice_if_order_hidden`). *Proved* |
| **The straight tick, held by a push along the arrow** | exact, as long as the last sine and the pull add up to one at most; beyond that no push can hold the length | held | **no**, at any strength but zero, with two or more neighbours alike (`strength_and_sine_product_is_zero_if_tick_held_by_push_hides_order`). *Proved* |
| **The same, held by a mirror** | changed | held | **no**, except at strength one with two neighbours. *Tried*: 37 strengths, exact fractions |
| **The same, held by dividing by the length** | scaled, by how far the length was off | held | **no.** *Tried*: one strength, three tenths, on 60 tables in floating point |

**Why the clock net's rule can't hide its order,** in three lines. Two gaps have the same sine when they add up to half a turn, such as a third and two thirds of it. Halfway between them lies the quarter turn, always. A hidden order says that the pull of the halfway gap, taken twice, is the two pulls together (`hidden_order_gives_middle_gap`). So the pull, taken twice, is the same at *every* gap as with no gap at all: a steady drift, and nothing that depends on the gap.

This doesn't need the strength, the number of neighbours or the exact form: any pull that is worked out from the sines will do, if the clock otherwise goes on turning as before. The step that the clock net's pages use is one of them (check N0).

**Why the pushed tick can't either.** The held straight tick is not of that kind: there it is the *sine* of the next turn that gains the pull, not the turn. So it needs its own argument. Let some neighbours, of strength N together, stand at a gap from a clock at rest. Tick twice through that gap, or once through the doubled gap. The first gives the sine of a doubled turn, the second N times the sine of the doubled gap. They agree only if the turn's cosine is the gap's own, so only if the sine wasn't scaled: N is zero, one or minus one. With two neighbours of equal strength, moving one asks that of the strength, and moving both asks it of twice the strength. Only zero passes both. Small gaps are enough, so the push can always hold the length there.

## What holds the length?

![Eight arrows in a ring, all of length one. Twenty straight ticks later they have eight different lengths](figures/sp2_lengths_drift.png)

None of the three things looked at on this page does. [3.3.3.4.27](../3_3_3_4_27__held-length/README.md) has the answer for every step that is straight on arrows, which is what hiding the order from a far step that adds pages leaves: if such a step reads the arrow's own hand and a neighbour's, it can't hold the length. The exception below composes turns and is not of that kind.

- **Undoing** doesn't. The straight tick is undone by the same rule run backwards (`arrow_tick_undone_by_itself`), and lengths still drift.
- **Its own zero, a turn and a size together,** doesn't. The straight tick has it (`arrow_tick_keeps_turn_zero`).
- **Odds that add to one** don't. A quantum tick keeps the total over all cells ([3.3.3.4.20](../3_3_3_4_20__two-mirrors/README.md)), not the length in each. The straight tick keeps one total too. In check L1, on a ring of 12 clocks in fractions, that total is exact while the lengths run from about a tenth to almost two.

The clock net's pages put it in at the start: "each cell holds a clock, a unit complex value". [4.4.29.33.1](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_1__free-sizes/README.md) let the lengths go and found the same from the other side: the net becomes straight, and it never settles.

## The one exception

With two neighbours and strength one, the straight tick is left + right − before. Put the length back by mirroring *before* through the direction of left + right. The result is **left times right, with before undone** (`square_of_sum_equal_squared_length_times_product`), and that hides its order (`composition_of_turns_hides_order`). It is 2.11's pull, on the turns themselves: straight, and it wraps round with the clocks. There is no sine left in it.

It doesn't stretch far. Of 37 strengths tried with the mirror, only zero and one hide the order with two neighbours, and only zero with three or six. One table shows why, the one with a halfway gap: the neighbours that moved stand at a gap g and weigh n together, and the clock itself with the level neighbours weighs m. What shows there is 2mn(n − m)·sin g·(1 − cos g) (check M3), and a strength has to clear it for every choice of who moved. With two neighbours of strength s, moving one gives n = s, m = 2 − s: zero at s = 0, 1 and 2. Moving both gives n = 2s, m = 2 − 2s: zero at 0, a half and 1. Only 0 and 1 are on both lists.

## Against the pages' own rule

- **The pull:** an exact match. Link cost 1 − cos is half the squared distance between two arrows of length one (`squared_distance_of_clocks_equal_twice_one_minus_cosine`), and that cost's pull is the straight one.
- **The step:** a match for small steps. The pages add the sine to the angle; the held arrow adds it to the sine of the angle's step. Halve the time step and the gap between them falls fourfold.
- **Small gaps:** there the sine is straight itself, up to the cube of the gap, and so is what shows of the order. The order still shows for small gaps, but faintly. The clash matters for large ones: kept turns, knots and the critical point.

## What came of it

**A lead worth following? Yes,** and it is a sharper question than the clash was: *what holds an arrow's length?*

**How a hidden order should be worded, if it is to be asked of arrows:**

> A step on the arrows of a shared record hides its order from a far step that adds and subtracts two pages of that record: nobody can tell which of the two went first. It is asked of the entries that the step writes, and not of a reading worked out from them, such as an angle, a length or an average.

**Why the far step has to add pages up.** Hiding the order from *itself*, used at two far-apart ends, is not enough on arrows: the rule "multiply the arrows together" does that and doesn't add. Against a far step that adds and subtracts, only a step that adds stays hidden, for arrows in whole numbers ([3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md)). A far mirror, half a clock's tick on arrows, does it too, along one direction ([3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md)).

**That wording does not give 2.11 back as it stands.** 2.11 speaks of values counted in steps, and its pull is a rest plus the gaps to the neighbours. A hidden order worded like this, against a far step that adds and subtracts, gives a pull on arrows that adds and keeps no rest. Against another far step a rest might stay. With an own zero that is a turn and a size, the arrow may also weigh *itself*, with no gap at all. On clock readings, 2.11 would then hold for small gaps, or for turns that compose. So there is a choice to make, and it is the maintainer's (*made Dec 29, 2026:* of readings for 2.11, and of arrows for a core result of their own, 2.16; see [3.3.3.4.24](../3_3_3_4_24__far-step-and-rest/README.md)): ask it of readings, and 2.11 follows, but the sine net is out as a rule for single readings; or ask it of arrows, and 2.11 has to be restated for arrows. Then the sine and 2.11 might both stay, as readings of a net of arrows, but no such net is built here.

*What the measured sine says about that choice.* The current between two superconductors goes as the sine of the gap between their phases. If a junction's phase were one reading that ticks by the sine, that would be a reading that shows its order. On the usual account it isn't: the phase stands for an average over arrows that take straight steps (check O1). [3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md) finds that when a run averages its pulls, nothing limits the shape of the pull. So the measured sine says nothing against a hidden order on readings.

No axiom page changes with this page.

**What it could become**
- *The sine as a summary.* Give each clock an arrow for every whole count that it can hold, instead of one hand. Then the cost 1 − cos is a step that passes one whole count to the neighbour, which is straight, and what it does to the count is the sine, on average (check O1 has the arithmetic). That is known physics, and it is how a junction between two superconductors can bend while the arrows under it stay straight. What it would take: such a net from the axioms, and a proof that its averages follow the clock net's pages. (Tried on [3.3.3.4.30](../3_3_3_4_30__what-sets-a-clocks-rate/README.md), with the count put in by hand: in trials they do, for as long as the average hand holds.)
- *A length held by something else.* A cost that holds the size near one is on the list of unproven pieces ([4.4.29.33.1](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_1__free-sizes/README.md)). It isn't straight either, so it is expected to show the order too (not tried).
- *An arrow that weighs itself.* 2.11 as it stands has no room for that term, and a hidden order on arrows does. In a wave it is what gives a rest rate, a mass. Whether it is allowed turns on which own zero an arrow has. Not worked out here.

## Set down before the proof

The clock net on this repo's pages holds a clock in each cell, a unit complex value, and pulls neighbouring clocks together at link cost 1 − cos. So the pull on a clock is the *sine* of the gap. Core result 2.11 allows only straight pulls, and [AXIOMS](../../../../../docs/AXIOMS.md) says that the sine isn't one. Yet the same cost, for clocks u and w, is |u − w|²/2, and the pull of that cost on an *arrow* u is w − u, which is straight. Is the sine that straight pull, seen as an angle?

**The ticks.** An arrow is a pair of numbers, a complex value. *The straight tick:* next = 2u − before + n·(l + r − 2u), for neighbours l and r and strength n. *The held tick:* the same, and then each arrow's length is put back to what it was.

**Part K, the link.** *Given* any arrows. *Then* the sideways part of the straight pull on u is n times the sum of the sideways parts of its neighbours, which for arrows of length one are the sines of the gaps; stated without angles, square roots or real numbers.

**Part L, the length.** Does the straight tick keep an arrow's length? If not, does anything that the repo has (undoing, a zero of its own, a tick that keeps the record's total) hold it?

**Part M, the hidden order.** The straight tick adds, so it hides its order. Does the held tick, on arrows of length one? For which strengths?

**Part N, the repo's own rule.** The pages step the angle itself: θ(next) = 2θ − θ(before) + h²·Σ sin(gaps), with small steps h. How close is the held tick to that rule: exactly, for small gaps, or for small steps?

*A yes:* the held tick gives the sine *and* hides its order at the strengths the pages use. Then the clash goes away.
*A no:* holding the length shows the order wherever the sine appears. Then the sine is not a step on single arrows with a hidden order, and the page has to say what it could be instead.
*A miss:* an argument that needs a table of cases for the strength; a held tick picked to suit one answer. More than one way to put the length back should be looked at.

**Said beforehand.** Known: the sine current between two superconductors (Josephson 1962), coupled clocks with a sine (Kuramoto 1975), and that a straight cost on unit arrows is 1 − cos. On paper K holds, the length drifts, and holding it is not a straight step, so a no for M is expected, with strength one as a possible exception. No axiom page changes with this page.

## How the bars came out

- **Part K: a pass,** for any lengths and any number of neighbours.
- **Part L: the length drifts,** and none of the three things looked at holds it.
- **Part M: a no.** Proved for the straight tick held by a push along the arrow, at every strength but zero with two or more neighbours alike, and for every pull on the angle worked out from the sines. Two other ways to put the length back are tried and not proved: a mirror at 37 strengths, and dividing by the length at one. The exception at strength one was expected, and has no sine in it.
- *A slip on the way.* The first draft gave the proof about pulls on the angle as the answer for the held straight tick, which is another rule. The push along the arrow then got a proof of its own.
- **Part N:** the pull is exact, the step matches for small steps.
- No table of cases was needed for the strength: the proof never looks at it.

## Assumptions

- As on 3.3.3.4.21: one table with a value for each thing read here and there, and the same rule at both ends.
- For the no: a clock goes on turning as before when nothing pulls, and its pull is worked out from the sines of the gaps, in any way.
- "The pull, taken twice, is the pull with no gap, taken twice" leaves room for a pull of half a turn on gaps that are not twice another gap. On a full circle every gap is twice another.
- For the pushed tick: strengths and arrows in fractions, or in any field where neither two nor three is nought (counting by threes, strength one slips through); a clock at rest with level neighbours stays at rest, one that turned with its neighbours turns on alike, and the sine of the next turn is the last sine plus the strengths times the sines. The order is asked about only on tables that hold no turn and one gap. With one neighbour alone, strength one passes that table; it shows the order on others (check M6, floating point).
- The mirror is checked in exact fractions at 37 strengths, and dividing by the length in floating point at one. Neither is proved.
- That far-apart steps never show their order is a given here.

## Known vs new

| Piece | Status |
|---|---|
| The current between two superconductors goes as the sine of the gap | known: Josephson 1962 |
| Clocks that pull each other by a sine | known: Kuramoto 1975 |
| On arrows of length one the squared distance is the cost 1 − cos | known: the classical XY model (Chaikin and Lubensky 1995) |
| Mirroring an arrow through its neighbours' sum keeps its length and the cost | known: over-relaxation, in lattice field theory (Creutz 1987; Brown and Woch 1987) |
| The cost cos passes one whole count between two neighbours | known: the quantum rotor picture of junctions (Tinkham 1996) |
| Free lengths make the clock net straight | known on [4.4.29.33.1](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_1__free-sizes/README.md) |
| A pull on the angle worked out from the sines, if it hides its order from itself, is the same at every gap, taken twice; and a straight tick held by a push along the arrow hides its order only at strength zero, with two or more neighbours alike | ours as a statement and a Lean proof; it is short, and it was not searched for in print. Not new physics |

## Sources

- B. D. Josephson, "Possible new effects in superconductive tunnelling", Phys. Lett. 1 (1962) 251–253.
- Y. Kuramoto, "Self-entrainment of a population of coupled non-linear oscillators", Lecture Notes in Physics 39 (1975) 420–422.
- P. M. Chaikin and T. C. Lubensky, *Principles of Condensed Matter Physics*, Cambridge University Press, 1995.
- M. Creutz, "Overrelaxation and Monte Carlo simulation", Phys. Rev. D 36 (1987) 515–519.
- F. R. Brown and T. J. Woch, "Overrelaxed heat-bath and Metropolis algorithms for accelerating pure gauge Monte Carlo calculations", Phys. Rev. Lett. 58 (1987) 2394–2396.
- M. Tinkham, *Introduction to Superconductivity*, 2nd edition, McGraw-Hill, 1996.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) sp1, sp2.
