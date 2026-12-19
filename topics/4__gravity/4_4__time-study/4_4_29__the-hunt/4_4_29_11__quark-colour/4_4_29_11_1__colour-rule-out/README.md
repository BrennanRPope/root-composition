# Colour, round 2: which kind of "three" can quark colour be?

**Tree [4.4.29.11.1-O](../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.11 quark colour](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 2, 2026, on a call, "Yes." to: "the quark colour run. It was waiting on the complex-numbers
> result, which is back now, so the 3D redo could run alongside the critical-point search."

**Result.** Before running anything in 3D, a rule-it-out test on paper: what kind of "three" could colour be? The only
three-slot turn the axioms already build in is a frame's three rulers. That can't be colour: it lets two quarks make a
colour-neutral pair, which would carry a fractional charge (4/3, 1/3 or −2/3), and no free particle with a fractional
charge has ever been seen. What colour needs is a **shared third of a turn**: three complex slots that can all turn
together by a third (ω = e^(2πi/3)) without anything changing. Two candidates pass: smooth complex turns of three slots
(SU(3), the known answer), and something much closer to the hunt's pictures, **three places, each with its own clock
hand, with the three hands' turns adding to zero**. They part only at two quarks with two antiquarks. Neither is in
the axioms yet; the second needs one rule the axioms don't have (the hands sum to zero).

![Panel 1: a frame's three rulers x, y, z (ruled out) and three places with clock hands a third of a turn apart (passes). Panel 2: a grid of six candidates against eight quark and antiquark counts; red cells are neutral states with fractional charge, which rule a candidate out; only "three places, phases sum to zero" and "smooth complex turns (SU(3))" have no red cell and a neutral three-quark state](figures/cr1_colour_rule_out.png)

## The journey

**1. Where round 1 left it.** In the flat crowd ([4.4.29.11](../README.md)) the odd strand always took the middle of a
row of three, but the row could point any way, so "which strand is odd" was a free angle, not three choices. Going to
3D doesn't fix that by itself: straight strands in 3D are the 2D picture stretched along a line, with the same free
angle, and an endless helix of three strands has a free screw motion that slides the odd strand from place to place.
So whatever makes three distinct colours has to break that freedom. Before building a 3D run to look for what breaks
it, we asked what the three would have to be, so the run knows what to look for.

**2. A test that needs no other theory's numbers.** The hunt's particle list
([4.4.29.7](../../4_4_29_7__particle-list/README.md)) gives quarks charges in thirds: every quark's charge is 2/3 more
than a whole number. So n quarks and m antiquarks have a whole charge only when n − m is a multiple of 3. Observation:
every free particle ever seen has a whole charge (fractional-charge searches find none). So a colour scheme must never
let a fractional-charged bunch be colour-neutral, because a neutral bunch is free to fly off. And it must let three
quarks be neutral, or the particle list has no proton. Counting neutral states is pure linear algebra: a state is
neutral if every turn of the scheme leaves it alone (checks.py, 8 of 8, about 2 s).

**3. Six candidates (panel 2).**

- **A frame's three rulers** (turned by SO(3), the turning part of axiom 2's frame). **Ruled out (C1).** Two quarks
  can be neutral (the plain dot product of two ruler directions), and so can three quarks plus one antiquark. The
  deeper reason: rulers are real directions, so a ruler and its mirror are the same kind of thing, and quark colour and
  antiquark colour can't be told apart.
- **Two slots with one left alone** (the 2 + 1 split a pair of coils or a 2-strand braid gives). **Ruled out (C2):** a
  lone quark in the spare slot is neutral, a free fractional charge.
- **Three places, real values, swaps only** (round 1's places with no turn of their own). **Ruled out (C3):** same lone
  quark.
- **Three places, each with its own clock hand, hands free** (axiom 2's own zero of turn at each place, complex values
  from C82). Fractional charges are never neutral, but neither are three quarks (C4), so no proton. **Ruled out within
  our particle list.**
- **Three places, hands' turns adding to zero.** **Passes (C5):** neutral exactly when n − m is a multiple of 3, with
  one neutral quark–antiquark state and one neutral three-quark state.
- **Smooth complex turns of three slots** (SU(3)). **Passes (C6)**, as known physics says it should.

**4. What the survivors share.** Both contain the turn "every slot advances a third", ω on each. That turn leaves a
bunch alone exactly when n − m is a multiple of 3, which is why both pass; the rulers don't have it (their only
"everything at once" turn is the identity). This is the known triality argument. Asking which SU(N) would keep every
neutral bunch whole-charged gives N = 3, 6, 9 (C8): with charges in thirds, the number of colours must be a multiple of
three, and three is the smallest. In the particle list both the thirds of charge and the colour turn come from the same
third of a turn of the triplet (4.4.29.7, L5), so here the two "threes" are one fact.

**5. Where the two survivors part (C7).** At two quarks and two antiquarks the places-with-hands scheme has 3 neutral
states and SU(3) has 2. The difference is that the places can only swap, not turn smoothly into each other: there is
no turn that makes "a bit of red, a bit of blue". In physics terms, the places version has no colour-changing gluons,
only the two that leave colour alone. That is what a 3D run can look at: does the odd strand only hop between three
fixed places, or can it be turned smoothly?

## What it means

- **A bound:** colour is not the frame's rulers. The 1 + 3 of spacetime and the three of colour are different
  threes, even though both are "three".
- **A target for the 3D run:** three distinct places for the odd strand, each with its own clock hand, and something
  that keeps the three hands' turns summing to zero. Neither the three fixed places nor the zero sum is in the axioms
  yet. Candidates to look at: the cell grain pinning the row (a cubic grid has three axes and a three-fold turn about
  its diagonal), the triplet's joined ends, and the full twist of three strands, whose turn on the operation's moving
  dial is a single number (4.4.29.7, L5) and so acts on every place at once.
- **Binding** (the 15 states held together) is not tested here. Round 1's notes found the odd strand's cost rising
  with distance (about 0.14 per unit before the box), a hint of confinement worth rechecking in 3D.

## Assumptions

- Quark charges are 2/3 mod 1 (from the ribbon-model particle list, 4.4.29.7, itself a forced fit).
- "Colour-neutral bunches can be free; coloured ones can't" is the standard reading of confinement, assumed here, not
  derived.
- Each candidate acts on three complex slots; the rulers' SO(3) is complexified for the count. Neutral states are
  counted for up to four quarks and antiquarks in all; the n − m mod 3 rule for the survivors holds at every size
  (a theorem about the centre), the counts are numerical.
- Nothing here is in Lean yet; the counts are exact linear algebra done in floating point (singular values against
  10⁻⁹).

## Known vs new

- **Known:** SU(3) colour and triality; the centre Z₃ linking colour to fractional charge (the Standard Model's group
  is really (SU(3) × SU(2) × U(1))/Z₆; see Tong, "Line operators in the Standard Model", 2017); SO(3) colour allowing
  neutral diquarks is a textbook reason for SU(3) over SO(3). Fractional-charge searches: Perl, Lee and Loomba 2009 (review).
- **Ours (a reframing, not new physics):** sorting the axioms' available threes against the test; finding that the
  frame's rulers fail and that three places with their own clock hands pass if, and only if, the hands sum to zero; and
  tying the colour count to the particle list's thirds through one third of a turn.

## Files

- `checks.py`: the counts and checks C1–C8; writes `results.json` and `checks_output.txt`. Run through
  `python3 tools/run_checks.py`.
- `figures.py`: draws `figures/cr1_colour_rule_out.png` from `results.json`.
