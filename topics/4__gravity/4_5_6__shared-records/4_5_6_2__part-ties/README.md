**Tree [4.5.6.2-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.5 Quantum-gravity bridges › [4.5.6 shared records](../README.md)

# Meetings that tie only in part: does a clump of energy show up in the ties?

> **Names:** "tie", "strand" and "shared past" are as on [4.5.6](../README.md). A "stretch" is a run of L neighbouring cells;
> its tie is its entropy, in units where one fully tied two-valued cell counts ln 2. "Share" is how much of a
> clump is present: 0 is empty, 1 is there for sure.

**What this is.** The follow-up that [4.5.6.1](../4_5_6_1__clump/README.md) asked for: an empty row whose ties stay below the cap, a clump that is
energy and not extra meetings, and the same two questions as before. The section below was written and committed before anything was run.

## Settled on paper first

**What is held fixed.** The number of cells in the stretch and every meeting stay the same with and without the clump. Only
the state changes. That is the comparison the known routes make (a small change around a state in balance, at fixed volume).

**Extra meetings can't be the clump, however partly they tie.** Anything reversible done among the cells of a stretch leaves its
tie to the rest unchanged, at any strength, and so does stirring the cells inside. So 4.5.6.1's zero wasn't only the cap: it was forced. A clump
shows in the tie only if it is itself tied to something outside.

**Is the strength of a meeting a number put in by hand?** Take the plainest meeting: two cells trade what they hold, with a turn θ between
"pass straight through" (θ = 0) and "bounce back" (θ a quarter turn). For θ = 0 nothing is put in. For any other θ the number is put in by hand, and it is known what it does: it
acts as a mass. Also put in by hand: that the empty row is the lowest state the meetings leave alone (all modes that turn one way filled). The log's rules
allow that state; they don't pick it.

## Set down before the run

The row is a line of cells with these meetings. The empty row is the lowest state they leave unchanged. A clump is one extra packet
with energy E (turn per layer), centre x and width w, present with share s.

**1. The empty row stays below the cap by itself.** *Pass:* unchanged by the meetings, and at θ = 0 the tie of a stretch grows as (2/3)·ln L within 3%, from 20 to 200 cells
(the usual one third, twice, because a row in steps has two places where filled meets empty). *Miss:* a tie in proportion to L.

**2. Part ties alone don't do it.** Start untied instead and run the same meetings. *Expected:* the ties climb until they are in proportion to L, for every θ strictly between the ends. *Miss:* some
θ settles low by itself.

**3. Proportion, for a very small share.** The change per unit share should be 2π·E·(R² − x²)/(2R) with R = L/2, averaged over the packet, and nothing fitted.
*Pass:* within 10% for packets of different energy, width, place and direction. *Miss:* a dependence on shape beyond that.

**4. Proportion, for a real share.** *Expected miss:* the change can't exceed the clump's own entropy, h(s) = −s ln s − (1 − s) ln(1 − s), so it stops being proportional once s is near
e^(−slope), the slope being the number in test 3. *Surprise:* proportion holding beyond that.

**5. A mass.** *Expected:* test 3's constant holds while θ·R is well below 1 and drifts away by more than 10% once θ·R is about 1.

**6. Agreement with counting.** *Expected miss:* no meeting was added, so the count doesn't move at all, while the tie does: 4.5.6.1 the other way round. *Pass:* anything
in the log's own rules that makes the count follow.
