**Tree [4.5.6.2-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Quantum-gravity bridges › [4.5.6 shared records](../README.md)

# Meetings that tie only in part: does a clump of energy show up in the ties?

> **Names:** "tie", "strand" and "shared past" are as on [4.5.6](../README.md). A "stretch" is a run of L neighbouring cells;
> its tie is its entropy, in units where one fully tied two-valued cell counts ln 2. "Share" is how much of a
> clump is present: 0 is empty, 1 is there for sure.

**What this is.** The follow-up that [4.5.6.1](../4_5_6_1__clump/README.md) asked for: an empty row whose ties stay below the cap, a clump that is
energy and not extra meetings, and the same two questions as before. Pass and miss were written down and committed before anything was run.

**Dec 25, 2026. Yes, for a trace of clump.** The tie of a stretch now answers in step with the energy inside it, at the strength known physics gives,
with nothing fitted: within 7% for twelve clumps of different energy, width, place and direction. **Two things stay open.** The proportion ends
once the clump is really there, and counting doesn't notice the clump at all. So this is the quantum half of the known route to gravity, not gravity.

Checked: 8 checks, by computer in ordinary decimals ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), half a minute). In Lean, with no real numbers and no choice: why
extra meetings inside a stretch can never show in its tie, and the exact split of a clump's effect into a part in proportion and a second-order part, for a
stand-in for the tie that needs no logarithm ([`Lean_4_5_6_2__PartTies.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_5_6_2__PartTies.lean)).

![Left, a stretch of cells with a wave packet inside, under a curve that is full in the middle and zero at the edges. Middle, measured against predicted change per share: twelve points lie on the diagonal. Right, the change as a part of proportion falls from 1 to 0 as the clump's share grows to 1.](figures/pt1_part_ties.png)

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

## What happened

**1. The empty row: a pass.** Two layers of meetings leave it as it was, and its tie grows as 0.6665·ln L. At 200 cells it is 4.5, where the cap is 139 (T1).

**2. Part ties alone: as expected.** From an untied start, every turn tried (0.4, 0.8, 1.2) climbs until doubling the stretch nearly doubles the tie (T2). Meeting only in part makes
that slower; it doesn't stop it. The first run was too short to show this at turn 1.2, so it was made longer; the bar was kept.

**3. A trace of clump: a pass.** Measured over predicted runs from 0.94 to 1.00 (T3). In plain words: *a clump's effect is π times the turn it makes while light goes from the middle of the stretch
to its edge*, less if it sits off centre. The shortfall is largest for the highest energy, where the steps of the row begin to show.

**4. A real clump: a miss, as expected, with one correction.** A tenth of the proportion is gone once the share is near e^(−slope), and half of it by about the square root of
that (T4a). The limit set down beforehand, h(s), was slightly wrong: packets that reach over an edge pass it by up to 0.11. The right limit adds what the tail changes outside the stretch (T4b).

**5. A turn is a mass: as expected.** At θ·R = 0.1 the constant holds (5%); at 0.4 it is off by 12%, at 1 by 30% and at 2 by 46% (T5). The empty row needs no such number: at θ = 0 the meetings only pass things on, and the ties live in the state.

**6. Counting: a miss, as expected.** No meeting is added, so the count of the shared past is the same with and without the clump.

**Why extra meetings could never do it.** *Equation:* cut(V C V′) = cut(C) for any step V that can be undone and stays on one side of the edge. *Shape:* stirring what is on one side of a
line moves nothing across it. One argument for every row, length and strength
(`tie_unchanged_by_steps_on_one_side`). The clump that does show is itself tied to something outside the row; that is what a share between 0 and 1 means.

## What it could become

| Step of the known route (Jacobson 2016) | Here |
|---|---|
| Empty space has ties below the cap and stays that way | yes, once the lowest state is put in by hand |
| A little energy changes the tie of a small stretch by 2π × energy × place weight | yes, for a trace of clump |
| The size of the stretch changes to make up for it | **missing**: nothing in the log makes the count follow |
| Every small stretch, in every direction | not tried: one direction of space, where gravity's equation says nothing |

The missing step can be written down. If a stretch had to keep its total tie, a clump that adds Δ would have to cost it about (3/2)·L·Δ cells, since the empty tie is (2/3)·ln L. **That would be a new rule, not a
result,** and it is only named here. What it would take to earn it: a reason in the log for a stretch to keep its total tie, and the same test with two or more directions of space.

## Assumptions

- One direction of space, a row of cells that hold free particles of the exclusion kind (at most one to a cell), all meetings alike.
- Put in by hand: that the empty row is the lowest state the meetings leave alone, and the turn θ when it isn't zero. The clump's outside partner isn't modelled; only its share is.
- Everything about the entropy is a computer check, not a proof. The Lean statements are about the links cut at an edge and the spread within, for any table and any trace.
- The bars in T4a were set after the first run; the prediction it tests (proportion ends near e^(−slope)) was set before.

## Known vs new

| Statement | Status | Where from |
|---|---|---|
| Tie of a stretch grows as a multiple of ln L | known | Calabrese and Cardy 2004 |
| First law of entanglement, and the weight 2π(R² − x²)/2R | known | Casini, Huerta and Myers 2011; Blanco, Casini, Hung and Myers 2013; on a chain of cells, Eisler and Peschel 2017 |
| The change can't pass 2π × energy × weight; entropy bounds of this kind | known | Casini 2008 |
| Meetings with a turn act as a mass | known | Bisio, D'Ariano and Tosini 2015 |
| The filled lowest state in stepped space and time | studied before | *The Dirac Vacuum in Discrete Spacetime*, arXiv:2412.03466 |
| Steps on one side leave entanglement unchanged; spread of free particles as links cut | known; the Lean proofs are ours | Klich and Levitov 2009 |
| The three misses side by side (extra meetings, a real share, the count) in one log of meetings | ours, a statement about this model | this page and [4.5.6.1](../4_5_6_1__clump/README.md) |

## Sources

P. Calabrese and J. Cardy, [hep-th/0405152](https://arxiv.org/abs/hep-th/0405152); H. Casini, M. Huerta and R. Myers, [arXiv:1102.0440](https://arxiv.org/abs/1102.0440); D. Blanco, H. Casini, L.-Y. Hung and R. Myers,
[arXiv:1305.3182](https://arxiv.org/abs/1305.3182); V. Eisler and I. Peschel, [arXiv:1703.08126](https://arxiv.org/abs/1703.08126); H. Casini, [arXiv:0804.2182](https://arxiv.org/abs/0804.2182); A. Bisio, G. M. D'Ariano and A. Tosini,
[arXiv:1212.2839](https://arxiv.org/abs/1212.2839); I. Klich and L. Levitov, [arXiv:0804.1377](https://arxiv.org/abs/0804.1377); [arXiv:2412.03466](https://arxiv.org/abs/2412.03466); T. Jacobson, [arXiv:1505.04753](https://arxiv.org/abs/1505.04753).

## Files

[`part_ties.py`](part_ties.py), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) pt1.
