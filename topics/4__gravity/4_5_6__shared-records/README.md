**Tree [4.5.6-O](../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Quantum-gravity bridges · also at 3.3 · follows [4.5.4](../4_5_4__holographic-entropy-cube/README.md) and [3.3.3.4](../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/README.md), beside [4.4.32](../4_4__time-study/4_4_32__fair-grid/README.md)

# Shared records: does what two places share act like a distance?

> **Names:** "log" is the append-only record of [4.4.19](../4_4__time-study/4_4_19__append-only-log/), not a logarithm. An
> "entry" is one event in it. A "path" is a path through time: one cell followed from tick to tick. A "tie" is entanglement, counted in paths: the
> entropy of a stretch of cells. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

**Dec 25, 2026.** The order of events and a count of them give a spacetime ([4.4.32](../4_4__time-study/4_4_32__fair-grid/README.md)).
This page looks for the same spacetime from the quantum side, from what places share. **Yes, in two ways.**

- **Copied entries** (what both logs hold) give a true distance. This one is proved in Lean.
- **Entanglement** gives one too: half the tie of the stretch between two places is the time back to where their pasts first
  touch. Its triangle rule is a known entropy inequality, and the time reading is checked by computer, not proved.
- **On one history of meetings the two agree,** exactly in flat space and closely in a growing one, where both read back the
  expansion that was put in, and so the curvature.
- **The miss:** the agreement needs paths that move at light speed, and on the grid that is fair to every observer they
  can't.

Most parts are known; putting the two readings on one history, births included, is ours as far as we found.

Checked: 11 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about 15 seconds). Lean, free of choice and
of real numbers: [`Lean_4_5_6__SharedRecords.lean`](../../../lean-causal-composition/CausalComposition/Topics/Lean_4_5_6__SharedRecords.lean).

![Two histories drawn as rows of short bars, time running up. In each, two places at the top have pasts that spread downward, blue and orange, and overlap in green. A red dashed V runs from each place down to where the pasts first touch. In the growing history the V is shallower for the same gap.](figures/sh2_two_readings.png)

## The journey

### 1. Shared entries as a distance

Take a finite list of entries and places whose logs each hold some of them. Call two places *apart* by the number of entries
one log has and the other lacks. For one entry, with 1 for "has it" and 0 for "lacks it", that is the operation at dial −2:

  a ∘₋₂ b = a + b − 2ab (`disagree_is_dial_minus_two`).

At dial −2 a 0-or-1 value is its own undo, so the step from A to B composed with the step from B to C is the step from A to C
(`steps_compose`), and the pair term −2pq can only shorten it. Added over all entries:

  apart(A, B) + apart(B, C) = apart(A, C) + 2·(entries on which B alone differs).

So the triangle rule always holds, and what a detour costs is counted exactly (`apart_add_detour`, `apart_triangle`). More
shared means closer: apart = the two logs' sizes − twice the shared count (`apart_from_shared`). That this is a distance is
old mathematics (Fréchet, Nikodym); reading it as one dial setting is ours.

![Three overlapping circles, the logs of A, B and C, with two red entries only B has; beside them a triangle with sides 7, 7 and 10, where 7 + 7 = 10 + 2 × 2.](figures/sh1_apart.png)

### 2. Which kind of sharing is it?

**This count is classical.** Entries are copied: any number of places can hold the same one. Entanglement can't be copied. Three
facts keep the two apart.

- *Geometry needs the other sign.* For a spacetime read from entropies as holography does, A must share at least as much with B and C together as
  with each in turn ([4.5.4](../4_5_4__holographic-entropy-cube/README.md)). For copies it is the other way round, by exactly the
  entries all three hold (`shared_with_two`). Copies pass only when no entry is held three times (`no_triple_iff_shares_add`).
- *One full partner.* A two-valued cell fully tied to B can't also be fully tied to C: with two values and three places two of
  them always agree, a full tie flips sign when they are swapped, and a record equal to its own opposite is 0
  (`no_two_full_partners`). Two partial ties share a budget of three halves, where copies could reach two (`tie_budget`).
- *Where the limit comes from.* Counting doesn't know it. It comes from the record of two cells being their tensor product,
  core result 2.10, which rests on the named reading that meetings are combined picks. So it isn't put in here by hand, and it
  isn't free either.

Putting ties into the formula of step 1 fails: with A tied to B and B tied to C, "sizes less twice the shared amount" gives
−1, −1 and 2, which breaks the triangle rule (S2). The next step finds what works.

### 3. One history, two readings

Take a row of cells. In each layer neighbouring pairs meet. Two places in the last layer, a gap apart, can be compared twice:

- **by counting:** how many meetings lie in the past of both. This is order and counting, with copied entries.
- **by ties:** the entropy of the stretch of cells between them, that is, how strongly the stretch is tied to everything else.
  When meetings tie as fully as they can, it equals the cheapest cut through the history, in paths (known for random
  meetings; here checked exactly, by ranks of whole-number tables mod a prime, H1).

Ties read this way obey the triangle rule, since the entropy of two stretches together is at most the sum (known). And
the cheapest cut has a plain meaning. It runs down from both places and closes where their pasts first touch, crossing one
path a layer on each side:

  **half the tie = the number of layers back to the first shared past.**

In a flat history of age T that is exact at every gap: the tie is the gap itself, and the count is h(h + 1)/2 with
h = T − tie/2 (H2). One reads a time, the other an area, and they fix each other with nothing left over.

**Now let the row grow.** Slip fresh cells in at random between layers: an expanding universe, in one direction of space. The pasts of two places
now meet sooner than the gap suggests. Place by place, half the tie is still the number of layers back to the first shared
past, within 2 layers of 80, and both readings follow the known expansion with nothing fitted (H3), also when the
expansion stops halfway (H4). A flat reading would miss by 16 layers.

![Two charts. Left, half the tie against the gap: a straight line for flat space, bending below it for the two growing histories. Right, the count of shared meetings falling with the gap. In both, dots read from the history lie on the lines of the known space.](figures/sh3_agreement.png)

From ties alone the expansion rate comes out as 0.0096 a layer, from counting alone as 0.0100, with 0.0100 put in (H5). In one
direction of space the spacetime's curvature is twice the square of that rate, so both sides give the curvature, ties to 8% here and counting to within the fit's own step of 4%.

**A miss that found the right reading.** The first try compared the two whole sides, left of one place and right of the other.
In flat space that works too (the shared amount is 2T minus the gap), but with births it ran low, and the rate came out at 0.0078. A cut that
runs all the way back to the start can wander, and it slips through births, where a fresh cell has no past to cut. It falls short by about
0.6 times the square root of the birth rate (H6). The cut between two places can't wander: to close at all it must run as fast
as light. So the stretch between is the clean reading, and the whole sides are clean only when births are rare.

### 4. The fair grid: a miss that matters

The agreement above has paths moving one cell a layer, at light speed. A grid like that isn't fair: a fast observer sees
its count go ragged ([4.4.25](../4_4__time-study/4_4_25__cell-unit/README.md)). On the grid that *is* fair to every observer
([4.4.32](../4_4__time-study/4_4_32__fair-grid/README.md)), no step lies on a light ray. Counting still gives the gap there. But paths along its steps move at 1/√5
of light speed, 45%, seen from the frame halfway between them. The tie stops growing at 45% of the distance that light and
counting reach (G1), so a second number, the paths' speed, has to be put in, and it singles out one of the grid's rest frames.

![The fair grid's events with one place at the top; a wide blue cone, light's reach, and inside it a narrow red dashed cone, the paths' reach.](figures/sh4_fair_grid.png)

This is the sharpest thing the page teaches. **Fair counting wants no light-like steps, and faithful ties want nothing but light-like
paths.** Each side fails exactly where the other passes.

## The two targets

By the rule of [3.3.3.4](../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/README.md), each step is held against relativity and quantum theory together.

| Step | Relativity | Quantum |
|---|---|---|
| Distance from shared entries | passes: it uses only the order and the count, which every observer reads the same | fails alone: copied entries are a shared start, which stops at Bell's 2 (C71) |
| Distance from ties, paths at light speed | fails so far: the grid they run on isn't fair to a fast observer (C53) | passes: a fully tied pair reaches 2√2 and sends nothing (C72) |
| Distance from ties on the fair grid | fails: the paths pick a rest frame | passes, for the same reason |

No row passes both yet. What would: a set of events that is fair to every observer *and* has two paths in and two out at each
event, running arbitrarily near light speed. 4.4.32 finds rules that come as near light as you like (75%, 89%, 96%, …), each
in one rest frame. Whether many of them together make a history with no frame is open, and it is the next thing to try.

## What it would take to reach gravity

Nothing here is gravity. The expansion was put in, and both readings gave it back. To get Einstein's equation from ties, the
known routes (Jacobson 1995 and 2016; Faulkner and others 2014; Cao, Carroll and Michalakis 2017) need four things this page
doesn't have:

1. **Energy in the log,** defined without a space, so that "more energy here" means something.
2. **A rule tying the two:** a small change in energy changes the tie by a fixed amount. That amount is where G enters, and
   nothing in the axioms fixes it (C46).
3. **More directions of space.** With one, Einstein's equation says nothing. A cut is then a surface and the tie an area.
4. **An empty state that looks the same to every observer,** which is the fair-grid miss again.

The first small test is done, and it misses: a clump of extra meetings is seen by counting and not by ties, because flat
space here is already tied to the limit ([4.5.6.1](4_5_6_1__clump/README.md)). With meetings that tie only in part, a trace of energy does show in the ties, in proportion, while
counting doesn't follow ([4.5.6.2](4_5_6_2__part-ties/README.md)).

## Put in by hand

The row, its layers and its age; that meetings tie as fully as they can; that births are random, in pairs, and untied; the
expansion itself; and the unit (one path, one layer). Coming out: the distance, its triangle rule, the time back to the first shared past, and
the agreement of the two readings.

## Assumptions

- One direction of space. Each cell meets one neighbour a layer.
- "Tied as fully as they can" is a choice. Core result 2.10 says meetings tie cells, not how much. Weaker meetings tie more slowly (known),
  so their unit would differ.
- The known space is worked out layer by layer from the growth rate. The curvature 2 × rate² is for a row that grows steadily (de Sitter space).
- Lean: steps 1 and 2. Checks only: step 3 and step 4, on rows of up to about 2700 cells and 240 layers, with fixed seeds.
- A distance read from ties is a look-back time. For places far apart it grows more slowly than the number of cells
  between them, so short steps must be added up to get a length along the row. That adding up is a choice too, the same
  one Cao, Carroll and Michalakis make.

## Known vs new

| Piece | Status |
|---|---|
| Entropy as area; less entanglement pulls regions apart | known: Ryu and Takayanagi 2006; Van Raamsdonk 2010 |
| Networks of tied cells as geometry | known: Swingle 2009 |
| Distance from shared information, by shortest path, with the function and the path rule chosen | known: Cao, Carroll and Michalakis 2017 |
| Entropy as the cheapest cut through a history of random meetings; ties spreading in a light cone | known: Nahum, Ruhman, Vijay and Haah 2017; Calabrese and Cardy 2005 |
| Distance between unrelated events from their overlapping pasts | known: Boguñá and Krioukov 2024 (flat space, by another formula) |
| A growing network of cells as an expanding universe | known: Bao, Cao, Carroll and Chatwin-Davies 2017 |
| The size of a symmetric difference is a distance | known (Fréchet, Nikodym); as the operation at dial −2, with its slack, in Lean: ours (reframing) |
| One full partner | known: Coffman, Kundu and Wootters 2000; the sign-flip proof is short and probably folklore |
| Ties and counting read on one growing history, both giving the expansion rate; half the tie as layers back to the first shared past, births included | ours; not found in a short search |
| Births thin a cut to the start by about 0.6 × √(birth rate) | ours, numerical only |
| Fair counting and faithful ties fail in opposite places | ours, on the grids tried |

## Sources

- S. Ryu and T. Takayanagi, Phys. Rev. Lett. 96 (2006) 181602, hep-th/0603001.
- M. Van Raamsdonk, "Building up spacetime with quantum entanglement", [arXiv:1005.3035](https://arxiv.org/abs/1005.3035) (2010).
- B. Swingle, "Entanglement renormalization and holography", [arXiv:0905.1317](https://arxiv.org/abs/0905.1317) (2009).
- C. Cao, S. Carroll and S. Michalakis, "Space from Hilbert space", [arXiv:1606.08444](https://arxiv.org/abs/1606.08444) (2017).
- T. Jacobson, Phys. Rev. Lett. 75 (1995) 1260; "Entanglement equilibrium and the Einstein equation", [arXiv:1505.04753](https://arxiv.org/abs/1505.04753) (2016).
- T. Faulkner, M. Guica, T. Hartman, R. Myers and M. Van Raamsdonk, arXiv:1312.7856 (2014).
- A. Nahum, J. Ruhman, S. Vijay and J. Haah, [arXiv:1608.06950](https://arxiv.org/abs/1608.06950) (2017).
- P. Calabrese and J. Cardy, [arXiv:cond-mat/0503393](https://arxiv.org/abs/cond-mat/0503393) (2005).
- M. Boguñá and D. Krioukov, "Measuring spatial distances in causal sets via causal overlaps", [arXiv:2401.17376](https://arxiv.org/abs/2401.17376) (2024).
- N. Bao, C. Cao, S. Carroll and A. Chatwin-Davies, "De Sitter space as a tensor network", [arXiv:1709.03513](https://arxiv.org/abs/1709.03513) (2017).
- V. Coffman, J. Kundu and W. K. Wootters, Phys. Rev. A 61 (2000) 052306.

## Files

[`history.py`](history.py) (histories, cuts, shared pasts, exact entropies), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt),
[`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) sh1 to sh4.
