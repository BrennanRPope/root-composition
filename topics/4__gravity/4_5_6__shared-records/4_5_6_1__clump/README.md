**Tree [4.5.6.1-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Quantum-gravity bridges › [4.5.6 shared records](../README.md)

# A clump of extra meetings: do ties and counting still agree, and does the tie answer in proportion?

> **Names:** "tie", "path" and "shared past" are as on [4.5.6](../README.md); a "light path" is the way light goes, not one of the paths a tie counts. A "clump" is a patch of a history with extra
> meetings; it stands in for energy only as a first try.

**Dec 25, 2026. No, to both.** Counting sees the clump and ties don't. In flat space no clump of extra meetings changes the tie at all, whatever
its size, shape or place, and no hole does either, while the shared count moves by up to 276 of 465. In a growing row, where
the tie has room to rise, it moves by 0 to 5 paths and not in proportion. **What the miss teaches:** when meetings tie as fully as they
can, flat space is already tied to the limit, so there is nothing left for energy to change. A link to gravity needs an
empty state that is tied *below* that limit.

Checked: 7 checks, whole numbers only ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), a few seconds). No Lean.

![Left, two places joined by a red dashed V, with a clump inside the V, one on it, and one in the shared past below. Right, the change in each reading against the size of the clump in flat space: counting scatters up to 276, ties stay at zero.](figures/cl1_clump.png)

## Set down before the run

**The test.** Take 4.5.6's flat history. In one patch of it, w cells wide, let the cells meet e extra layers. That clump holds
M = w·e/2 extra meetings. Read two places on either side of it both ways, by ties and by counting.

**A. Agreement.** *Pass:* half the tie of the stretch between is still the number of layers back to where the two pasts first touch,
counted along the light path and in the layers the cells themselves live through, within 2; and the shared count changes by the meetings the changed pasts take in. *Miss:* anything else.

**B. Proportion.** *Pass:* the change in the tie is c·M with one c, within 10%, for clumps of the same M but different width, depth
and place, as long as M is small and the clump lies between the two places. *Miss:* no change, a change that depends on shape or place, or one that
stops growing at once.

**Expected.** A passes. B misses in flat space, because the stretch is already tied as strongly as its number of cells allows
(the tie equals the gap), so extra meetings have nothing left to add. If so, try the same clump where the tie is below that cap (a growing row), and
take meetings away instead of adding them.

## What happened

**A, agreement: a miss.** For wide clumps half the tie still gives the time back to the first shared past, within the 2 layers allowed on each
side. A tall thin clump, 4 cells wide and 8 layers deep, breaks it (5 over, where 4 was allowed, K4): the cells live through more layers, and
the tie can't follow, because a stretch of 60 cells can't be tied by more than 60. The larger split is in the count. It reads a clump
anywhere in the shared past as more spacetime, while the tie reads the same flat space as before (K1).

**B, proportion: a miss, as expected in flat space.** The change is exactly 0, for 32 clumps and 16 holes (K1, K2). In a growing
row the tie sits below its cap (60 to 75 paths across 100 cells). A clump inside the stretch still changes nothing (K5), and one
on the light path changes the tie by 0 to 1 for 12 to 15 meetings and by 0 to 5 for 60, depending on its shape and
place (K6).

**Why.** *Shape:* the tie is the cheapest cut, a line that runs down the light paths from both places to where their pasts touch. It
only feels what lies on that line. Counting feels everything inside. So the two agree when the history is the same everywhere, which fixes the inside from the edge, and part ways when it isn't.

## What it could become

In the known routes to Einstein's equation the empty state is tied below the limit, and a little energy changes the tie of a small ball by an amount fixed by the energy
(Jacobson 2016; Faulkner and others 2014). Jacobson's starting point is that empty space is tied as much as it can be *at fixed
volume*, so that small changes cost nothing to first order. The flat history here has that property in the plainest way: at a fixed number of
cells, no clump or hole changes the tie. What it lacks is the other half, a rule for how energy changes the volume itself.
What that would take:

1. **Meetings that tie less than fully,** with an empty state that stays below the cap by itself.
2. **An energy that is not the number of meetings.** Extra meetings are extra events, so extra spacetime volume; that is what counting reads.
3. **A place for the clump to act on the light path,** as mass bends light, rather than only add to what is inside.

The next small test, meetings that tie only in part with an empty row that stays below the cap, is on
[4.5.6.2](../4_5_6_2__part-ties/README.md). It also shows that a clump of extra meetings inside a stretch could never have moved the tie, at any strength.

## Assumptions

- As on 4.5.6: one direction of space, fully tying meetings, untied births. A clump is a patch whose cells meet extra times among themselves.
- The tie is the cheapest cut; that this is the exact entropy was checked on 4.5.6 (H1) for plain histories, and is assumed here for clumps and holes.
- "Time back to the first shared past" is the shortest pair of longest chains down to a shared meeting.

## Known vs new

Known: the cheapest-cut picture and its limit by the number of cells; Jacobson's hypothesis and the first law of
entanglement. Ours: the test and its two misses, a statement about this model only.

## Sources

T. Jacobson, [arXiv:1505.04753](https://arxiv.org/abs/1505.04753) (2016); T. Faulkner, M. Guica, T. Hartman, R. Myers and
M. Van Raamsdonk, arXiv:1312.7856 (2014); A. Nahum, J. Ruhman, S. Vijay and J. Haah, [arXiv:1608.06950](https://arxiv.org/abs/1608.06950) (2017).

## Files

[`clump.py`](clump.py), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) cl1.
