# Proof golf: the pigeonhole principle in moves (Dec 11, 2026)

**Tree [9.2.5.3.10-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_10__GolfPigeonhole.lean`

## What this is

The pigeonhole principle proved in moves, the third hole on sets: more pigeons than holes, so two share a hole. On
the helix it reads: wind n + 1 different whole numbers onto the helix with n steps per turn, and two stand in one
column, whole turns apart. Status: working. Parent: [9.2.5.3 Proof golf](../README.md); previous:
[9.2.5.3.9 Russell's paradox](../9_2_5_3_9__russell/README.md). Lean:
[`Lean_9_2_5_3_10__GolfPigeonhole.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_10__GolfPigeonhole.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 12, 2026 (move set 2.0, copies of existing Lean or Mathlib facts dropped on review):* the candidate yield fits was dropped as a copy; the proof now calls core Lean's `List.Nodup.length_le_of_subset` directly. See [MOVES-VS-MATHLIB.md](../../../../../docs/MOVES-VS-MATHLIB.md). The story below keeps the names it had when written.

*Dec 11, 2026.* The next hole: the pigeonhole principle.

**The result.** Proved, globally, for any pigeons, any number of holes and any way of placing them. 6 lines in all,
and the repo had no pigeonhole proof before (checked in the [proof index](../../../../../docs/PROOF-INDEX.md)). Two
new candidates: **yield fits** (a list with no repeats inside another is no longer) and **yield collision witness pair** (the
principle itself).

![2, 7, 11, 15 on the 3-helix, and the same four as pigeons in three holes](figures/pigeonhole.png)

*Left: the whole numbers wound onto the helix with 3 steps per turn. Its three columns are the three holes,
remainders 0, 1, 2. Four numbers on three columns: 2 and 11 stand in column 2, three turns apart (11 − 2 = 9).
Right: the same four as pigeons in three holes.*

## The proof in moves

For a list of different pigeons P, a placing f and n holes (every f p < n), with more pigeons than holes:

1. **suppose not**: no two different pigeons share a hole.
2. **yield fits** (new candidate): then the holes used, f(P), have no repeats and sit inside the n holes, so there
   are no more of them than n (`yield_fits`).
3. But there is one for each pigeon, more than n. So two share a hole (`yield_collision_witness_pair`).
4. **wind** (on the helix): a number's hole is its column on the n-helix, its remainder mod n; two in one column
   differ by whole turns (`two_share_a_column`).

## The scorecard

| Piece | Lines |
|---|---|
| `yield_fits` (the move) | 1 |
| `yield_collision_witness_pair` (the principle) | 4 |
| `two_share_a_column` (on the helix) | 1 |
| **total** | **6** |

Step 1 is a proof by contradiction, a single one for every case, not a split into cases.

## What it means for the candidates

- **yield fits** (new candidate, 1 real use): the counting fact underneath. Euler's reshuffle move, yield fills
  (9.2.5.3.4), uses the same core fact inline, so it could be rewritten to use yield fits; not done in this round.
- **yield collision witness pair** (new candidate, 1 real use): the pigeonhole principle as a move. Likely uses ahead:
  Dirichlet's approximation theorem, the Erdős–Szekeres theorem, and every "two of them must match" step.

## The journey

1. **Is it already here?** No pigeonhole proof in the proof index; core Lean has the list fact
   `List.Nodup.length_le_of_subset`, which yield fits names as a move.
2. **Global, not by cases.** The textbook proof inducts on the number of holes. Counting the holes used, as a list
   with no repeats, does it in one step.
3. **The helix reading.** Holes as columns of the helix turn the principle into a statement about the wind move: n + 1
   points on n columns stack two in one column, a whole number of turns apart.

## Assumptions

- The pigeons are a list with no repeats (different pigeons); α is any type with decidable equality; holes are the
  numbers below n; f is any placing. "More pigeons than holes" is n < the number of pigeons.
- `List.Nodup.length_le_of_subset`, `List.pairwise_map` and `List.mem_range` are core Lean 4.
- Nothing is checked only numerically; the 3-helix example is decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| The pigeonhole principle | known (Dirichlet's "Schubfachprinzip", 1834; older in use) |
| Two of n + 1 whole numbers differ by a multiple of n | known (the principle on remainders) |
| Reading holes as the helix's columns | reframing (ours) |

No new mathematics: a known proof in our language, and two new candidates.
