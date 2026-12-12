# Proof golf: Cantor's diagonal in moves (Dec 11, 2026)

**Tree [9.2.5.3.8-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_8__GolfCantor.lean`

## What this is

Cantor's theorem reworked in moves, the first proof-golf hole on sets. No table with one row for each index holds
every sequence: read the diagonal, flip every entry, and the new sequence differs from row a at column a. The flip
is the operation itself, on dial −2. Status: working. Parent: [9.2.5.3 Proof golf](../README.md); the repo's first
proof of Cantor: page [0.3.6](../../../../0__trunk/0_3_6__infinities/README.md) (`cantor`). Lean:
[`Lean_9_2_5_3_8__GolfCantor.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_8__GolfCantor.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, picking the next hole: "Cantor diagonal"; on the call: "I'm excited about anything related
to sets ... It feels very fundamental, and I want to kind of work our way up fundamental to not so fundamental."

**The result.** Proved, globally, for any index set and any table. The proof is 4 lines in all, against 3 for the
repo's first proof, and the one trick in it is now a candidate move, **yield diagonal missing row witness**. What is new is the step
under it: the flip a ↦ 1 − a is a ◯[−2] 1, the operation on dial −2 with 1. It is the mirror about 1/2, and since 1/2
is not a whole number, it moves every whole number. That is the whole reason the diagonal escapes.

![A table of 0/1 rows with its diagonal flipped, and the flip as a mirror about 1/2](figures/cantor.png)

*Left: eight rows of bits. The diagonal (gold) is read off and every bit flipped (green row). The green row differs
from row 0 in column 0, from row 1 in column 1, and so on, so it is none of the rows; the same holds for any table,
however long. Right: the flip is the mirror about 1/2. It swaps 0 and 1 (and −1 and 2), and the only point it keeps,
1/2, is not a whole number.*

## The proof in moves

For any index set α and any table f, row a and column x holding the whole number f a x:

1. **view as mirror about half** (was **flip**, renamed on Brennan's review, Dec 11; the operation; not the older flip φₖ, see [naming collisions](../../../../../docs/NAMING-COLLISIONS.md)): s(b) = b ◯[−2] 1 = b + 1 − 2b = 1 − b (`view_as_mirror_about_half`).
2. **no fixed point**: 1 − b = b would need b = 1/2, so the flip moves every whole number (`view_as_mirror_about_half_moves`).
3. **yield diagonal missing row witness** (new candidate): the sequence g(x) = s(f x x) differs from row a at column a, so no row
   is g (`yield_diagonal_missing_row_witness`, `cantor_by_flip`).

## The scorecard

| Piece | Lines |
|---|---|
| `yield_diagonal_missing_row_witness` (the move) | 1 |
| `view_as_mirror_about_half`, `view_as_mirror_about_half_moves` (the flip on dial −2) | 2 |
| `cantor_by_flip` (the main proof) | 1 |
| **total** | **4** |
| The first proof (`cantor`, page 0.3.6, 0/1 sequences, flip by `not`) | 3 |

Lines are proof lines under each statement. One line longer than the first proof, and it says more: any table, any
step with no fixed point, and the step comes from the operation.

## What it means for the candidates

- **yield diagonal missing row witness** (new candidate; one real proof, though the register counts 3 because the two examples in the
  file use it too): any step that moves every value turns the diagonal into a sequence
  no row holds. The same move also gives the 0/1 version (`not` as the step, an example in the file) and is the
  shape of Russell's paradox (`naive_russell`, page 7.1.5.1.1), which isn't rewritten yet. It is Lawvere's
  fixed-point theorem (1969) read backwards. It stays a candidate until a second real proof uses it; the natural next
  ones are Russell and "no set of all sets".

## The journey

1. **Is it already here?** Yes: `cantor` on page 0.3.6 (3 lines, flip by `not`), its Mathlib port, and Russell's
   diagonal on page 7.1.5.1.1. So this is a rework, not a new proof, and it duplicates nothing: it adds the move and
   the operation under the flip.
2. **Looking for the operation.** On bits, dial −2 gives a ◯[−2] b = a + b − 2ab, exclusive or. With b = 1 that is
   1 − a, the flip. Its fixed point is where the mirror stands, 1/2, and the whole proof rests on that one point not
   being a whole number.
3. **Making it general.** Pulling the trick out as a move needed nothing about bits or numbers: any table and any
   step with no fixed point. That generality is why it also covers Russell's paradox.

## Assumptions

- f is any table on any type α (finite or infinite); its entries are whole numbers (`Int`) in `cantor_by_flip` and
  any type in `yield_diagonal_missing_row_witness`.
- The step needs only to have no fixed point. For the flip this is the line 1 − b ≠ b over the integers, closed by
  `omega` (core Lean 4).
- Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| Cantor's theorem (no table of sequences holds them all) | known (Cantor, 1891) |
| A step with no fixed point beats every table (the move) | known (Lawvere's fixed-point theorem, 1969, contrapositive) |
| The flip is a ◯[−2] 1, the operation's exclusive or with 1 | reframing (ours; exclusive or as a + b − 2ab is classical) |

No new mathematics: a known proof in our language, and a new candidate move.
