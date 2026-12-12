# Proof golf: Russell's paradox in moves (Dec 11, 2026)

**Tree [9.2.5.3.9-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_9__GolfRussell.lean`

## What this is

Russell's paradox reworked in moves, the second hole on sets and the second use of the diagonal move from Cantor's
hole. There is no set R holding exactly the sets that don't hold themselves: R's row would be the flipped diagonal,
and then R's own entry would have to equal its own flip, which only 1/2 does. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md); previous: [9.2.5.3.8 Cantor's diagonal](../9_2_5_3_8__cantor/README.md); the
repo's first proof, in the append-only log: [7.1.5.1.1](../../../../7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/7_1_5_1_1__properties-log/README.md) (`naive_russell`). Lean:
[`Lean_9_2_5_3_9__GolfRussell.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_9__GolfRussell.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, picking the next hole: "Russell next"; and "feel free to add candidates as you come across
them".

**The result.** Proved, globally, for any type of sets and any membership table, with no rule about which sets exist.
The proof is 1 line, against 3 for the first proof, because the whole argument is the diagonal move. The picture says
why it is a paradox and not just a gap: the question "is R in R?" asks for a point the flip keeps, and the flip keeps
only 1/2, half a member.

![A membership table with R's row as the flipped diagonal, and the flip crossing "stay put" only at 1/2](figures/russell.png)

*Left: rows are sets, columns are sets, 1 means "is a member". The diagonal (gold) says which sets hold themselves.
R's row (green) is the flipped diagonal. Add R as a column too: its own cell must be its own flip. Right: the flip
1 − m crosses the line "stay put" only at m = 1/2. A bit is 0 or 1, never 1/2, so R isn't a set.*

## The proof in moves

For any type of sets α and any membership table mem (row s, column x):

1. **view as mirror about half** (candidate, was flip, from 9.2.5.3.8): m ◯[−2] 1 = 1 − m, and it moves every whole number (`view_as_mirror_about_half_moves`).
2. **yield diagonal missing row witness** (candidate, second use): the flipped diagonal is no row of the table, so no r has
   mem r x = flip(mem x x) for every x (`russell_by_flip`; with yes/no membership and `not`, `russell_bool`).

The log form of page 7.1.5.1.1 (`naive_russell`: a log is `Nat → Nat → Bool`) is the case α = the entries, an example
in the file.

## The scorecard

| Piece | Lines |
|---|---|
| `russell_by_flip` (the main proof) | 1 |
| `russell_bool` (yes/no membership) | 1 |
| The first proof (`naive_russell`, page 7.1.5.1.1) | 3 |

The diagonal move and the flip are shared with Cantor's hole and not counted.

## What it means for the candidates

- **yield diagonal missing row witness**: two real proofs now (Cantor, Russell). I'm keeping it a candidate for now: the two are the
  same argument on two readings (sequences, sets), so they don't yet show it working somewhere unrelated. The test for
  promotion is a third use that looks different, like the halting problem or Gödel's first incompleteness theorem,
  which are the same move on programs and on sentences.
- **view as mirror about half** (was flip; new candidate, added under Brennan's "feel free to add candidates as you come across them"): the
  operation on dial −2 with 1, m ↦ 1 − m, the mirror about 1/2, and the fact that it moves every whole number. Two
  uses (Cantor, Russell).

## The journey

1. **Is it already here?** Yes: `naive_russell` on page 7.1.5.1.1, for the append-only log, by case split on the bit.
   So this is a rework, and it duplicates nothing: it makes the general version (any sets, any membership) a one-line
   use of the diagonal move.
2. **Where the paradox lives.** Cantor's hole showed the flip is the mirror about 1/2. Russell's question "is R in
   R?" is the flip's own fixed point, so the paradox sits exactly on the mirror. This also says what the case split in
   the first proof was doing: checking both sides of the mirror.
3. **What the log page adds.** Page 7.1.5.1.1 shows the way out: under the append-only rule (a test may look only at
   earlier entries), Russell's entry exists and harmlessly collects everything before it. In the table picture, the
   rule blanks out the diagonal, so there is nothing to flip.

## Assumptions

- α is any type of sets; mem is any table, with whole-number entries in `russell_by_flip` (1 = member, 0 = not, though
  any whole numbers work) and yes/no entries in `russell_bool`.
- No set-existence rule is assumed: the theorem says Russell's row is missing from every table, whatever sets exist.
- The flip's no-fixed-point fact is `view_as_mirror_about_half_moves` (page 9.2.5.3.8, by `omega`). Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| Russell's paradox (no set of all non-self-members) | known (Russell, 1901–02; letter to Frege, 1902) |
| As a diagonal argument / Lawvere's fixed-point theorem | known (Lawvere, 1969; Yanofsky, 2003, "A universal approach to self-referential paradoxes") |
| In many-valued logic Russell's sentence takes value 1/2 | known (Łukasiewicz-style logics; the fixed point of 1 − m) |
| Reading it as the operation's flip on dial −2 meeting its mirror | reframing (ours) |

No new mathematics: a known proof in our language, the diagonal move's second use, and one new candidate.
