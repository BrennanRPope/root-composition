# Proof golf: the halting problem in moves (Dec 11, 2026)

**Tree [9.2.5.3.11-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_11__GolfHalting.lean`

## What this is

The halting problem in moves: no checker can tell, for every program and input, whether the program halts. It is
the diagonal move's third use, now on programs, and with it the move is promoted (move set 1.3). Status: working.
Parent: [9.2.5.3 Proof golf](../README.md); the move's first two uses: [Cantor](../9_2_5_3_8__cantor/README.md) and
[Russell](../9_2_5_3_9__russell/README.md). Lean:
[`Lean_9_2_5_3_11__GolfHalting.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_11__GolfHalting.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, picking the next hole: "Halting problem".

**The result.** Proved for any programming system that can build the contrary program from a checker (every real
language can). 3 lines of proof under two short definitions. Programs are modelled abstractly, as anything with a
"halts on" relation; Turing machines themselves are not built (see Assumptions).

![A table of programs and inputs, H for halts and L for loops, with the contrary program as the flipped diagonal](figures/halting.png)

*Rows are programs, columns are inputs, H means the program halts on that input and L means it loops forever. If a
checker could fill in this table, we could build the contrary program d: on input q it does the opposite of program q
on input q (gold). d's row is the flipped diagonal, so it differs from every row at that row's own column. On its own
input, d would halt exactly when it loops.*

## The proof in moves

For any programs `Prog` with a relation `Halts p q`, and any checker h:

1. **suppose** h decides halting (`Decides`): h p q is yes exactly when p halts on q.
2. **build the contrary** (`ContraryExists`): a program d that, on input q, halts exactly when h q q says no.
3. Then d's row of h's table is the flipped diagonal, h d q = not (h q q).
4. **yield diagonal missing row witness** (third use, now promoted): no row is the flipped diagonal. So h does not decide halting
   (`halting_by_diagonal`).

## The scorecard

| Piece | Lines |
|---|---|
| `halting_by_diagonal` (the main proof) | 3 |
| `Decides`, `ContraryExists` (what is assumed) | 2 |
| **total** | **5** |

## What it means for the candidates

- **yield diagonal missing row witness**: three uses in three famous results on three different things (sequences, sets, programs).
  It is general (any table, any step that moves every value) and it is a classic theorem (Lawvere, 1969). **Promoted**
  under Brennan's Dec 10 rule as move set 1.3.
- **view as mirror about half** (was flip) stays a candidate: Cantor and Russell use it, but here the step is plain "not", since halting is yes or no.

## The journey

1. **Is it already here?** No halting proof in the proof index.
2. **How much to model.** A full proof would build Turing machines (or another language) and write the contrary
   program in it. That is a large build for core Lean and would hide the idea. The standard abstract form assumes only
   that the contrary program can be built, which is the one fact about programs the argument uses.
3. **Same move, new reading.** The table is "does p halt on q"; the contrary program is Russell's set in another
   costume; its own entry, "does d halt on d", is the question no answer fits.

## Assumptions

- `Prog` is any type and `Halts` any relation; the checker h is any function to yes/no.
- **Modelling assumption** (`ContraryExists`): from any checker, the system can build a program that halts on q
  exactly when the checker says q does not halt on q. True of every general programming language (run the checker,
  then loop if yes, stop if no), but not proved here for a concrete machine model.
- Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| The halting problem is undecidable | known (Turing, 1936) |
| As a diagonal argument / Lawvere's fixed-point theorem | known (Lawvere, 1969; Yanofsky, 2003) |
| Reading it as the same move as Cantor and Russell in our language | reframing (ours) |

No new mathematics: a known proof in our language, and the diagonal move promoted.
