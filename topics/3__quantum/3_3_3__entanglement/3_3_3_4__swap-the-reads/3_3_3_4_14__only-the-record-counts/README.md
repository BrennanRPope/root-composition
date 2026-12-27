**Tree [3.3.3.4.14-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# If only the record counts, the odds are the squares

**What this is.** The second of three inputs that the growing log of [3.3.3.4.12](../3_3_3_4_12__a-tie-in-a-growing-log/README.md) took by hand: how often each answer comes. On [3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md) the log got one record for all its paths, an arrow for each way the values on them can stand. This page shows how much the record settles once nothing else is allowed to count. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for every log: any number of paths, readings and ties.** Suppose logs that leave the same record come equally often. Then how often a log comes is the sum of the squares of its arrows, over its scale. No square goes in. Neither does "equal arrows are equally likely", nor "a zero arrow never happens", nor even that chances are positive.

![Three arrows, 3, 2 and 1 long. One turn each cuts them into 9, 4 and 1 arrows of length one, drawn as small squares inside a square of side 3, 2 and 1. All the small arrows are alike, so the odds are 9, 4 and 1 in 14](figures/oc1_cut_and_count.png)

*The picture:* cut every arrow's square into unit squares. They are all alike, so all that is left to do is count them.

Lean, 398 lines, with no real numbers and no choice: [`Lean_3_3_3_4_14__OnlyTheRecordCounts.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_14__OnlyTheRecordCounts.lean). Checked besides: 4 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

**Given**
- *a log* of steps on one record. It starts with every path at rest. A step is a turn (which mixes arrows by whole numbers and keeps squares, up to a scale), or a reading, which writes an answer and keeps the arrows that agree with it;
- *shares*: each log has a share of the runs, a value in any commutative ring, such as a fraction. A reading splits a log's share among its answers. A step that writes no answer leaves it as it is, and so do fresh paths left idle beside the log;
- *only the record counts*: two logs whose records are the same, up to scale, have the same share.

**Then**
1. `odds_are_squares`: scale × share = (sum of the squared arrows) × (share at rest), for every log;
2. `answers_by_squares`: ask a log any question about what stands on its paths. Each answer's share is the sum of the squares behind it, times one number that is the same for all questions and answers. So equal arrows are equally likely, whatever was written before;
3. `zero_never_happens`: a log whose record is all zeros has share zero;
4. `squares_are_shares`: the squares do obey the rules, so there is such a rule of shares, and this is the only one, up to the share of the whole.

## How it was done

**1. Nothing splits into two nothings.** Take a log whose record is all zeros. Put a fresh path beside it and read that path. Either answer leaves a record of zeros too. So the share of the log is the sum of two shares, each the same as itself: twice the share is the share. It is zero.

**2. One arrow can stand anywhere.** A log with a single live arrow can have it carried to any other place by a turn. No answer is written, so the share stays (`one_arrow_alone`).

**3. Cut the square.** An arrow of length three, with fresh paths at rest beside it. One turn spreads it over nine arrows of length one (`cut_open`; the turn is the mirror of [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md)). By step 2 the nine are alike. So the arrow of length three is worth nine of them (`worth_its_square`).

**4. Set the scale.** Take the same log with its readings left out. Every run goes through it, and its squares add up to its scale. Cut it into the same unit arrows, and their price is known.

The same four steps serve every log at once. No sizes are gone through, and nothing is taken to a limit.

## What the script adds

- **Rivals fail.** Fourth powers, "every live arrow alike", "every place alike" and "the whole, squared" each break one of the rules (S2).
- **Nothing is left free.** With the shares as unknowns and the rules as equations, for four sets of arrows, one free number remains: the share of the whole (S4).

## What is still assumed

| | |
|---|---|
| **No longer put in** | the squares; that equal arrows are equally likely; that a zero arrow never happens; that the reading order never shows |
| **Counting (axiom 1a)** | each run through a reading writes one answer |
| **The one input: only the record counts** | drawn from smaller parts on [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md): counting, idle paths, a next step that reads the record (axiom 3a in [AXIOMS](../../../../../docs/AXIOMS.md)), and steps that are what they do (core result 2.14) |
| **Arrows that can cancel** | earned but for one reading. That a cell's values are numbers with turns, a half turn being minus one, is core result 2.9 (values are complex, C82), and 2.10 carries it to many cells. That a birth may mix the arrows of different answers, by a turn that keeps squares, comes from the clock's own tick between two neighbouring cells, on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md); it reads a path's answers as places. The proof uses any whole-number turn of any paths |
| **Drawn from this on the next page** | the fair coin inside the growing log ([3.3.3.4.15](../3_3_3_4_15__a-coin-nobody-holds/README.md)) |

On [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md) the squares came from three inputs, for one tie: the order never shows, only the table counts, a zero arrow never happens. Here one input does the work of all three, for any log.

**What each theory gives.** Quantum theory: arrows that turns can mix. Relativity: which far end is read first makes no difference. That now comes out: far-apart births leave one record in either order (3.3.3.4.13), so they have one share.

## What came of it

**A lead worth following? Yes.** Three inputs became one, and the one is a sentence about records, which is what the theory is about.

**What it could become**
- *Only the record counts, derived.* Done on [3.3.3.4.16](../3_3_3_4_16__why-only-the-record-counts/README.md), from locality read on records, grouping and counting.
- *A finite pile of runs.* A share here is a fraction. For any finite set of logs a large enough pile of runs has these counts exactly; one pile can't serve every log there could be.

## Set down before the proof

[3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md) took away the rule that one end reads the other. The log now keeps one record for all paths, an arrow for each way the values on them can stand. How often each answer comes is still put in by hand. This page asks how much of that is forced.

**Given**
- a log of steps on one record: turns (which keep squares, up to a scale), fresh paths at rest, and readings that write an answer and keep the arrows that agree with it;
- each log has a *share*, how large a part of the runs go that way. A reading splits the share of a log among its answers. A step that writes no answer leaves the share as it is;
- **only the record counts:** two logs with the same record, up to its scale, have the same share. Whatever else was done or written along the way makes no difference.

**Then**
1. the share of a log is the sum of the squares of its arrows, over its scale. For every log: any number of paths, readings and ties;
2. so a zero arrow never happens, equal arrows are equally likely, and the order in which far-apart ends are read never shows. All three were inputs on earlier pages;
3. and the squares do obey the three rules, so the rules aren't empty.

*Pass:* one Lean argument for every log, with no case by case on sizes, no continuity, no order and no "chances are positive" assumed; no choice, no real numbers. *Miss:* a square, an even coin or a dead zero arrow anywhere in the givens; an answer for one tie or one size only.

**What each side supplies.** Quantum theory: arrows that turns can mix. Relativity: which far end is read first makes no difference; here that comes out instead of going in.

**Said beforehand.** "Only the record counts" is the one input left, and it isn't derived here. It is close to locality read on records (axiom 3a), which says that an update reads only the record; but it says more, since it speaks of how often runs get there. That squares follow once the odds depend on the arrows alone is an old idea: Everett (1957), Gleason (1957), Zurek (2003). What is wanted here is the finite, whole-number form, joined to the growing log.

## How the bars came out

A pass. Better than set down in one way: the shares needn't be numbers with an order at all.

## Assumptions

- The givens above. A turn may join any number of paths, and there is always room for a fresh one.
- Whole-number arrows, which cover every fraction up to scale.

## Known vs new

| Piece | Status |
|---|---|
| Odds that depend on arrows alone and add up must be squares | known: Everett 1957; Gleason 1957 in three dimensions and up |
| Fine-graining into equal arrows, and counting | known: Zurek 2003 |
| A zero arrow never happens, drawn from a fresh path read both ways | ours, small; not found in general knowledge |
| All of it finite, over any commutative ring, with no order, continuity or choice, as one Lean proof for every log | ours as a statement and a proof; not searched for beyond general knowledge |

## Sources

- H. Everett, "Relative state formulation of quantum mechanics", Rev. Mod. Phys. 29 (1957) 454.
- A. M. Gleason, "Measures on the closed subspaces of a Hilbert space", J. Math. Mech. 6 (1957) 885.
- W. H. Zurek, "Environment-assisted invariance, entanglement, and probabilities in quantum physics", Phys. Rev. Lett. 90 (2003) 120404.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) oc1.
