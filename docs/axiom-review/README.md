# Axiom review, Dec 18, 2026: each axiom against the single-purpose rules

**What this is.** A read-only check of every math and physics axiom, and of the physics model's named assumptions,
against the project's axiom rules ([DECISIONS.md](../DECISIONS.md)): one job each, simple, composable, assume as
little as possible, rest on the finite work, and several assumptions holding up one axiom is a code smell. Most
fundamental first. It proposes changes and makes none: every change to an axiom waits on the maintainer's approval.
Status: review, Dec 18, 2026, run after axiom 6's flag came off, which suggested there was more to do in that area. Parent:
[AXIOMS.md](../AXIOMS.md); the physics pieces are counted on
[PHYSICS-WITHOUT-TUNING.md](../PHYSICS-WITHOUT-TUNING.md#one-job-each-every-physics-axiom-and-named-assumption).

<p align="center"><img src="axiom_review.png" width="100%" alt="Eleven axiom boxes, most fundamental at the top: 1a to 2c and 7c in green (passes); 7b and 3 in amber (split: two and three jobs); 7a and 6 in blue (could be derived, so could become a core result)"></p>

*Redraw with `python3 docs/axiom-review/axiom_review.py`.*

## The result in short

Most axioms pass. The work left is in four places, ordered by how much each would take off the axiom list:

1. **Axiom 6 could become a core result.** It is now proved from three smaller pieces (axiom 2b's own zero,
   locality, no signalling), which by the code-smell rule means it is no longer one assumption but a result. What it
   would take: name locality and no signalling as single-purpose pieces, at least one of them derived (below), and
   move axiom 6 to section 2 as a core result. *Since then (Dec 18):* locality became axiom 3a, no signalling was derived from it
   and counting by members (rounds 10 to 12, every dial), and axiom 6 moved to core result 2.11 (approved and merged). *Since Dec 29, 2026* it rests on the named reading *a hidden order* in place of counting by members.
2. **Axiom 3 does three jobs.** It says an update reads only a point and its neighbours, that the update moves toward
   them, and (as C82 reads it) that neighbours settle to exact agreement. The first is the same locality axiom 6's
   proof uses, so splitting it out would serve both. *Taken up Dec 18, 2026*: locality is now
   axiom 3a and agreement 3b, on a branch, merging once the maintainer approves.
3. **Axiom 7b does two jobs.** Its brackets-don't-matter part is already given by the count (axiom 1's operation
   groups, `CircleOp.circK_assoc`); its real content is that a record turns the same way its cells do, the one thing
   conjugation breaks (PHYSICS-WITHOUT-TUNING.md, second step). Stating only that would say what is actually assumed.
4. **Axiom 7a, and the named piece "a meeting is of two", could both be axiom 1 read on meetings.** If a meeting is a
   combined pick of two collections (1b, 1c), its record is a value of the same kind and there are only pairs.
   *Tested Dec 18 (round 13, [one joint zero](../../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_3__one-joint-zero/README.md), Lean):* read that way, the record
   groups for every k, the empty cell is its one zero, and 7a's rules hold; for complex cells the lifted record is the tensor product of the lifted cells, so "same set" means same kind. "Only pairs" fails if it means a record of
   pairs alone: then the empty cell wipes the record out, so the side picks (1b) carry the zero. What stays assumed is
   that a meeting is the combined pick, so 7a would become that one line. No axiom has changed.

## Each axiom

| Axiom | One job? | Verdict | What it could become, and what that would take |
|---|---|---|---|
| 1a collections | yes | passes | Nothing to cut: every "finitely many" elsewhere is this axiom. |
| 1b side picks | yes | passes | Gives a + b alone since the Dec 17 rewording. |
| 1c pair picks | yes | passes | Gives k·a·b; no k = 0 clause needed. |
| 2a points and neighbours | yes | passes | Finiteness comes from 1a. It is also the natural home of locality (see 3 and 6). |
| 2b own zero | yes | passes | "A turn and a size together" reads like two jobs, but it is one zero, one value; γ = 1 needs them as one frame. |
| 2c own motion | yes | passes | The relativity principle. Deriving it from 2b would be circular, since the speed ruler (C122) uses 2c. |
| 7a records are values | yes | could be derived | A meeting's record as a combined pick of the two cells' collections (axiom 1 on meetings) would make it a value of the same kind. Take: a Lean statement that the joint record of two cells is a pick count by 1b and 1c. Tested Dec 18: follows once a meeting is read as the combined pick (round 13). Drafted Dec 18 as core result 2.13, with that reading as the definition of a meeting (branch, pending the maintainer's approval). |
| 7b meetings group | **no, two** | split | Brackets on counts come from the operation's grouping (`CircleOp.circK_assoc`); what is left is *a record turns the same way its cells do*. Take: check that the C120 and `OneJointZero` proofs use only that, then reword 7b to it. Tested Dec 18: both jobs follow from 2.13's meeting (round 14); core result 2.14 since Dec 18 (approved and merged). |
| 7c meetings lose nothing | yes | passes | It is local reading's *nothing lost* half; the note saying so (not the rule) is pending the maintainer's approval. Tested Dec 18: follows from 2.13's meeting (round 15, the record keeps both cells); core result 2.15 since Dec 18 (approved and merged). |
| 3 agreement | **no, three** | split | (a) *An update reads only a point and its neighbours* (locality, also used by axiom 6's proof as "a far reading touches only the far cell"); (b) *it pulls toward them, not away* (a pull, not a push; the push runs away with no cheapest state, so this might come from the energy floor of step 6; tested Dec 18, 2026 in round 16 of [4.4.29.32.1.4](../../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md): a floor on the tick's kept quantity gives toward and bounds the strength, at most 1 per link on a line and 1/3 in three directions (round 19); it doesn't pick the strength, and the floor itself is assumed as axiom 3c); (c) *settles to exact agreement*, which C82 reads in and which is better kept as section 5's open question than inside the axiom. |
| 6 a pull is a meeting | yes, but held up by three | could become a core result | Proved (Dec 18) from 2b, locality and no signalling. If locality is 3(a) or 2a, and no signalling is either its own one-line axiom or derived, axiom 6 moves to the core results. A lead for no signalling: what a cell does may depend only on its own record and its neighbours', and a far frame's choice is in neither; that is 2a read on records. Tested Dec 18 (round 10 of the own-zero-tick page): it works for the pull, with locality now 3a (`localTick_iff_noSignal`, not through C98); round 11 does the same for the form of a reading, and the empty slot is read into 3a (approved). |

## The named physics pieces

The table on PHYSICS-WITHOUT-TUNING.md already splits the bundles (self-adjoint records into two, the field equation
into three, one sign of mass into three). What this review adds:

- **Stale row.** It still lists axiom 6 as flagged, "off if axiom 3's pull is shown linear". Both are out of date:
  the flag is off, and the route that worked was no signalling, not axiom 3.
- **Three pieces to add, from rounds 7 to 9:** *a reading here sees only the cell's mix*, *a far reading touches only
  the far cell* (locality) and *no signalling*. They hold up axiom 6 now, so they belong in the count.
- **Axioms 3 and 7a were in neither table.** This page counts them above.
- **γ = 1 still stands on seven pieces**, the most of any result. The cheapest cuts are the ones already named there:
  *fair to sliding points* from 2c, *at most two slides* from 2a.

## The math side

Every math core result stands on axiom 1's one chain (1a to 1c), which the rule allows (a chain whose links are easy to see may stay together). What sits above it is not an
axiom: Mathlib's finite sets (could move to core Lean), measures and real integrals (limits, kept as limits), and the
cited full cycle for every prime (could come from whole-number work). Nothing here asks for an axiom change.

## Assumptions

This is a reading of AXIOMS.md and PHYSICS-WITHOUT-TUNING.md as they stood on Dec 18, 2026, after axiom 6's flag came
off. No new Lean or checks were run for it. Every "could become" above is a proposal: the ones marked untested have no
proof or check behind them yet.

## Known vs new

The rules applied are the project's own. Splitting a principle into single-purpose parts is ordinary practice in axiomatics
(and in the operational reconstructions of quantum theory, Hardy 2001 and Chiribella, D'Ariano and Perinotti 2011,
which state principles such as causality and local tomography one at a time). The specific splits proposed here (7b to turning sense,
axiom 3 into three, axiom 7a from axiom 1) are new proposals for this theory, none yet tested.
