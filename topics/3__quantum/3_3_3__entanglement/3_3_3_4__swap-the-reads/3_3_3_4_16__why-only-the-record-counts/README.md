**Tree [3.3.3.4.16-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Why only the record counts

**What this is.** The growing log of [3.3.3.4.15](../3_3_3_4_15__a-coin-nobody-holds/README.md) has no tie, no odds and no coin put in. It leans on one input: *only the record counts*, so two logs that leave the same record come equally often. This page draws that input from smaller parts, each a reading of something the theory already has. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for any two logs.** Count the runs, let idle paths change nothing, let the next step read the record, and call two steps the same if they do the same to every record. Then only the record counts, and with it come the squares, the fair coin and the hidden order.

![Above, two pasts of different steps lead from one start at rest to one and the same record, and the question is whether they come equally often. Below, a look is put right after the start, asking whether the paths are still at rest. The answer is always yes, so the look costs no runs. After it both pasts do the same to any record, so they are the same steps](figures/wr1_look_at_the_start.png)

*The picture:* two paths to one place. Look at the start, where both still stand at rest. It costs nothing, since they are always found there. But after that look there is only one place left to come from, so two paths that end alike are one path.

Lean, 256 lines, with no real numbers and no choice: [`Lean_3_3_3_4_16__WhyOnlyTheRecord.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_16__WhyOnlyTheRecord.lean). Checked besides: 4 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about a second).

## The statement in full

**Given,** about shares of the runs, with values in any commutative ring where only zero has square zero, such as fractions:

| | In words | Reading of |
|---|---|---|
| `starts`, `splits`, `turns` | all runs start at rest; each writes one answer at each reading; a turn sends every run on | counting (axiom 1a) |
| `idle` | paths left idle elsewhere change no share | locality (axiom 3a) |
| `next_reads_the_record` | if two logs have the same record, whatever is done next splits both shares in the same way | locality read on records (axiom 3a) |
| `a_step_is_what_it_does` | two runs of steps that would leave every log with the same record, up to scale, leave the same share | meetings group (core result 2.14) |

**Then**
1. `rest_reads_as_rest`: paths at rest, looked at, are read at rest in every run;
2. `only_the_record_counts`: two logs with the same record, up to scale, have the same share;
3. `odds_from_local_rules`: scale × share = the sum of the squared arrows, for every log. Through `LocalShares.shares`, everything proved on 3.3.3.4.14 and 3.3.3.4.15 holds;
4. `squares_are_local_shares`: the squares obey all the rules, so the rules aren't empty.

## How it was done

**1. Steps that wipe out every record are never taken** (`wiped_out`). Put one more question after them. Both answers wipe out every record too, so they are the same steps, and each has the share of the whole. Twice the share is the share: it is zero.

**2. Rest is read as rest** (`rest_reads_as_rest`). Suppose some runs looked at paths at rest and read them as elsewhere. Their record is empty. An empty record looks the same from every place, so whatever they read next, each place comes equally often. The place where the paths started never comes, by step 1. So no place comes, and there are no such runs.

**3. Look at the start** (`from_one_start`). By step 2 the look costs no runs, and the record is as it was, so what comes next goes as before. But a look keeps only one place. Two pasts that end alike from there do the same to any record. So they are the same steps, and they have the same share.

**4. Two starts** (`only_the_record_counts`). If the two logs start at different places, one turn carries the first to the second.

The squares are never mentioned. They come afterwards, from 3.3.3.4.14.

## What the script adds

**Each part is needed.** Drop one, and something other than the squares fits all the rest:

| Dropped | What then fits |
|---|---|
| the next step reads the record | shares that are blind to where the paths started (W2) |
| a step is what it does | every place alike at each reading (W3) |
| a reading splits the share | every log has the share of the whole (W4) |

## What is still assumed

| | |
|---|---|
| **No longer put in** | that only the record counts; that a path at rest reads as rest; and, from the pages before, the tie, the odds and the coin |
| **Readings, not yet part of the theory** | the table above applies counting, locality and grouping to *how often* things happen. [AXIOMS](../../../../../docs/AXIOMS.md) speaks of records, and only its named reading "ensemble additivity" speaks of many runs. Whether to name these readings there is the maintainer's decision |
| **Arrows that can cancel** | earned but for one reading. That a cell's values are numbers with turns, a half turn being minus one, is core result 2.9 (values are complex, C82), and 2.10 carries it to many cells. That a birth may mix the arrows of different answers, by a turn that keeps squares, comes from the clock's own tick between two neighbouring cells, on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md); it reads a path's answers as places |

**What each theory gives.** Relativity: what stands idle far away changes nothing. Quantum theory: one record that all steps act on.

## What came of it

**A lead worth following? Yes.** The growing log's three inputs are now down to how records work, plus counting. One thing was left by hand here, that arrows of different answers mix by turns that keep squares. [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) goes for it.

**What it could become**
- *Why arrows mix.* Found for two neighbouring cells on [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md): the clock's own tick is such a turn.
- *One named reading in place of four.* They may all say "how often is read off the record, like everything else". What it would take: a wording that gives all four and compares no two pasts.

## Set down before the proof

[3.3.3.4.15](../3_3_3_4_15__a-coin-nobody-holds/README.md) has a growing log with no tie, no odds and no coin put in. One input is left: *only the record counts*, that is, two logs that leave the same record come equally often. That compares two different pasts, which locality doesn't do. This page asks for it from smaller parts.

**Given,** about shares of the runs, for logs of turns, readings and fresh paths on one record:
- *counting:* every run starts at rest; a reading splits a log's share among its answers; a turn sends every run on;
- *idle paths (locality, axiom 3a):* a path left idle elsewhere changes no share;
- *the next step reads the record (axiom 3a read on records):* if two logs have the same record, then whatever is done next splits the share of each in the same way. Nothing is said about how the shares of the two logs compare;
- *a step is what it does (core result 2.14, meetings group):* two runs of steps that would do the same to every record are the same steps, and leave the same share.

**Then:** two logs that leave the same record, up to its scale, have the same share. So "only the record counts" is a theorem, and with it the squares, the fair coin and the hidden order.

*Pass:* one Lean argument for any two logs, with "only the record counts" and the squares nowhere in the givens. *Miss:* a given that compares two different pasts; a path at rest assumed to read as rest; positive chances or an order assumed.

**What each side supplies.** Relativity: what stands idle far away changes nothing. Quantum theory: one record that all steps act on.

**Said beforehand.** The four parts are readings of pieces the theory already has, applied to how often things happen. The axioms themselves don't speak of how often. Whether these readings belong in the theory is the maintainer's decision.

## How the bars came out

A pass, with one thing to say plainly. The last given does compare two ways of doing things, but only when no record anywhere could tell them apart. The two logs of the result may differ on every other record, and share only the one they left.

## Assumptions

- The givens in the table. A turn may join any paths. Finitely many ways to stand.
- Together the givens say as much as "only the record counts" with counting does: the squares obey them all. The gain is that each part is a reading of a piece the theory has.

## Known vs new

| Piece | Status |
|---|---|
| Steps that can't be told apart are treated as one step | known, standard in the foundations of quantum theory (operational equivalence; Spekens 2005 on contextuality) |
| Odds that hang on the arrows alone are squares | known: Everett 1957, Gleason 1957 |
| "Rest reads as rest" from an empty record, and the look at the start that turns local rules into "only the record counts" | ours; not found in general knowledge, not searched for |

## Sources

- R. W. Spekens, "Contextuality for preparations, transformations, and unsharp measurements", Phys. Rev. A 71 (2005) 052108.
- H. Everett, "Relative state formulation of quantum mechanics", Rev. Mod. Phys. 29 (1957) 454.
- A. M. Gleason, "Measures on the closed subspaces of a Hilbert space", J. Math. Mech. 6 (1957) 885.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) wr1.
