**Tree [3.3.3.4.10-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# No tie without a shared path

**What this is.** Where ties come from. Until now two links were handed in that didn't know of each other: which event comes *before* which, from relativity, and who is *tied* to whom, from quantum theory. Here both are read off one list: who met whom. (A *path* is a path through time: one thing followed from event to event, with a value on it.)

**Dec 25, 2026. Proved, in Lean, for any number of paths, values and meetings.** Follow two ends back in time, taking in every path they met on the way. If no path of one past was ever tied to a path of the other, the two ends are independent, whatever else went on around them. And the other way round, one meeting is enough to make any tie.

![Two nets of upright paths joined by crossbars, the meetings. Left: the past of end e, blue, and the past of end f, orange, share no path. Right: one early meeting, purple, lies in both pasts](figures/ns1_pasts.png)

Lean, 337 lines, with no real numbers and no choice: [`Lean_3_3_3_4_10__SharedTimePath.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_10__SharedTimePath.lean). Checked besides, by a script on 1000 random nets: 5 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

**Given**
- paths, each with finitely many values, and a whole-number arrow for each way the values can stand;
- a list of meetings, each turning the arrows of two paths together by a whole-number rule that keeps squares, up to a scale;
- a start that is untied between a group G of paths and the rest, and may be tied anyhow inside each;
- the **past** of an end, read backwards off the list: begin with its own path, and whenever a meeting touches the past so far, both of its paths belong;
- the table T of two ends: the squares of the arrows, added up over all other paths.

**Then** (`no_tie_without_a_shared_time_path`) if the past of e lies in G and the past of f outside it, T(a, b) · (all of T) = (row a of T) · (column b of T).

**And** (`every_tie_from_one_meeting`) for every two-by-two whole-number table t that isn't all zero there is one meeting that takes two untied paths, each at a certain value, to the arrows t.

## How it was done

**1. Write the two pasts first.** Meetings with no path in common trade places. So every meeting behind neither end can be moved to after all the others (`pasts_first`). *Shape:* slide the grey bars in the picture to the top.

**2. The pasts give a product.** The meetings behind e turn only paths of G; those behind f, only the rest. An untied start stays untied (`Meeting.on_mul`).

**3. The rest doesn't show.** The moved meetings touch neither end. Each keeps squares, so the sum of squares over its two paths takes its scale and nothing else (`meeting_elsewhere`). *Shape:* turning an arrow leaves its length alone.

**4. A product adds up to a product.** That is the table of e and f.

One pass through the list does steps 1 and 2 together, for every net at once. For the other half, the four numbers of t are the first column of a whole-number quaternion turn.

## What came of it

- **Two links become one.** "Before" and "tied" both come from the list of meetings. Relativity's past of an event is exactly what a tie needs.
- **The ties used so far can be made.** The even tie of [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md) is the table 1, 0, 0, 1. The path's half of a lopsided tie, as on [3.3.3.4.9](../3_3_3_4_9__height-not-arc/README.md), is another choice of four numbers.
- **Keeping squares is needed.** With any other whole-number meetings, 155 of 566 pairs of ends with separate pasts come out tied (N3).
- **Swapped ties fit.** Two pairs, and a meeting of one end from each: the outer ends never met, and over all runs they are independent. Sort the runs by what the middle showed, and each pile is tied (N5). The middle's result has to be brought to the ends to see that.

## What each theory gives, and what is put in

| | |
|---|---|
| **From relativity** | the past of an event, and that what lies outside it can be written later |
| **From quantum theory** | signed arrows. A meeting far away mixes them, and only kept squares cancel the cross terms |
| **Put in by hand** | the list of meetings; that meetings keep squares; an untied start; odds as squares, which 3.3.3.4.8 draws from a hidden order |

**An honest limit.** Shuffled cards obey the same sentence, more simply: no common cause, no tie. What is special to quantum theory is that it survives signed arrows, where separate shares don't simply add.

**What it could become.** The fixed log of [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) starts from a coin and a number for each pair. It isn't built from paths yet. *What it would take:* a log whose starts are counted out by the meetings themselves, so that one list writes the past, the ties and the runs.

If everything began tied to everything, the theorem is silent. Any moment at which the two groups are untied can serve as the start.

## Set down before the proof

So far a tie is handed in: the log is told who is tied to whom, and nothing says the two ends were ever together. This page asks where a tie can come from.

**Given**
- finitely many paths, each with finitely many values, and a whole-number arrow for each way the values can stand;
- a list of meetings. A meeting takes two paths and turns their arrows together: a whole-number rule that keeps squares, up to a scale;
- a start that is untied between two groups of paths, and may be tied anyhow inside each group;
- the *past* of an end, read off the list of meetings: the end's own path, and backwards from there every path that met one already in it;
- odds are squares, added up over whatever isn't read.

**Then**
1. *no tie without a shared path:* if the past of e lies in one group and the past of f in the other, the table of the two ends is a product: count(a, b) · all = count(a) · count(b). That holds whatever else meets, before, between or after;
2. *a shared meeting can make any tie:* every two-by-two whole-number table that isn't all zero comes from one meeting of two paths that start untied.

*Pass:* 1 for any number of paths, values and meetings, by one argument; both in Lean, no choice, no real numbers. *Miss:* "met" as a permission put in by hand; a product hidden in a given; a proof that goes through nets one by one.

**What each side supplies.** Relativity: the past, and that what happens outside it can be written later. Quantum theory: signed arrows, which cancel only if a meeting keeps squares.

**Said beforehand.** Known: standard for quantum circuits, and the common-cause principle goes back to Reichenbach (1956). Ties swapped onto ends that never met don't break it: over all runs their table is a product, and the tie shows only in runs sorted by the middle result. The squares are taken from [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md). The paths' log isn't yet joined to the fixed log with counted starts.

## How the bars came out

A pass, and both halves in one page: the plan put them at some 400 lines and two steps.

## Assumptions

- Finitely many paths and values, whole-number arrows, meetings of exactly two paths.
- A path keeps its name through a meeting.
- The second half is for paths with two values.

## Known vs new

| Piece | Status |
|---|---|
| Separate pasts give independent outcomes | known: standard for quantum circuits; for general theories, Henson, Lal and Pusey 2014 |
| No tie without a common cause | known: Reichenbach 1956 |
| Swapped ties | known: Żukowski, Zeilinger, Horne and Ekert 1993 |
| Any two-by-two state from one two-path turn | known; the whole-number form is Euler's four-square identity |
| One induction over the list, whole numbers only, in core Lean without choice | ours as a Lean proof |

## Sources

- H. Reichenbach, *The Direction of Time* (1956).
- J. Henson, R. Lal and M. F. Pusey, "Theory-independent limits on correlations from generalized Bayesian networks", New J. Phys. 16 (2014) 113043, arXiv:1405.2572.
- M. Żukowski, A. Zeilinger, M. A. Horne and A. K. Ekert, "'Event-ready-detectors' Bell experiment via entanglement swapping", Phys. Rev. Lett. 71 (1993) 4287.

Cited from general knowledge, not reread for this page.

## Files

[`paths.py`](paths.py) (nets of paths and meetings), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ns1.
