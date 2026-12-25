**Tree [3.3.3.4.8-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Split far away, squares here

**What this is.** Why quantum odds are squares. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) types them in. [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md) drew fifty-fifty from a write order nobody can read. Here the same argument, run on a lopsided pair of answers, gives the squares, as a count.

**Dec 25, 2026. Proved, in Lean, for any number of answers and any whole-number arrows.** An arrow 2 long can be split, far away, into four arrows 1 long, all at right angles. Splitting can't show here, or the write order would. And short arrows are all alike, so each comes up equally often. So the answer with arrow 2 came up four times for every one of the answer with arrow 1, before anyone split anything.

![Two answers with arrows 1 and 2. Split far away, they are one tile and two by two tiles, all of side 1. Every tile comes up equally often: one run in five against four in five](figures/sf1_split.png)

Lean, 362 lines, with no real numbers and no choice: [`Lean_3_3_3_4_8__SquaresHere.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_8__SquaresHere.lean). Checked besides, by a script: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), under a second).

## The statement in full

`squares_here`. **Given** three places: here, where answer s is read, and two far places E and C that both hold a record of it. The table gives answer s an arrow x(s), a whole number with a sign, not zero. The far places have room for x(s)² *cells* for each s. Turns, menus of settings and logs of finitely many runs are as on 3.3.3.4.7. The places are cut in two in two ways, and there is a log for each: **here | E and C**, and **E | here and C**. No event is before another. Asked of the logs:

1. **the order never shows,** in either cut;
2. **only the table counts:** the same table, up to its scale, gives the same counts, in either cut;
3. **a zero arrow never happens:** where the table holds a zero, no run gives those answers.

**Then** count(s) · (the sum of all x²) = x(s)² · (the number of runs), whatever is chosen far away.

## How it was done

**1. Split.** One formula turns every arrow at once: a mirror halfway between each long arrow and its row of short ones, L·1 − Σₛ (L/x(s)²)·vₛvₛᵀ with vₛ = long − short (`turn_onto`, `a_split_exists`). It is a true turn because long and short have the same squared length: x² = 1 + 1 + … + 1, x² times. *Shape:* a tile of side x cut into unit tiles.

**2. It can't show here.** E and C aren't before the reading here. So, as on 3.3.3.4.7, the counts here are what they were (`far_never_shows`).

**3. Every cell gets the same.** Take two cells, c and d. Trade them at E; trading them again at "here and C" gives the first table back.
- E can't tell whether the second trade was made. So d comes up at E as often as before.
- "Here and C" can't tell whether the first was made. So c's record comes up there as often as before.
- After the first trade alone, d at E always comes with c's record, because a zero arrow never happens. So the two counts are one (`cells_equal`).

**4. Count.** Answer s owns x(s)² cells (`square_of_cells`), and all the cells together fill the runs.

Nothing goes through the lengths or the answers one by one.

## Is it empty, and is each given needed?

- **Not empty.** With square counts, one run for each cell, all three givens hold and the counts here are the squares (S2, S3). The first answer can then be read off the run, so a fixed log is enough.
- **Only the square survives.** For arrows 1 and 2, the odds here before and after the split are 1 to 2 and then 1 to 4 for lengths, 1 to 8 and then 1 to 4 for cubes. Lengths, cubes, fourth powers and "all alike" meet givens 2 and 3, and each of them shows the split (S4).
- **All three givens are needed.** Drop any one, and other odds pass the other two (S5).
- **The other way round,** squares never show under any far turn. That is known, and checked on 300 random tables (S6).

## What each theory gives, and what is put in

| | |
|---|---|
| **From relativity** | the far places may act before or after the reading here, with no order between them. Without it any power will do |
| **From quantum theory** | arrows that turn, so one long arrow can become several short ones at right angles |
| **Put in by hand** | the arrows themselves; "only the table counts"; "a zero arrow never happens"; a record of the answer at two far places |
| **What comes out** | the squares, and that odds are counts: so many cells out of so many |

**A surprise.** The plan had "names don't matter" as a given. The proof didn't need it: with a record at two places, trading names shows up as trading partners, and the hidden order does the rest.

**What it asks of the two cuts.** In the first cut E and C act together, far from here. In the second, C sits with here, far from E. So C's record has to have met E, and then be brought here. "Far" isn't one fixed place, and the hidden order is asked at both stages.

**Reading a tied pair.** Let the answer here be the pair of answers, once both are recorded. Its arrow is then the table's entry for that pair, so the squares hold for the whole table of a pair, not only for one end.

**What it could become.** The arrows are still given. The next question is why a tie comes with arrows at all. *What it would take:* a source for the shares that names no arrows; [3.3.3.4.9](../3_3_3_4_9__height-not-arc/README.md) is the first step, for one lopsided tie.

## Set down before the proof

**Given** a reading here with any finite number of answers. Answer s comes with an arrow of whole-number length x(s), signed, not zero, and the answer is also recorded at two far places, E and C. Turns, menus and a log of finitely many runs are as in [3.3.3.4.7](../3_3_3_4_7__undone-far-away-even-here/README.md). Three things are asked:
1. *the order never shows,* for two ways of cutting the three places in two: the reading here against E and C together, and the reading at E against here and C together;
2. *only the table counts:* the same table, up to its scale, gives the same counts, however the three places are cut;
3. *names don't matter* at E, and *a zero arrow never happens*.

**Then** the counts here are as the squares: count(s) · (sum of all x²) = x(s)² · (number of runs).

*Pass:* one Lean theorem for any number of answers and any lengths; the far turn that splits every arrow x into x² unit arrows is one formula, built and proved to be a turn; the exchange of two cells is undone as in 3.3.3.4.7, reusing its argument; no choice, no real numbers.
*Miss:* squares, or "each arrow weighs alone", hidden in a given; one total asked to serve every table, which nothing meets; a proof that goes through lengths or answers one by one.

**What each side supplies.** Relativity: whether E and C split the arrow before or after the reading here has no order, so the split can't show here. Quantum theory: arrows that turn, so one long arrow can become several short ones at right angles.

**Said beforehand.** Known idea: Zurek 2003, and Barnum 2003 for the form without signalling. The arrows stay given. The cut "here and C together" needs C's record to be brought here, so "far" is not one fixed place. Given 2 is heavier than on 3.3.3.4.7: it now speaks of three places and two cuts.

## How the bars came out

A pass, with one given fewer than set down: "names don't matter" turned out not to be needed. In exchange, the reading at E and the record here are asked to have no order at all, in either direction.

## Assumptions

- Finitely many answers; whole-number arrows, none of them zero. (An answer with a zero arrow never happens, by given 3.)
- The answer here is read in the direction in which it was recorded. Another direction is another table.
- The menus hold the few settings that are used: no turn, the split, and the trades of two cells. One finite list of runs can't serve every turn there is.
- The clock and the settings don't look at the runs.

## Known vs new

| Piece | Status |
|---|---|
| Split into equal pieces far away, swap and count | known: Zurek 2003 and 2005 |
| The same from no signalling | known: Barnum 2003 |
| Doubts about how much the givens carry | known: Schlosshauer and Fine 2005 |
| The square from other starting points | known: Gleason 1957 |
| The mirror halfway between two sets of arrows | known, a block reflection |
| One statement for finite logs whose clock may pick either order, whole numbers only, ending in a count of runs, in core Lean without choice | ours as a statement and a Lean proof |

## Sources

- W. H. Zurek, "Environment-assisted invariance, entanglement, and probabilities in quantum physics", Phys. Rev. Lett. 90 (2003) 120404; "Probabilities from entanglement, Born's rule from envariance", Phys. Rev. A 71 (2005) 052105.
- H. Barnum, "No-signalling-based version of Zurek's derivation of quantum probabilities", arXiv:quant-ph/0312150 (2003).
- M. Schlosshauer and A. Fine, "On Zurek's derivation of the Born rule", Found. Phys. 35 (2005) 197–213.
- A. M. Gleason, "Measures on the closed subspaces of a Hilbert space", J. Math. Mech. 6 (1957) 885–893.

Cited from general knowledge, not reread for this page.

## Files

[`places.py`](places.py) (tables on three places, the split and the trades), [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) sf1.
