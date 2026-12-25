# No tie without a shared strand

## Set down before the proof

So far a tie is handed in: the log is told who is tied to whom, and nothing says the two ends were ever together. This page asks where a tie can come from.

**Given**
- finitely many strands, each with finitely many values, and a whole-number arrow for each way the values can stand;
- a list of meetings. A meeting takes two strands and turns their arrows together: a whole-number rule that keeps squares, up to a scale;
- a start that is untied between two groups of strands, and may be tied anyhow inside each group;
- the *past* of an end, read off the list of meetings: the end's own strand, and backwards from there every strand that met one already in it;
- odds are squares, added up over whatever isn't read.

**Then**
1. *no tie without a shared strand:* if the past of e lies in one group and the past of f in the other, the table of the two ends is a product: count(a, b) · all = count(a) · count(b). That holds whatever else meets, before, between or after;
2. *a shared meeting can make any tie:* every two-by-two whole-number table that isn't all zero comes from one meeting of two strands that start untied.

*Pass:* 1 for any number of strands, values and meetings, by one argument; both in Lean, no choice, no real numbers. *Miss:* "met" as a permission put in by hand; a product hidden in a given; a proof that goes through nets one by one.

**What each side supplies.** Relativity: the past, and that what happens outside it can be written later. Quantum theory: signed arrows, which cancel only if a meeting keeps squares.

**Said beforehand.** Known: standard for quantum circuits, and the common-cause principle goes back to Reichenbach (1956). Ties swapped onto ends that never met don't break it: over all runs their table is a product, and the tie shows only in runs sorted by the middle result. The squares are taken from [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md). The strands' log isn't yet joined to the fixed log with counted starts.
