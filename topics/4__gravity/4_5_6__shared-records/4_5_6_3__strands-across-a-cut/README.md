**Tree [4.5.6.3-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › [4.5.6 shared records](../README.md)

# Strands across a cut: one count for the size of an edge and for what two regions can share

**What this is.** The second piece that gravity and quantum theory share. The first was order ([3.3.3.4.3](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_3__order-never-shows/README.md)). This one is count: how strongly two regions are tied, against how many strands run between them. On 4.5.6 it was
checked on histories with one direction of space (H1).

## Set down before the proof

**The measure.** A joint table T(x, y) of a history, x on one side of a cut and y on the other, *is a sum of m products* if T(x, y) = L₁(x)·R₁(y) + … + L_m(x)·R_m(y). One product means the sides are not tied at all. The fewest products is the measure of the tie. It needs no logarithm and no real numbers.

**The statement.** Take any finite history: strands that each carry one of two values, and meetings that do anything at all to the strands they touch. Divide the meetings into two regions. If n strands run between them, the table is a sum of 2ⁿ products.

*Pass:* one argument for every history, any shape, any meetings, values in any commutative ring; no real numbers, no choice. *Miss:* the argument needs one direction of space, layers, reversible meetings, or a case for each kind of strand crossing.

**Three things that follow, or don't.**
1. *The cheapest cut.* *Pass:* when only the readings are divided, every way of dividing the meetings behind them gives a limit, so the smallest count does. *Miss:* the division of the inner meetings matters to the table.
2. *The limit is met.* *Pass:* n full pairs across the cut can't be written with fewer than 2ⁿ products, in any commutative ring where 1 isn't 0. *Miss:* only over fractions, or only for some n.
3. *The order never shows.* *Pass:* neither the table nor the count depends on the order in which strands and meetings are listed. *Miss:* one of them does.

**Said beforehand.** The limit is known: it is the cut bound for networks of tables, and close in form to the area formula for entanglement in holography. Calling the count of strands a *size* is a reading, not a result. No field equation comes out of this.

## Where it stands

Paused on Dec 25, 2026 while the statement is reviewed; nothing on this page is counted yet. In Lean, not yet part of the library's build ([`Lean_4_5_6_3__StrandsAcrossACut.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_5_6_3__StrandsAcrossACut.lean)), with no real numbers and no choice:
the limit for any history, any cut and any meetings (`tied_by_strands_across`), the cheapest cut (`tied_by_the_cheapest_cut`), and that n full pairs need all 2ⁿ products (`full_pairs_need_all`). The count is 4.5.6's `shared`: the strands that join a meeting on each side. Still to do: that the order
in which strands and meetings are listed never shows.
