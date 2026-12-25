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

## Sharpened after a review, before the new proofs (Dec 25, 2026)

An independent review kept the piece and asked for four changes. They were set down here before being proved.

**(a) The crossing count, which is where relativity comes in.** Strands run from event to event. For any set S of events, strands out of S less strands into S is the sum, over the events of S, of strands out less strands in. *Pass:* one identity for any finite history; the count at a moment is the same in every
legal order; two cuts with the same rim differ by the births less the ends between them; and if no event ends more strands than it starts, the largest region behind a stretch has the fewest strands coming in (dropped before it was tried: see below). *Miss:* any of these needs one direction of space or a special growth rule.

**(b) The tie limit counts by size.** A strand that can carry d values counts d, so the limit is the *product* of the sizes across the cut, 2ⁿ only when every strand is two-valued. Cuts are any split of the events. A start that is already tied is itself an event, on one side.

**(c) Full pairs need every product,** for strands of any sizes.

**(d) Where the first piece and this one differ.** The log of 3.3.3.4.3 is a list of starts. *To check:* that no fixed number of starts gives an entangled pair's odds at every menu, while its amplitudes never need more than two products. *Miss:* a log with a fixed number of starts for all menus.

**A correction and an addition, before any of these was proved.** The review's claim that the edge made of light rays is the cheapest cut has counterexamples in growing space, so the last clause of (a) is dropped. It is replaced by a stronger use of relativity:

**(e) Two nows with the same edge read the same tie.** Slice a history in two ways that agree at the edge, so that each event lying between the slices touches strands of one side only. *Pass:* if those events can be undone, the record is a sum of m products on one slice exactly when it is on the other, for every m; without the undo the
tie can only fall. *Miss:* it needs flat space, one direction of space, or a growth rule; or it needs the undo for "can only fall".

## Where it stands

Paused on Dec 25, 2026, until the next piece is chosen. Nothing on this page is counted yet. Proved in Lean, not yet part of the library's build ([`Lean_4_5_6_3__StrandsAcrossACut.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_5_6_3__StrandsAcrossACut.lean)), with no real numbers and no choice: (e) in both halves
(`same_edge_same_tie`, `tie_never_grows`), that the record is the same in every order (`same_record_in_every_order`), (b) for any sizes and any split of the events (`tied_by_what_crosses`, `every_slice_limits_the_tie`), the identity of (a) (`crossing_count`), and (c) for any sizes (`full_pairs_need_all`).

Still open: the rest of (a), that is, the count at a moment and between two nows; (d); an example of an event with an undo in Lean; the page itself.
