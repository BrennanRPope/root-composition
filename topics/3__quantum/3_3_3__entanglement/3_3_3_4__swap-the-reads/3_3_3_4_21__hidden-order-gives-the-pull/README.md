**Tree [3.3.3.4.21-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order gives the pull

**What this is.** Core result 2.11 (a pull is a straight line in the two gaps to the neighbours) rests on a named reading, *ensemble additivity*: a tick adds member by member. This page asks whether a hidden order gives that straight line by itself. Parent: [3.3.3.4](../README.md).

## Set down before the proof

A pull P(x, l, r) takes a cell and its two neighbours, whole numbers with a sign, and gives a whole number. It *keeps its own zero* when P(c + x, c + l, c + r) = P(x, l, r) (axiom 2b). On a joint table it acts on each far branch by itself (axiom 3a, read on records).

**Part A, with a far step that adds.** *Given* a pull that keeps its own zero, and a far step that turns two branches (u, v) into (u + v, u − v), where the sizes of the entries never show which was written first. *Then* P(x, l, r) = n·(l − x) + m·(r − x), with nothing left over at rest; and the other way round.

**Part B, with no far step put in.** *Given* a pull that keeps its own zero, and the **same** pull applied at the far end, where the record never shows which end went first. *Given also* that the pull feels one neighbour: two different gaps on that side, the other neighbour level with the cell, never give the same pull. *Then* P(x, l, r) = P(0, 0, 0) + n·(l − x) + m·(r − x); and every such line hides the order, whatever n and m are.

**Part C.** The pull of part B sends no signal through a pair in 2.11's own sense (`OwnZeroTick.PairNoSignal`). So 2.11's reading would follow from a hidden order.

*Pass:* A and B in Lean, one argument each with no cases on the numbers, no choice, no real numbers; the file does not use 2.11 or anything proved from it to get A or B; about 100 lines.
*Miss:* a pull that meets B's conditions and isn't a straight line; a proof of B that needs adding far away; A or B leaning on 2.11, which would be a circle.

| | |
|---|---|
| **From relativity** | that far-apart steps have no order, and that a point reads against its own zero |
| **From quantum theory** | a joint table of signed arrows |
| **Put in by hand** | the joint table, "each branch by itself"; for A, one adding step far away; for B, that the pull feels a neighbour |

**Said beforehand.** The physics of part A is known: rules that don't add would signal (Gisin 1990, Polchinski 1991). The equation behind part B is known too: an operation that trades places with itself is called medial or bisymmetric (Aczél 1946), and with cancelling it is a straight line over a commutative group (Toyoda 1941). A trial of every own-zero pull on the numbers 0, 1, 2, all 19,683, was run before this was written: 45 hide the order from themselves, 24 of those feel a neighbour, and all 24 are straight lines. The other 21 say that "feels a neighbour" is needed or that something else must do its job. No axiom page changes with this page.
