**Tree [3.3.3.4.6-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Any number of adding steps, one table

**What this is.** [3.3.3.4.5](../3_3_3_4_5__hidden-order-forces-adding/README.md) took from two steps to any number of them: a whole row of far-apart strands sharing one table, each step a rule that adds.

## Set down before the proof

**Given** any finite list of strands' entries, any number of strands, one joint table of whole numbers with one entry for each way of choosing an entry on every strand, and any number of steps. Each step sits on one strand and applies to it a rule that adds. "Happened before" is any relation that puts two different steps on the same strand one way round or the other.

**Then** any two legal write orders of the same steps give the same table, signs included.

*Pass:* one Lean theorem about legal write orders of a log, one argument for any number of steps, by `legal_orders_agree`; adding is said of each step, and nothing is assumed of the finished table; no choice, no real numbers.
*Miss:* a proof by the number of steps or strands; a condition on the table; steps assumed to trade places.

**Said beforehand.** That adding steps on separate strands trade places is textbook. The joint table is put in by hand: one entry for each way of choosing an entry on every strand is already the joint product's shape, so this can't be used to earn that product (claim C105).
