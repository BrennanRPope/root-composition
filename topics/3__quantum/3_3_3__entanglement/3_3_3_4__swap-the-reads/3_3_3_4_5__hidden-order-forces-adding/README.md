**Tree [3.3.3.4.5-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# A hidden order forces adding

**What this is.** The third piece that relativity and quantum theory share. The first two ([3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md), [3.3.3.4.4](../3_3_3_4_4__outside-the-future/README.md)) are about what is read at the ends of a pair. This one is about what may be *done* there: if nobody can ever tell which
of two far-apart steps was written first, the step must treat a sum as the sum of its parts.

## Set down before the proof

**Given** arrows, which are lists of whole numbers; any rule f that turns an arrow into an arrow; a joint table with two far branches u and v; and two events, neither before the other. The near event applies f to each branch by itself. The far event turns (u, v) into (u + v, u − v). A reading of each number hides no more than its sign.

**Then these are the same thing.**
1. Both write orders of the two events give the same readings, both ends together, on every table.
2. f(u + v) = f(u) + f(v) for all u and v.
3. f trades places with every far whole-number matrix, for any number of branches, arrow for arrow.

*Pass:* one Lean theorem with all three; part 1 stated as two write orders of two unrelated events in a log; one argument, with no cases on the arrows, no real numbers, no choice; about 150 lines.
*Miss:* a rule that doesn't add and still hides on every table; a proof that needs adding, or squares, as a hypothesis; part 1 written as an equation about f.

**Said beforehand.** That a rule which doesn't add would show the order is known physics (Gisin 1990, Polchinski 1991), and the equation behind it is known mathematics (Fischer and Muszély 1967). The first two pieces don't rest on this one: they hold no rules on arrows. Put in by hand: signed arrows, the joint table, "each branch by itself", and
one adding step far away. This doesn't close claim C105, since the joint product in the repo leans on adding itself.
