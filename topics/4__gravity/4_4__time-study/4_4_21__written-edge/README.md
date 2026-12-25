# Can the operation give the log's written edge a direction, with every write undoable and nothing erased?

**Tree [4.4.21-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 0.4.4 (the operation at levels) · follows [4.4.20](../4_4_20__grown-helix/) and [4.4.19](../4_4_19__append-only-log/)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/), not a logarithm (a logarithm is
> written ln). "Written edge" is this page's word for the newest entry of a log that is still being written. "Memory"
> means which earlier entries a write uses. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![A log with a written edge: each new entry is a law composition of what is written, and its undo reads the past back](figures/wr1_the_written_edge.png)

**Status: open.** Nov 30, 2026. Round 2 of the arrow question from [4.4.20](../4_4_20__grown-helix/). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **13 of 13 pass** (exact
fractions and integers mod a prime, plus labelled numeric roots; well under a second). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) wr1 to wr4. Hashes:
[`SHA256SUMS`](SHA256SUMS). **Dec 1, 2026:** W1, W3, W6's two-entry case and W7 are now proved in Lean, in
[`Lean_4_4_21__WrittenEdge.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_21__WrittenEdge.lean) (7 theorems; claim C29 in [CLAIMS.md](../../../../docs/CLAIMS.md)).
See [Round 3: proving it](#round-3-proving-it-in-lean-dec-1).

## The result first

**A log that writes its next entry as a law composition of what it has already written can carry a direction of time
inside it, with every write undoable and nothing thrown away, as long as the write looks back unevenly. The rule "next =
last ∘ the one three back" can be read backward exactly, yet the record shows which way it was written: read forward its
growth settles onto one steady rate, read backward it never settles, and no relabelling turns the backward rule into the
forward one. Writes that look back evenly (like Fibonacci's "last two", or the wave log of 4.4.20) leave no such trace.**

**Uneven memory is the usual case: of 162 invertible three-entry rules, 144 show their direction and only 18 are their own
mirror. So in this toy the question turns round: a direction of writing is the default, and time symmetry is the special
case.** What is still not derived is why nature's write rule would be uneven; and the arrow this gives is one of shape,
not of entropy rate (the growth rate is the same both ways).

1. **Every write is undoable (W1).** L(t+1) = L(t) ∘ L(t−2) is undone by L(t−2) = inv(L(t)) ∘ L(t+1). Keeping only the
   last three entries, 300 reads back return the seed exactly, on every dial tried.
2. **The climb follows Narayana's cows (W2).** Lifts multiply, so climbs obey c(t+1) = c(t) + c(t−2): 1, 1, 1, 2, 3, 4, 6,
   9, 13, 19, 28, 41 (OEIS A000930). On dial 0 the values themselves do.
3. **The rule is not its own mirror (W3).** Its polynomial x³ − x² − 1 is matched neither by its reciprocal x³ + x − 1
   nor by the "undo every other entry" form, so no linear relabelling turns it run backward into itself.
4. **Forward has one growing mode, backward two (W4, numeric roots).** Forward the one growth is the supergolden ratio
   ρ = 1.46557 (a Pisot number); backward, two oscillating modes of size 1.2106 grow. The number of growing directions
   survives every continuous relabelling, so the two directions are different dynamics. The growth rate (0.3822 nats per
   write) is equal both ways.
5. **The record shows its direction (W5).** 200 of 200 random records: the forward reading settles on ρ, the backward
   reading swings. This is exact in the limit for every nonzero integer record, because x³ − x² − 1 has no rational root,
   so no integer record can lack either part.
6. **Even memory leaves no trace (W6).** A Fibonacci-memory record read backward with every other entry undone is again a
   record of the same rule, as law elements and as climbs. A Narayana record read backward obeys its rule under none of the
   four sign patterns.
7. **The wall is a bound, not the answer (W8).** The wall does pick a side, but only through the one element that erases.
8. **A running dial adds nothing new (W9).** A deterministic dial helps only if its own rule is uneven, by the same
   mechanism.
9. **On a causal set, birth order is gauge for the scalar law (W10, W11).** Composing what lies just below each new
   element gives the same field in every birth order for the scalar law, not for the matrix law; the same holds for
   uneven memory written by links (parents ∘ great-grandparents), which needs no positions.
10. **On a branching causal set any memory shows its direction (W12, W13).** On a chain the link rules are exactly
   Narayana and Fibonacci; but on sprinkled causal sets even memory also shows which way it was grown. The even/uneven
   difference is a chain effect; branching alone is enough to mark the direction in the record.

## How it came up

After [4.4.20](../4_4_20__grown-helix/), the aim was for the operation to explain time's arrow, on the expectation that
the answer will be clean. A dial may have to be added, accepting dynamic systems into the theory, but the result must stay
deterministic either way; that is taken as the key requirement. A wall that swallows everything (multiplying by zero,
throwing information away) is disfavoured, though reality may throw some things away; that is a design preference, not
a result. The picture of the future is that it hasn't been written yet. Causal set theory is close to that picture, so
it is read too. This page takes those in order.

## The steps, including the misses

### Try 1: the wall picks a side, by erasing (W8), kept as a bound

4.4.20's try 5 called the wall a miss: it is infinitely many steps away, and the undo map swaps it with infinity. That
holds for the steps that can be undone. Put the wall itself back in and the picture changes. The wall a = −1/k is the
law's absorbing element (w ∘ b = w for every b, exact on three dials); infinity is not an element at all. The swap of
lifts u ↦ 1/u (with 0 ↦ 0) still respects multiplication, so algebra alone could trade the two ends, but it jumps at the
wall (10⁻³⁰ ↦ 10³⁰ while 0 ↦ 0). So continuity, the operation's geometry, does pick a side: "away from the wall". And all maps on
one dial share the wall as a fixed point, so every history traced toward it meets at one point, a common past for free.

It works, and it is kept as a bound, because of how it works: through the one element that throws everything away
(the design objection above), and only at infinite distance, where no finite log ever is. A [correction note on
4.4.20](../4_4_20__grown-helix/#try-5-misses-kept-does-the-operation-already-have-that-bit-h5-h8) now says this.

### Try 2: hasn't been written yet (W1, W2)

The picture is a log with a written edge: below it everything is written and can be read back; above it there is
nothing yet to read. Make the next entry a law composition of what is written. The plainest uneven choice is
**L(t+1) = L(t) ∘ L(t−2)**: the last entry composed with the one three back. Nothing is erased, since L(t−2) =
inv(L(t)) ∘ L(t+1) reads the past back from the last three entries alone (W1: 300 reads back, exact mod p; 18 in exact
fractions). And because lifts multiply, the climbs follow Narayana's cows sequence (W2), on every dial; on dial 0, where the
law is plain addition, the values do.

### Try 3, a miss kept: even memory (W6)

The first rule tried was Fibonacci's, L(t+1) = L(t) ∘ L(t−1). It is just as undoable, but it fails: read backward with
every other entry undone, the record is again a valid record of the same rule (W6, exact as law elements on three dials
and as climbs). So whoever reads the log can't tell which way it was written; it only looks as if its start was finely
tuned (wr2, B). The wave log of 4.4.20 is the same: symmetric, no trace. **Miss**, and the reason it misses is the
lesson: the memory looks back evenly.

### Try 4: uneven memory leaves a mark (W3, W4, W5)

The Narayana rule looks back unevenly (it skips t−1). Run backward it becomes a different rule, L(n+1) = L(n−2) ∘
inv(L(n−1)), and no relabelling brings it back: its polynomial x³ − x² − 1 is matched neither by its reciprocal nor by
the sign-alternated form that rescued Fibonacci (W3). The roots show why (wr3): written forward there is one growing mode
(ρ = 1.46557, the supergolden ratio, a Pisot number) and two shrinking ones; run backward, two grow and one shrinks (W4).

That difference can be read off the record (W5, wr2 A). Read the way it was written, the ratio next/this settles onto ρ.
Read backward, it holds steady for a while (that is the forward growth seen from its end) and then swings for good. The
steady end is the written end. Because x³ − x² − 1 has no rational root, every nonzero integer record has a part in each
mode, so this holds for every such record once it is long enough; 200 of 200 random records pass at length 63.

![Read forward the Narayana record settles; read backward it swings. Fibonacci's reversed record is just another valid record](figures/wr2_which_way_was_it_written.png)

### Try 5: is uneven memory special? (W7)

No. Of the 162 invertible rules c(t+1) = a·c(t) + b·c(t−1) + g·c(t−2) with a, b in −4..4 and g = ±1 (g = ±1 so the past
reads back), exactly 18 are their own mirror, and they are exactly the palindromic ones (b = a when g = −1, b = −a when
g = +1). The other 144 show their direction. Even memory, the kind that leaves no trace, is the tuned case.

![Forward and backward roots of the two rules: Narayana's do not match, Fibonacci's do after undoing every other entry](figures/wr3_forward_is_not_backward.png)

### Try 6: a running dial (W9)

Let k change as the log runs, by a deterministic rule. Each write is still that instant's law element and still undoes
(W9: writes on a dial that follows its own law rule read back exactly), and lifts still multiply, so the climb's
bookkeeping is unchanged. Whether the dial adds a direction depends only on its own rule: k ↦ rk run backward is the
same rule with 1/r (no direction, or the direction is just r > 1 put in by hand), while an uneven dial rule such as
k(t+1) = k(t) ∘ k(t−2) carries try 4's direction. So admitting dynamical dials is allowed and stays deterministic, but it
adds nothing that uneven memory in the log doesn't already give. Cleaner without.

### Try 7: what causal set theory already says, and what it could take from the axioms (W10)

The growing-block picture is close to causal set theory (CST), so this round reads its main results.

- **The idea.** Spacetime is a discrete set of elements with only a causal order, "order + number = geometry"
  (Bombelli, Lee, Meyer and Sorkin 1987). The order fixes the light cones and the conformal geometry (Hawking, King and
  McCarthy 1976; Malament 1977); counting elements fixes volume.
- **Growth without a universal now.** In classical sequential growth (Rideout and Sorkin 2000) elements are born one at a
  time, each only to the future of some of those already there. The order in which spacelike elements are born is
  declared unphysical: the probability of reaching a given causal set must not depend on the labelling ("label
  invariance", their discrete general covariance), together with a "Bell causality" condition. So growth happens, but
  there is no global slice that is "now"; only the order is real. Sorkin argued this directly ("Relativity theory does
  not imply that the future already exists", 2007), and Dowker ("The birth of spacetime atoms as the passage of time",
  2014) reads the births as passage. That is the reply to the relativity objection to a growing block.
- **The arrow.** In CST the arrow is the growth itself: elements are only ever added to the future, by construction. The
  dynamics is stochastic (transition probabilities from couplings t_n; transitive percolation is the simplest case).
- **What it predicts.** Before the 1998 observations, Sorkin argued that a cosmological constant should fluctuate about
  zero with size about 1/√V in Planck units (V the spacetime volume), giving the observed order of magnitude ~10⁻¹²⁰
  (Sorkin 1991; "everpresent Λ", Ahmed, Dodelson, Greene and Sorkin 2004). It also predicts Lorentz invariance at the
  discrete level if elements are scattered randomly rather than on a lattice (Dowker, Henson and Sorkin 2004), and a
  nonlocal discrete wave operator (Sorkin 2007; Benincasa and Dowker 2010).
- **Where it is stuck.** Almost all partial orders are three-layer orders that look nothing like spacetime (Kleitman and
  Rothschild 1975); showing that the dynamics suppresses them is partial work (Loomis and Carlip 2018). There is no
  accepted quantum dynamics yet; the quantum measure (Sorkin 1994) is a framework, not a theory. A good review is Surya
  2019.

What the operation could add, honestly sized:

- **A deterministic rule.** CST's growth is stochastic; this theory asks for determinism. The operation gives each new element a value,
  the composition of what lies just below it, so the record is deterministic once the order is given. Which elements are
  born where is still CST's question; the operation doesn't answer it.
- **Label invariance for free, but only for the scalar law (W10).** On a random 12-element causal set, 32 different birth
  orders, composing each element's links in birth order: the scalar law field is identical in every birth order, exactly,
  because it commutes; the 2×2 matrix law field is not. So a law field on a causal set respects "no universal now"
  automatically if the operation commutes, and a non-commuting law would need a rule for ordering spacelike pasts, which is a
  hidden universal now. This is the exact check that ties the operation to CST's central principle. It is about the values
  written on a given causal set, not about CST's growth probabilities, which are a different thing.
- **Uneven memory without birth order.** Try 4's rule uses positions (t and t−2), which a causal set does not have. Try 8
  writes it by links instead; it stays label invariant, and on a branching causal set any memory shows its direction.
- **The climb as depth.** In CST the longest chain between two elements measures proper time (Brightwell and Gregory
  1991). Along a chain the operation's climbs add. Whether the climb is that length is untried.

**Does this open a lead?** Yes, a modest one: a deterministic law field on a causal set, which respects label invariance
exactly when the operation commutes (W10, W11) and shows the direction of growth in its record (try 8). It is
worth following because it puts the operation inside the one quantum-gravity programme that already has growth, an arrow and a
prediction, and asks a testable question there. It does not address CST's stuck points (the three-layer orders, quantum
dynamics), and nothing here is new physics yet.

### Try 8: uneven memory on a causal set, by links (W11, W12, W13)

Try 4's rule uses positions (t and t−2), and a causal set has none, only order. So write memory by links: an element's
parents are the elements just below it, its grandparents their parents, its great-grandparents theirs. **Uneven memory:
value = parents ∘ great-grandparents** (skipping the grandparents); even memory: parents ∘ grandparents.

- **No universal now (W11).** On a sprinkled 24-element causal set, 30 different birth orders give the same field,
  exactly, for the scalar law; the 2×2 matrix law does not. Memory by links is defined by the order alone, so with a
  commuting law the field cannot see birth order.
- **It contains the chain rules (W12).** On a chain, parents ∘ great-grandparents is exactly Narayana's 1, 1, 1, 2, 3, 4,
  6, 9, … and parents ∘ grandparents is Fibonacci.
- **The surprise (W13).** Read a record on the reversed order (children for parents) and ask whether it is still a record
  of its rule, allowing the four sign patterns by height parity (the causal version of "undo every other entry"), and
  skipping elements whose memory the boundary cuts. The test is fair: on a chain it finds Fibonacci's mirror and not
  Narayana's. On 20 sprinkled 40-element causal sets, **every** record, even memory as well as uneven, is a record of
  its rule only in the direction it was grown. On a branching set each element gathers many ancestors, and no element
  is fixed by its descendants the same way, so the direction of growth is marked in the record whatever the memory.

So the even/uneven distinction of tries 3 to 5 is a chain effect. On a causal set the operation needs no special memory: the
branching growth itself, which in causal set theory is the arrow, is readable in the field. Nothing is erased (the
record keeps every value, as an append-only log does), though the newest elements alone cannot read the whole past back
when there are more ancestors than descendants; reading back needs the record, as in [4.4.19](../4_4_19__append-only-log/).
The arrow here is still the growth's, which causal set theory puts in by construction; what the operation adds is that it is
deterministic and visible in the record.

![Uneven memory written by links on a sprinkled causal set; read backward only even memory on a chain has a mirror](figures/wr4_memory_on_a_causal_set.png)

## Round 3: proving it in Lean (Dec 1)

Can these results be listed as theorems? Here is how far that got:

![What is proved, checked and open about time's arrow after this round](figures/wr5_proved_checked_open.svg)

1. **Every write reads back (W1): proved, on any commutative ring.** If last' undoes last, then last' ∘ (last ∘ old) = old
   (`write_reads_back`), so a Narayana log is fixed by its last three entries (`narayana_reads_back`). No field is
   needed: only that the entry being stepped over has an undo.
2. **The mirror test (W3, W7): proved for every integer rule, not only the box.** checks.py tried a, b in −4..4 and found 18
   symmetric rules, all palindromic. In Lean the test was written out exactly (monic reciprocal against p and against
   p(−x)), and for every integer a, b with g = ±1 it holds exactly when b = a, g = −1 or b = −a, g = +1
   (`ownMirror_iff`). The count, 18 of 162, is then a corollary, and Lean also checks it directly (`count_rules`).
   Narayana's rule fails the test (`narayana_not_mirror`); every invertible two-entry rule passes (`two_entry_mirror`),
   which is why Fibonacci leaves no trace.
3. **A miss: "no relabelling turns it into its mirror".** The test compares characteristic polynomials. That failing it
   rules out every linear relabelling is the standard fact that similar matrices share a characteristic polynomial. It
   needs matrices and determinants, which core Lean doesn't have, so it is quoted (Lamb and Roberts 1998), not proved.
4. **Not proved: the record shows its direction (W4, W5).** That needs the roots of x³ − x² − 1, which are irrational. The
   first Lean step would be "x³ − x² − 1 has no rational root" (only ±1 could be one, and neither is). It stays a checked
   result, and the causal-set results (W10 to W13) do too.

**Does it open a lead?** One small step: the palindrome rule over all integers turns "symmetry is rare" from a count in a
box into a rule, so the tuned case is now named exactly. The open question is unchanged: why nature's write rule would be
uneven.

## What this means

The operation can give the written edge a direction without the wall, without erasing, and without leaving determinism: write
each entry as a law composition of earlier ones with uneven memory, and the record carries its own direction (try 4).
That turns 4.4.20's "one missing bit" into a property of the write rule rather than a choice laid on top, and makes it the
generic case (try 5). On a causal set (try 8) even that is not needed: branching growth, written by the operation from
below, marks its direction in the record whatever the memory, with birth order still gauge. Three honest limits:

1. **Why uneven?** Nothing here says nature's write rule must be uneven; only that uneven rules are the usual kind.
2. **Shape, not entropy.** The growth rate is the same both ways (W4). This is not the second law; it is a direction of
   writing that leaves a readable mark.
3. **Physics is mostly time-symmetric.** The known fundamental laws are time-reversal symmetric except a small violation
   in weak interactions (Christenson, Cronin, Fitch and Turlay 1964; directly in BaBar 2012). An uneven write rule, if it
   were physics, would have to sit beneath effectively symmetric laws or connect to that violation. Untried.

## What's open

1. **Causal memory, next step.** Done in try 8: memory by links is label invariant and every branching record shows its
   direction. Open: whether growth that is itself deterministic (where the next element is born, not only its value)
   can come from the axioms, and whether it keeps label invariance. [4.4.24](../4_4_24__down-set-growth/) recasts the question as "which
   down-set does the newcomer sit on": in Rideout and Sorkin's growth the only deterministic rule is the dust universe,
   and a deterministic writer must be chaotic and spend the full entropy as seed.
2. **The climb as chain length.** Compare the operation's summed climb along chains with the longest-chain proper time.
3. **Where does unevenness come from?** Whether a symmetric law at many places (many dials, many centres) produces uneven
   effective memory, the way coarse-graining does.
4. **Link to weak-interaction T violation.** Whether a small unevenness can sit under an almost symmetric effective law.
5. **The wall's role.** Try 1 kept as a bound; whether the common past it gives (all histories meeting at the wall) can be
   had without erasure is open.

## Assumptions

- **The operation's steps.** An element a on dial k acts as y = (1 + k·a)x + a with lift m = 1 + k·a, used away from the wall
  where it has an undo; mod p checks use integers mod 1,000,003 as stand-ins for nonzero lifts.
- **Write rules.** "Memory" rules are second- and third-order recursions built from the axioms; their climbs are linear
  recursions with integer coefficients. "Its own mirror" means some linear relabelling (including undoing every other
  entry) carries the rule run backward onto itself; W3 tests the characteristic polynomial, which is necessary for that.
- **Numeric parts.** W4's roots and growth rates are floating point (10⁻¹²). W5's criterion is exact ratios compared with ρ
  to 10⁻⁹ on records of length 63; the "every nonzero integer record" statement is a short argument (irreducibility of
  x³ − x² − 1 over the rationals), not a machine check.
- **Causal sets.** W10 uses one random causal set from transitive percolation (12 elements, link probability 0.3, fixed
  seed) and 40 random birth orders; W11 and W13 use points sprinkled uniformly in a 1+1 causal diamond (24 and 40
  elements). Memory sets are taken along links and may overlap (an element can be a grandparent by one path and a
  great-grandparent by another); W13's climbs are integers (the operation on dial 0, equivalently ln of lifts). They check
  values written on a given set, not CST's growth probabilities, and W13's backward test allows only sign patterns by
  height parity as the possible mirror.
- **What is checked how.** W1 to W10 are exact on chosen examples except as above. Round 3 proves W1 (any commutative ring, an
  undo of the stepped-over entry assumed), and W3, W6's two-entry case and W7 for the polynomial test over all integers
  in Lean; the link from the test to "no linear relabelling" is quoted, not proved. The readings (the
  arrow as uneven memory; the causal set lead) are readings, not theorems.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| A linear recurrence runs backward with the reciprocal polynomial; it is conjugate to its reverse only if the spectrum is closed under inversion; invertible is not the same as reversible | known | Lamb and Roberts 1998 (time-reversal symmetry in dynamical systems); Devaney 1976 |
| Narayana's cows c(t+1) = c(t) + c(t−2), growth the supergolden ratio, a Pisot number | known | OEIS A000930; Narayana Pandita (1356) |
| Number of expanding directions is a topological conjugacy invariant of hyperbolic linear maps | known | standard (e.g. Katok and Hasselblatt 1995) |
| The operation's absorbing wall picks a side by continuity; the end-swap is algebraic but discontinuous | new as a statement about the operation, one line of known math | — |
| Every law write reads back; a three-entry rule with g = ±1 passes the mirror test exactly when palindromic (all integers); every two-entry rule passes | elementary; the palindrome rule and count are ours, **proved in Lean** (claim C29) | Lean_4_4_21__WrittenEdge.lean |
| An uneven law write rule is undoable yet leaves a readable direction in its record; 144 of 162 three-entry rules do | **new reading** in the axioms (the math is known) | tally row U31 |
| Causal sets: order + number = geometry, sequential growth, label invariance and Bell causality, Λ ~ 1/√V, Lorentz invariance from sprinkling, nonlocal d'Alembertian, Kleitman–Rothschild dominance, no quantum dynamics yet | known | Bombelli et al. 1987; Rideout and Sorkin 2000; Sorkin 1991, 2007; Ahmed et al. 2004; Dowker, Henson and Sorkin 2004; Benincasa and Dowker 2010; Kleitman and Rothschild 1975; Loomis and Carlip 2018; Surya 2019 |
| A commutative law field on a causal set is independent of birth order; a non-commuting one is not | known math (commutativity), **new** as the link between the operation and CST's label invariance | tally row U31 |
| On a branching causal set a memory field written from below shows its direction whatever the memory; the even/uneven difference is a chain effect | **new reading**, checked on 40 records (W13); not proved in general | tally row U31 |
| Fundamental physics is T-symmetric except weak CP/T violation | known | Christenson et al. 1964; BaBar 2012 |

No new mathematical fact is claimed, so nothing goes to the [new-facts levers](../../../9__reviews/9_3_4__new-facts-levers/).
Tally rows K45 (the anchors) and U31 (the readings) in [KNOWN-VS-NEW.md](../../../../docs/KNOWN-VS-NEW.md).

## Sources

- J. S. W. Lamb and J. A. G. Roberts, "Time-reversal symmetry in dynamical systems: a survey", *Physica D* 112 (1998).
- R. L. Devaney, "Reversible diffeomorphisms and flows", *Trans. Amer. Math. Soc.* 218 (1976).
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (Cambridge, 1995).
- OEIS A000930, Narayana's cows sequence.
- L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, "Space-time as a causal set", *Phys. Rev. Lett.* 59 (1987).
- S. W. Hawking, A. R. King and P. J. McCarthy, *J. Math. Phys.* 17 (1976); D. B. Malament, *J. Math. Phys.* 18 (1977).
- D. P. Rideout and R. D. Sorkin, "A classical sequential growth dynamics for causal sets", *Phys. Rev. D* 61 (2000).
- R. D. Sorkin, "Spacetime and causal sets", in *Relativity and Gravitation: Classical and Quantum* (World Scientific,
  1991), the Λ estimate.
- M. Ahmed, S. Dodelson, P. B. Greene and R. D. Sorkin, "Everpresent Λ", *Phys. Rev. D* 69 (2004).
- F. Dowker, J. Henson and R. D. Sorkin, "Quantum gravity phenomenology, Lorentz invariance and discreteness",
  *Mod. Phys. Lett. A* 19 (2004).
- R. D. Sorkin, "Relativity theory does not imply that the future already exists", in *Relativity and the Dimensionality
  of the World* (Springer, 2007); "Does locality fail at intermediate length scales?", in *Approaches to Quantum Gravity*
  (Cambridge, 2009).
- D. M. T. Benincasa and F. Dowker, "The scalar curvature of a causal set", *Phys. Rev. Lett.* 104 (2010).
- F. Dowker, "The birth of spacetime atoms as the passage of time", *Ann. N.Y. Acad. Sci.* 1326 (2014).
- D. J. Kleitman and B. L. Rothschild, "Asymptotic enumeration of partial orders on a finite set", *Trans. Amer. Math.
  Soc.* 205 (1975).
- S. P. Loomis and S. Carlip, "Suppression of non-manifold-like sets in the causal set path integral", *Class. Quantum
  Grav.* 35 (2018).
- G. Brightwell and R. Gregory, "Structure of random discrete spacetime", *Phys. Rev. Lett.* 66 (1991).
- R. D. Sorkin, "Quantum mechanics as quantum measure theory", *Mod. Phys. Lett. A* 9 (1994).
- S. Surya, "The causal set approach to quantum gravity", *Living Rev. Relativ.* 22 (2019).
- J. H. Christenson, J. W. Cronin, V. L. Fitch and R. Turlay, *Phys. Rev. Lett.* 13 (1964); BaBar Collaboration,
  "Observation of time-reversal violation in the B⁰ meson system", *Phys. Rev. Lett.* 109 (2012).

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 13 checks W1 to W13 |
| [`checks_output.txt`](checks_output.txt) | saved output, 13 of 13 pass |
| [`results.json`](results.json) | each check's line and its numbers |
| [`figures.py`](figures.py) | draws the four figures (numpy, matplotlib) |
| [`figures/`](figures/) | wr1 the written edge, wr2 which way was it written, wr3 forward is not backward, wr4 memory on a causal set |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
