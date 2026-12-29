**Tree [3.3.3.4.39-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md) · also at [3.4.2.2](../../../3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md)

# An update that keeps the squares pulls straight

**What this is.** Core result 2.11 ([AXIOMS](../../../../../docs/AXIOMS.md)) says that clocks pull on each other in a straight line: so much for each step of gap. When this was written its proof let the pull act on an *average* that a clock need never show, while axioms 3b and 3c speak of what clocks show, and this page looked for a reason that speaks of the times shown. Since Dec 29, 2026 2.11 speaks of single numbers too, from a hidden order on tables that two far clocks share. This page needs no such table. Parent: [3.3.3.4](../README.md). A [proposal under review](../../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) rests on this page; nothing here rests on the proposal.

**The answer: if an update keeps the squares, the pull is straight.** Square how far each clock moved, and add each link's strength times its stretch now times its stretch before. An update that lets each clock go on as it went and adds a pull, read only from what the clocks show now, keeps that total, from every start, exactly when the pull is straight and equal and opposite on every link. Proved in Lean for any finite number of clocks and any links. **It is a trade, and it asks more than 2.11 gives:** no rest, clocks that all count the same in the total, and equal strengths at both ends of a link. What it gains is that it speaks of shown times, and that it comes apart into simpler things.

## The picture

![Left, a straight pull: gap before against gap now stays on one oval, tick after tick. Right, a bent pull leaves the oval](figures/ks1_kept_squares.png)

Two clocks, tied with a strength between nought and one. Each dot is one tick: the gap before across, the gap now up. All dots with the same total lie on one oval. A straight pull stays on its oval, and a bent pull leaves it.

## The steps

**1. How the total moves.** Call it K. Take any update at all, and let *tick* stand for 2·now − before + pull, with a straight pull of the given strengths. Then (`kept_total_moves_by_what_next_misses_of_tick`)

> K(next, now) − K(now, before) = the sum over the clocks of (next − before) × (next − tick).

Every link is counted from both its ends, so the Lean total is twice K.

**2. So the pull is straight** (`update_keeps_squares_if_and_only_if_pull_is_rest_and_gaps`). Let the update keep each clock's own zero and motion (axioms 2b and 2c), and read no other clock's value *before*. Then next is 2·now − before and a pull that reads only what the clocks show now. What next misses of the tick doesn't know *before*. Move one clock's *before* by a step: the sum changes by twice what that clock misses, and it has to stay nought. So nothing is missed. The way back is step 1 again.

*Shape:* going on as it went sends every *before* straight through one center to the far side. The kept total has one such center, and the pull has to put it there. One argument does for every net.

**3. What the condition on *before* is for.** Two clocks can swap their motions, each going on as the *other* went. That keeps both zeros, the shared motion and the squares, and it is no pull (worked values in the test file).

**4. The hidden order, for any number of neighbors** (`every_clock_hides_order_if_and_only_if_rest_and_gaps`). [3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md) has it for two: use one clock's update here and at a far end, on every shared table, and nobody can tell which end ticked first exactly when the pull is a rest and so much for each gap. The same holds for a clock of any net whose update keeps its own zero and motion. Such a pull may still pull the two ends of a link unequally.

**5. The two put together** (`squares_kept_if_and_only_if_order_hidden_and_pushes_returned`), for an update that keeps its own zero and motion:

> **The squares are kept, with no rest and for some strengths equal from both ends, exactly when three things hold: every clock hides its order, every push is returned, and nothing is pulled when all clocks agree.**

*Returned* says: a clock's pull is made of pushes, one for each other clock. Each goes by the gap between the two, and what the one gives the other gives back, equal and opposite. It is the pull itself that is returned here, not a mass times the pull as on [3.4.2.2](../../../3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md). The hidden order makes the pull straight. The returned pushes make what is straight equal from both ends.

**6. Each part is needed** (checks and worked values).
- *Straight, with a link that pulls its ends unequally:* the order is hidden, and the squares aren't kept, since they count every clock the same (step 8). Three clocks in a ring, each pulled only by the next, run away from each other.
- *Bent, with every push returned:* neither.
- *Equal and opposite pushes that stay on when all clocks agree:* the order is hidden, and the squares aren't kept. This one was missed on paper and found by the proof.

**7. With a rest.** A clock's rest is what pulls it when all agree. Take twice each rest times (now + before) off the Lean total, and put the rest into the tick: steps 1 and 2 hold with the rest in both. The price is the floor of axiom 3c: when the rests don't add up to nought, the total can go below any number (check R2).

**8. Squares that weigh the clocks.** Give each clock a mass, and count its motion, and its strength on each link, that many times over. Then a straight pull keeps the total when *mass times strength* is equal at both ends of every link. Two clocks of masses 1 and 2, pulled with strengths 2 and 1, keep such a total, and not the squares above (check W1, by numbers only). So what rules out unequal strengths on this page is that every clock counts the same, and not that some square total is kept.

## Both sides

| | What there is | Where |
|---|---|---|
| **Clocks (relativity)** | an update that keeps the squares pulls straight | here |
| **Arrows (quantum)** | for two neighboring cells, the same total, up to a fixed factor, is the squares of their arrows added up, and those are odds | [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md), `arrows_square_to_what_is_kept` |

*Not offered as a [shared piece](../../../../../docs/BOTH-SIDES.md).* The arrows' side is a fact of that page and doesn't rest on this one.

## Why it has to be the squares

"An update keeps *something*" isn't enough (check S1). Let one clock stand still, and let the next gap be the size of the gap now, less the gap before. In whole numbers every start comes back after nine ticks, so something is kept, and the pull is bent. Two clocks can also keep these squares and a small extra term, with a bent pull (check S2).

## What stays assumed

- **The squares themselves.** Step 5 says what would earn them.
- **Returned pushes.** For straight pulls, one action stands behind the ticks exactly when *mass times strength* is equal at both ends ([3.4.2.2](../../../3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md)). For clocks of one mass, that is returned pushes. That nothing is pulled when all agree is asked besides.
- **For the hidden order, a shared step.** Where each clock keeps only its own readings, any pull hides the order, bent ones too ([3.3.3.4.34](../3_3_3_4_34__one-tied-step/README.md)). Why two far clocks would share a step, and tick on every page of what they share, stays open.
- **How strong the pull is.** The floor only bounds it.

## Assumptions

- Finitely many clocks. Values and strengths are whole numbers; fractions only in checks K1, K2, R1 and W1. Other dials aren't in Lean here.
- An update reads the clock's own value before and what all clocks show now. It may read clocks that aren't linked; that it doesn't comes out.
- Every clock counts the same in the squares. That is what rules out strengths that differ at the two ends of a link (step 8).
- Strengths equal from both ends of every link are part of the total. Steps 4 and 5 don't start from them.
- Not used in steps 1 to 3: a far cell. Not used anywhere: an average, no signalling, ensemble additivity, core result 2.11.

By numbers only: checks R2, W1, S1 and S2, and the ring that runs away.

## Known vs new

| Piece | Status |
|---|---|
| The quantity that a leapfrog step keeps when the force is linear | known: standard for the wave equation on a grid; here since round 17 of [4.4.29.32.1.4](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md) (`OwnZeroTick.keptQ_kept`) |
| A bent rule in steps that keeps such a quantity with an extra term | known: McMillan 1971 |
| The rule \|now\| − before comes back after nine steps | known: a well-known puzzle (Brown 1983) |
| An action exists only for returned pushes | known: Helmholtz 1887; here [3.4.2.2](../../../3_4_2__quantum-action/3_4_2_2__balance-of-pushes/README.md) |
| Kept squares give the straight pull, on any net, with own zero and motion | ours as a statement and a Lean proof, and short. Not searched for in print; likely known in other words |
| Kept squares are a hidden order, returned pushes and no rest together | ours as a statement and a Lean proof, put together from 3.3.3.4.24 and the line above. Not searched for in print. Not new physics |

Names and years are from general knowledge, not reread for this page.

## Next steps

- Earn the squares: find where two far clocks get the step they share.
- Say what gives back the push that content makes on a clock ([4.4.36](../../../../4__gravity/4_4__time-study/4_4_36__content-in-the-tick/README.md) puts content in as a rest).
- Try squares that weigh each clock by a mass: they allow strengths that differ at the two ends of a link. Is that a way in for content?

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_39__KeptSquares.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_39__KeptSquares.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_39__KeptSquares.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), a few seconds. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) ks1.
