# Proof golf: the alternating-sum bracket in moves (Dec 12, 2026)

**Tree [9.2.5.3.14-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_14__GolfAlternating.lean`

## What this is

The third bounds hole, picked because the Lee–Yang hand proof below p = 4 leans on it: a sum of shrinking terms with
alternating signs stays between 0 and its first term, so a cut sum misses by at most the first term dropped, on a
known side. One new candidate move, **yield alternating sum between zero and first term**. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md). Lean:
[`Lean_9_2_5_3_14__GolfAlternating.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_14__GolfAlternating.lean), core Lean only, no
`sorry`. The needs list is [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

**The result.** For sizes a₀ ≥ a₁ ≥ … that are not negative, every alternating sum a₀ − a₁ + a₂ − … lies between 0
and a₀ (`yield_alternating_sum_between_zero_and_first_term`). Cut a longer sum after k terms, and the miss times
(−1)^k lies between 0 and a_k (`altSum_bracket`): cut after a plus term and the cut sum is too big, after a minus
term and it is too small, never by more than the first term left out. Global: one induction, no case split on
whether the length is odd or even.

## The proof in moves

1. **yield alternating sum between zero and first term** (new candidate): the sum of length n + 1 is a₀ minus the
   shifted sum a₁ − a₂ + …, which by the same fact lies between 0 and a₁ ≤ a₀. Interface: takes a sequence a with
   every aᵢ ≥ 0 and aᵢ₊₁ ≤ aᵢ, and a length n; returns 0 ≤ a₀ − a₁ + … ± aₙ₋₁ ≤ a₀. Familiar name: Leibniz's
   alternating series estimate.
2. **Cut.** A sum of length k + n is the first k terms plus (−1)^k times the alternating sum of the rest
   (`altSum_cut`). Apply the move to the rest.

## The scorecard

| Piece | Lines |
|---|---|
| `yield_alternating_sum_between_zero_and_first_term` (the new move) | 8 |
| `altSum_cut` and `altSum_bracket` (the cut) | 17 |
| `altSum`, `neg_one_pow_mul_self` (housekeeping) | 6 |

The [proof index](../../../../../docs/PROOF-INDEX.md) already has the same bound for one series, Gregory's series for
the arctangent (page [0.3.2](../../../../0__trunk/0_3_2__pi/), `greg_even_le_odd` and its neighbours). This page proves
it once for every shrinking sequence, so later bounds can call it instead of redoing it per series.

## What it means for the moves

- **yield alternating sum between zero and first term** is a candidate with no use yet in a finished proof; it is
  built for the Lee–Yang near bound, where cos t is squeezed between 1 − t²/2 and 1 − t²/2 + t⁴/24 by cutting its
  Taylor series. Those cuts need the move, applied to the terms left out, plus one check that those terms
  t^(2j)/(2j)! shrink: each over the one before is t²/((2j+1)(2j+2)), so from the t² term on they shrink once
  t² ≤ 12. (`altSum_bracket` asks every term to shrink; for a cut, the move on the dropped terms alone is enough.)
- **The gap.** Core Lean has no real numbers, so cos, exp and log are not there to apply the move to. Over the
  fractions the move applies to every finite cut of their series with a rational t, which is the polynomial shadow the
  bound needs; the step from "every cut" to "the function" needs a limit the language does not have yet. This is noted
  on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

## Assumptions

- The sizes are fractions that are not negative and never grow (both needed: with a growing size the sum can leave
  the bracket).
- Finite sums only; the infinite series and its limit are outside core Lean.
- Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| Alternating series estimate | known (Leibniz; any analysis text) |
| Proof by one induction on the shifted sum | known (standard) |
| As one candidate move for every shrinking sequence, aimed at the Lee–Yang cosine cut-offs | reframing (ours) |

No new mathematics.
