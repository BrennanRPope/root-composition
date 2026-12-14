# Out to infinity (Dec 13, 2026)

**Tree [9.2.5.4.17-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_17__ToInfinity.lean`

## What this is

Step 4 of the five steps toward integrals and Gamma in Root Composition Language (Brennan, Dec 13, 2026: "Yes build
those 5 steps"): the area under a curve all the way out to infinity, as a number. First check:
∫₀^∞ e^(−t) dt = 1. Status: working. Parent: [9.2.5.4 Limits](../README.md); builds on
[9.2.5.4.16 Curves whose values are numbers](../9_2_5_4_16__number-curves/README.md). Lean:
[`Lean_9_2_5_4_17__ToInfinity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_17__ToInfinity.lean),
core Lean only, no `sorry`.

## The picture

Take the areas out to the ends 0, 1, 2, …. Past the j-th end, every later area stays within a tail of the j-th
one, and the tails shrink to nothing. Each area out to an end is already a number (a run of shrinking brackets), so
the area out to infinity has two dials: which end j, and which step n of that end's bracket. Widen area j's step-n
bracket by tail j; no two of these widened brackets ever miss each other. A walk down the diagonals,
(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), …, visits every pair (j, n), so the widened brackets line up in one run and
close in on one number: the area out to infinity. No choices are made along the way; every cut is computed.

To find it: if a number Y is within the tail of every area out to an end, the area out to infinity is Y. For
e^(−t), the area out to the end j is 1 − e^(−j) (step 3), and e^(−j) sits between 0 and 2/(1 + j), because e^(−x)
times e^x is 1 and e^x is at least 1 + x. So every area is within 2/(1 + j) of 1, and the area out to infinity is 1.
One argument for every curve that settles; no case split.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The diagonal walk | `diagonalStep`, `diagonalPair`, `diagonalPair_walk`, `diagonalPair_onto` | every pair of whole numbers on one computed walk |
| Areas out to farther ends | `OutwardAreas`, `OutwardAreas.pair_cuts_never_cross`, `OutwardAreas.cuts_close` | areas that settle within a shrinking tail, and their widened cuts |
| The area out to infinity | `OutwardAreas.toInfinity` | the number those cuts close in on |
| **yield area to infinity equal by shrinking bound**, tail-bound setting (candidate; was yield area to infinity equal by tail bound, merged in Brennan's move review, Dec 14, 2026) | `yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound` | a number within the tail of every area out to an end is the area out to infinity |
| Settling from a shared bound | `settle_of_shared_bound` | areas each within b j of one number settle within 2·b j of each other |
| 0 ≤ e^(−x) ≤ 2/(1 + x) | `expSum_neg_eventually_bounded`, `exp_neg_between_zero_and_two_over` | from e^(−x)·e^x = 1 on partial sums (`product_gap_le`) and e^x ≥ 1 + x |
| **∫₀^∞ e^(−t) dt = 1** | `expNegArea`, `expNegArea_near_one`, `expNegOutward`, `area_under_exp_neg_to_infinity` | the areas out to 0, 1, 2, … within 2/(1 + j) of 1 |

Small helpers: `inv_le_inv_of_le` (a bigger positive fraction has a smaller inverse), `expTerm_eventually_at_most_half`
(twice a term of e^c's series is at most 1 past some point), `expNegTailBound` and its three facts.

## What is still open (the last step)

- **Step 5, Gamma:** done for whole numbers Dec 13, 2026 on [9.2.5.4.18](../9_2_5_4_18__gamma/README.md): Γ(n + 1) = n! and Γ(n + 2) = (n + 1) Γ(n + 1). Fractional s, with the blow-up of t^(s−1) near 0, is open there.
  Whole-number powers come first; the blow-up of t^(s−1) near 0 for s < 1 is its own later step. Gamma's areas will
  settle by the rules of step 2 (the area past an end is small) rather than from a known value.

## Assumptions

- The ends are the whole numbers 0, 1, 2, …; any run of ends that grows past every fraction would do. An outward run
  comes with its tails written down (nonnegative, shrinking past any ε > 0). Nothing here is checked only numerically.

## Known vs new

- **Known:** an improper integral is the limit of the integrals out to X as X → ∞; ∫₀^∞ e^(−t) dt = 1; the diagonal
  walk is Cantor's pairing. Mathlib: `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`, `integral_exp_neg_Ioi_zero`,
  `Nat.unpair` (on ℝ and ℕ).
- **Reframed (ours):** the route on brackets of fractions in core Lean, with every rate written down and no choice.
  Not new math.

## Files

- [`Lean_9_2_5_4_17__ToInfinity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_17__ToInfinity.lean): the theorems.
