# Proof golf: AM–GM for n numbers in moves (Dec 11, 2026)

**Tree [9.2.5.3.12-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_12__GolfAMGM.lean`

## What this is

The first bounds hole: numbers that are not negative multiply to at most their mean to the power of how many there
are. It brings one new candidate move, **yield power curve above tangent line** (a power curve sits above its tangent line), the first
move in the set aimed at size bounds instead of counting. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md). Lean:
[`Lean_9_2_5_3_12__GolfAMGM.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_12__GolfAMGM.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, on a call: "let's see if we can work on proofs that are a little bit more like this. In the
sense that we need to prove bounds as opposed to count zeros." The aim is a move set that can reach the size bounds
the Lee–Yang hand proofs need, working up from the most fundamental bounds.

**The result.** AM–GM for any number of fractions that are not negative (`am_gm`), proved globally: one induction,
no case split and no sorting of the numbers. 10 lines of proof on top of the new move (6 lines). It is the first
proof of AM–GM for more than two numbers in the repo.

![Left: a 2 by 8 rectangle and a 5 by 5 square. Right: y = t cubed above its tangent line at 5](figures/am-gm.png)

*Left: same mean side, and the square holds the most (16 against 25). Right: the move. When x = 2 joins the numbers
2 and 8, the mean moves from a = 5 to b = 4. The tangent to t³ at the old mean, read at the new mean, is exactly
a²·x = 50, and the curve is higher there (b³ = 64). The red gap is what the move proves is never negative.*

## The proof in moves

1. **yield power curve above tangent line** (new candidate): for a, b not negative, a^n·((n+1)·b − n·a) ≤ b^(n+1). The left side is
   the tangent line of t^(n+1) at a, read at b. One induction: each step adds (n+1)·a^n·(b − a)², a square times
   something not negative (`yield_power_curve_above_tangent_line`). This is Bernoulli's inequality in tangent form.
2. **one number joins**: a list with mean a and length n gets a new number x; the new mean is b. Then
   (n+1)·b − n·a = x exactly, so the move reads a^n·x ≤ b^(n+1).
3. The old list's product is at most a^n (the step before), so the product with x is at most a^n·x ≤ b^(n+1)
   (`am_gm`). Start from one number, where the product is the mean.

## The scorecard

| Piece | Lines |
|---|---|
| `yield_power_curve_above_tangent_line` (the new move) | 6 |
| `am_gm` (the proof) | 10 |
| `mean`, `sum_nonneg`, `mean_nonneg` (housekeeping) | 9 |

No earlier n-number AM–GM in the [proof index](../../../../../docs/PROOF-INDEX.md); the two-number case is already
in moves on the [showcase](../../9_2_5_2__showcase/README.md) (by the discriminant).

## What it means for the moves

- **yield power curve above tangent line** is a candidate with one use. It is the bound form of convexity for powers: a curve that
  bends up sits above every tangent line. The same pattern (curve above its tangent, the gap a square) is what
  Laplace-type and Stirling-type estimates lean on, so it is a first step toward the Lee–Yang size bounds. It
  differs from **yield bound by line** (Jensen's page; since Dec 13, 2026 a setting of yield weighted average on same side of line): that move averages points that already sit above a line;
  this one proves that the power curve does.

## The journey

1. **Most fundamental first.** Triangle inequality, two-number AM–GM, Cauchy–Schwarz and Jensen are already in moves
   (showcase), and Bernoulli is already proved several times in the index. AM–GM for n numbers was the first basic bound
   missing.
2. **Avoiding a split.** Cauchy's 1821 proof goes up through powers of two and back down, and the "smoothing" proof
   picks one number above and one below the mean. Both split or sort. The route through Bernoulli's tangent form
   needs neither: each new number moves the mean, and the tangent at the old mean covers it.
3. **The one identity.** The whole step rests on (n+1)·b − n·a = x: the new total minus the old total is the number
   that joined.

## Assumptions

- The numbers are fractions that are not negative (needed: with a negative number the product can exceed the mean's
  power).
- `yield_power_curve_above_tangent_line` needs a, b not negative.
- Nothing is checked only numerically; `figures.py` re-checks the identity and the bound on sample lists in exact
  fractions for the picture.

## Known vs new

| Claim | Status |
|---|---|
| AM–GM for n numbers | known (Cauchy, 1821) |
| Proof through Bernoulli's inequality in tangent form | known (standard) |
| Reading it as one candidate move used once per number | reframing (ours) |

No new mathematics: a known proof in our language, and a first move for size bounds.
