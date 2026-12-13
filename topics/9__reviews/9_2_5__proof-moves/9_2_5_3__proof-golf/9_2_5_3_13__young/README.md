# Proof golf: Young's inequality in moves (Dec 12, 2026)

**Tree [9.2.5.3.13-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_13__GolfYoung.lean`

## What this is

The second bounds hole, and the first of the round aimed at the Lee–Yang hand proofs: Young's inequality, proved
from AM–GM for n numbers plus one new candidate move, **yield bases ordered like powers**. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md). Lean:
[`Lean_9_2_5_3_13__GolfYoung.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_13__GolfYoung.lean), core Lean only, no `sorry`. The list of
bounds this round is building toward is [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

*Dec 12, 2026 (move set 2.0, Brennan: "Drop those that you choose"):* the candidate yield bases ordered like powers was dropped as a copy (Mathlib's `le_of_pow_le_pow_left₀`); its lemma is now `le_of_pow_succ_le_pow_succ`. See [MOVES-VS-MATHLIB.md](../../../../../docs/MOVES-VS-MATHLIB.md). The story below keeps the names it had when written.

*Dec 11, 2026, 9:37 to 9:40 PM CT.* Brennan, on a call, relayed: "I really also want to make sure we're using the
new proof language we're building ... we started on this plan of doing like bounds"; "I think we're gonna have to
build it up from proving different things, the pieces, from other proofs." Then: "Perfect. Let's do it."

**The result.** Young's inequality for every pair of rational conjugate exponents (`young`), proved globally: no
case split. Over the fractions, 1/p + 1/q = 1 means p = (m + n)/m and q = (m + n)/n for whole m and n, and with
a = x^m, b = y^n it reads

  x^m · y^n ≤ (m · x^(m+n) + n · y^(m+n)) / (m + n).

The square case m = n = 1 is x·y ≤ (x² + y²)/2.

## The proof in moves

1. **One list.** Put m copies of x^(m+n) and n copies of y^(m+n) in a list. Its product is (x^m·y^n)^(m+n); its
   mean is the right side of Young.
2. **AM–GM** (page [9.2.5.3.12](../9_2_5_3_12__am-gm/README.md), its move **yield power curve above tangent line**): the product is at
   most the mean to the power m + n.
3. **yield bases ordered like powers** (new candidate): two numbers that are not negative are ordered the way their
   equal powers are. So x^m·y^n is at most the mean. Interface: takes u, v ≥ 0 and u^(N+1) ≤ v^(N+1); returns
   u ≤ v. Familiar name: taking a root keeps order.

## The scorecard

| Piece | Lines |
|---|---|
| `young` (the proof) | 27 |
| `yield_bases_ordered_like_powers` (the new move) | 4, on a 9-line helper `pow_lt_pow` |
| list and power housekeeping (`prod_replicate`, `sum_replicate`, `mul_pow`, `pow_add`, `prod_app`, `sum_app`, `pow_mul`) | 14 |

Most of the 27 lines are list bookkeeping: core Lean has no lemma for the product or sum of a list of copies. The
idea is the three steps above. No earlier Young's inequality in the [proof index](../../../../../docs/PROOF-INDEX.md).

## What it means for the moves

- **yield bases ordered like powers** is a candidate with one use. It is the step that undoes a power, which any
  bound proved on squares or higher powers needs at the end (Cauchy–Schwarz in squared form, the triangle inequality
  in squared form, AM–GM's root). It is the bound form of the fact that a root keeps order.
- Young's inequality is the step that splits a product into a sum of powers. In the Lee–Yang tails it is the kind of
  step that turns a product of a power and an exponential into two terms that can be bounded one at a time.

## Assumptions

- x and y are fractions that are not negative; m + n > 0 (one of the weights is positive).
- Exponents are rational only. Young's inequality for real exponents needs real powers, which core Lean does not
  have.
- Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| Young's inequality | known (W. H. Young, 1912; Hardy, Littlewood and Pólya, *Inequalities*, 1934, §2.5 and §8.3) |
| Proof from weighted AM–GM | known (standard) |
| The rational-exponent form with whole powers, and the chain of moves | reframing (ours) |

No new mathematics: a known proof in our language, and a move for undoing a power.
