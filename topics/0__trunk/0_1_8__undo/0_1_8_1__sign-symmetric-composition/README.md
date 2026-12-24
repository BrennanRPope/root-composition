# The operation with mirrored negatives: a second view

**Tree [0.1.8.1-W](../../../../docs/TREE.md)** · working · 0 Trunk: the operation › 0.1 Statement and axioms › 0.1.8 The undo · Lean: `Lean_0_1_8_1__SignSymmetricComposition.lean`

> **Names:** some words on this page (view, book, gain, loss, inside the walls) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

What if a negative number swept by its size and kept its sign, so that losses mirrored gains? This page works that out. Status:
working; proved in core Lean with no axiom of choice and no real numbers. It is a **view, not a core result**: it changes no axiom and
leaves the operation a ∘ₖ b = a + b + k·ab as it is. Every name is provisional. Parent: [0.1.8 The undo](../README.md). Lean:
[`Lean_0_1_8_1__SignSymmetricComposition.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_8_1__SignSymmetricComposition.lean).

## The answer

**Yes, it is more symmetric, and for gains and losses it is the better scale. It is not a new operation:** it is today's, read on a
second ruler.

![The same five steps on two number lines. Today: a quarter is −3/4, half is −1/2, then 0, 1 and 3, with a wall at −1. Mirrored: −3, −1, 0, 1, 3, with no wall](figures/two-rulers.png)

Today's number measures a change against where it started, so doubling is +1 and halving is −1/2, though each undoes the other. The
mirrored number measures it against the **smaller end**, so they are +1 and −1. Write x ⋆ y for composing two mirrored numbers. On dial 1:

| Steps | Today, ∘₁ | Mirrored, ⋆ | Why |
|---|---|---|---|
| 2 with 3 | 11 | 11 | gains don't change |
| −2 with −3 | 1 | −11 | the exact mirror |
| 3 with −2 | −5 | 1/3 | undo 2 from 3 |
| 4 with −4 | −16 | 0 | a negative is an undo |

## How it was found

**First try: put the size straight into the formula.** The plainest reading is a + b plus half of (|a|·b + a·|b|). It mirrors, but it
doesn't group: 1, 1, −1 gives 2 one way and 1 the other. A miss.

**Second try: let the first sign win.** Compose the sizes and keep the first number's sign. This groups, mirrors and leaves gains alone,
but then 1 with −1 is 3 and −1 with 1 is −3, so order starts to matter and nothing is undone. A miss.

**Third try: let a negative be an undo.** Two rules already force it. If order doesn't matter and losses mirror gains, then x with −x is
its own opposite, so it is 0. Undoing 2 from 3 is then the only value 3 with −2 can take.

## Two books

Write x⁺ for the gain in x and x⁻ for the loss; one of them is always 0. Gains compose with gains and losses with losses, each on
dial k as usual. The answer is the gap, measured in the smaller book:

**x ⋆ y = (P − N) / (1 + k·min(P, N))**, with P = x⁺ ∘ₖ y⁺ and N = x⁻ ∘ₖ y⁻.

![Left, 3 with −2: a gains strip of 4 cells and a losses strip of 3; ahead by 1 out of 3, so 1/3. Right, −2 with −3: one gains cell against a 3 by 4 block of losses; behind by 11, so −11](figures/two-books.png)

| Step | Equation | Shape |
|---|---|---|
| compose each side | slopes multiply: (1 + k·x⁺)(1 + k·y⁺), and the same for losses | two rectangles |
| compare | P − N | cut the smaller out of the larger |
| measure | divide by the smaller slope | count what is left in copies of the smaller |

## What is proved in Lean

One argument covers every sign and every dial. The change of ruler is one formula each way, u = x/(1 + k·x⁻) and back
x = u/(1 − k·u⁻), and the only fact about signs it needs is that a positive factor scales the loss.

| Fact | Lean |
|---|---|
| The two formulas undo each other and carry ⋆ to ∘ₖ | `ofDial_toDial`, `toDial_ofDial`, `toDial_signSymmetricComp` |
| So ⋆ groups | `signSymmetricComp_assoc` |
| −x is the undo of x | `toDial_neg_comp_toDial`, `undoOfToDial`, `signSymmetricComp_neg_self` |
| Turning both signs turns the answer's sign | `signSymmetricComp_neg_neg` |
| Two gains compose on dial k, two losses on dial −k | `signSymmetricComp_of_nonneg`, `signSymmetricComp_of_nonpos` |
| The two-books formula | `signSymmetricComp_eq_net` |
| **It is the only one** | `SignSymmetricExtension.unique` |

The last row says: on any dial k ≥ 0, a rule that groups, takes its inputs in either order, mirrors, and agrees with ∘ₖ on numbers at
least 0 is this rule. Drop "either order" and it fails, as the second try shows.

## What it is good for

- **Gains and losses.** Equal and opposite steps get equal and opposite numbers, and they cancel.
- **Evidence for and against.** On dial −1, with numbers between −1 and 1, ⋆ is exactly the rule that MYCIN, a medical expert system,
  took up around 1977 to weigh evidence: (x + y)/(1 − min(|x|, |y|)) for opposite signs. So this has been useful before, on
  another dial.
- **Nothing to steer around.** On dials k ≥ 0 every number has an undo, −x, with no wall to exclude.

## What it gives up

![The slope each number stands for. Today's line runs straight through 0 at the wall and on below. The mirrored curve follows it for gains, then bends at 0 and flattens out above 0](figures/slope.png)

- **Everything past the wall.** Its slopes are always above 0 (`slope_toDial_pos`), so nothing flips. Slopes below 0 are where the
  operation turns things round, and the complex numbers need the same freedom.
- **The whole numbers.** Today's operation keeps them; here 3 with −2 is 1/3.
- **One polynomial.** a + b + k·ab runs on matrices, quaternions and any ring. ⋆ needs to know which of two numbers is smaller.
- **Smoothness at 0.** The slope curve has a seam there: the two halves meet with the same tilt and then bend apart (by hand:
  1/(1 − x) = 1 + x + x² + …, against 1 + x).
- **Adding.** Mirrored numbers compose, they don't add. For plain adding take the log, sign(x)·log(1 + |x|), which leaves the fractions.

## Keeping lines, planes and volumes apart

Write a step as 3d, with d a unit of length, so that d² counts planes. (By hand and in `checks.py`, on dial 1; not in Lean.)

- **Same signs: easy.** −2d with −3d is −5d − 6d², the mirror of 5d + 6d².
- **Opposite signs: it doesn't end.** 3d with −2d is d/(1 + 2d) = d − 2d² + 4d³ − 8d⁴ + …
- **Mixed totals have no sign.** A gain of d + d² against a loss of 2d is a loss when d is below 1 and a gain when d is above 1, so
  "the smaller book" isn't settled until d is.

**What it would take: don't net.** Keep both books, (1 + 3d) for gains and (1 + 2d) for losses. Each multiplies up in whole numbers, a
negative swaps the books, and two pairs stand for the same change when their cross products match. The sign is read only when somebody
asks for a number.

## What it could become

The two books are the part worth following. A pair of records needs no division, no order and no choice of ruler, so it could run on the
[full structure of a chain](../../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md), with
every line and plane kept on its own side. It is a small lead: making undos by keeping pairs is a standard construction (the group of
fractions of a commutative monoid), and MYCIN itself first kept two books, a measure of belief and one of disbelief, before it went to one
number. What is open is whether the pair adds anything once each side is a full record. As a scale of its own
⋆ is finished: it is settled by its four rules, and it is known on one dial.

## Assumptions

- Lean: any ordered field whose order can be decided, the fractions included. Numbers are inside the walls, 1 + k·|x| > 0, which on dials
  k ≥ 0 is every number. Uniqueness is stated for k ≥ 0.
- By hand or by `checks.py` only: the first two tries, the two rulers' readings as changes, the match with the certainty-factor formula
  over a grid of fractions, the seam, the log, and everything with d.

## Known vs new

- **Known.** The change over the smaller end is one of the indicators of relative change compared by Törnqvist, Vartia and Vartia
  (*The American Statistician* 39, 1985). On dial −1 the composition is the certainty-factor combining function that van Melle
  proposed for EMYCIN and MYCIN (Buchanan and Shortliffe, *Rule-Based Expert Systems*, 1984, chapter 10), whose number is a likelihood ratio's change over the larger end (Heckerman, 1986). Hájek (*Int. J. Man-Machine
  Studies* 22, 1985) placed such rules among ordered abelian groups, and Tsadiras and Margaritis (*Fuzzy Sets and Systems* 93, 1998)
  among uninorms. Extending a t-conorm to signed numbers by the undo is due to Grabisch, De Baets and Fodor ("The quest for rings on
  bipolar scales", 2004; arXiv:0804.1270). The log view is the modulus transformation at power 0 (John and Draper, *Applied Statistics* 29,
  1980) and the bi-symmetric log scale of charts (Webber, *Measurement Science and Technology* 24, 2013).
- **Reframing.** One formula for every dial, so that the certainty-factor rule (dial −1), signed adding (dial 0) and mirrored gains and losses
  (dial 1) are three settings of it, with one constructive proof.
- **New.** Nothing is claimed as new mathematics.

*Rebuild the pictures with `python3 figures.py`; rerun the checks with `python3 tools/run_checks.py` on this folder's `checks.py`.*
