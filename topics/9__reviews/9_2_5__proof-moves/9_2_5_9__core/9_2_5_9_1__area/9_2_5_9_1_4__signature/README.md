# The filling rule in every layer, and what the layers pin down

**Tree [9.2.5.9.1.4-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_4__FillEveryLayer.lean`, `Lean_9_2_5_9_1_4__WhatTheLayersPinDown.lean`

> **Names:** some words on this page (layer, aggregate, slope, step, weight, interleaving) also mean something else in standard
> math, physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

Three questions about the layer aggregates of page [9.2.5.9.1](../README.md), which the literature calls a *signature*. Can a dial
make it more than the known one? What happens when two of its numbers are multiplied? How much of a walk can be read back from
it? Status: working; the statements marked Lean are built and checked, with no `sorry`, no axiom of choice and no real numbers.
The two main statements could become moves; they are not in the move register yet, and every name is provisional. Parent: [9.2.5.9.1 Area and volume as layers of a
composition](../README.md). Lean:
[`Lean_9_2_5_9_1_4__FillEveryLayer.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_4__FillEveryLayer.lean)
(question 2) and
[`Lean_9_2_5_9_1_4__WhatTheLayersPinDown.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_4__WhatTheLayersPinDown.lean)
(question 3).

**Layer aggregates are totals, not pieces.** For each order of directions they keep one number, the sum of all the boxes a walk
makes in that order. The boxes themselves are not in it. So question 3 asks exactly what the totals lose.

## 1. The dial alone adds nothing new

| Dial | What the layer aggregates are | Lean |
|---|---|---|
| any k you can divide by | dial 1 in other units, with nothing lost | `timesDial_compose`, `timesDial_injective` |
| 0 | the lengths only, added like a vector | `entry_compose_dial_zero` |
| some power of k is 0 | everything stops at a fixed layer: a truncated signature | `layer_zero_of_dial_power_zero` |

The filling rule below, with a weight that can be set, is in print too (Guo and Xie, as the *mixable shuffle product of weight λ*).
What the dial does give is one statement for all of these at once. Other number systems, where k can neither be divided by nor
has a zero power, only mix the rows of the table; that remark is by hand.

## 2. The filling rule, in every layer at once

On page 9.2.5.9.1 the two regions beside a walk, with the corner each step cuts, fill its rectangle. That is one length times
another. **The same holds for any two entries: their product is the sum of the entries at every way of interleaving the two
words**, once products of directions are letters too, so that a corner has an entry to land in. For any chain that is
`iteratedSum_mul`. A way of interleaving is a way across a rectangle, one word along each side.

![The five ways across a rectangle two wide and one high; three go side by side, two use a diagonal](figures/ways-across.png)

A diagonal is a corner: two letters land on the same step. The dial sets what a corner counts for.

| Walk | Weight of a diagonal | Lean |
|---|---|---|
| a chain of steps on dial k | k | `yield_product_of_layers_equal_sum_over_interleavings`, for steps whose merged letters hold products |
| a curve | 0: only the ways without a diagonal | `Curve.yield_product_of_layers_of_curve_equal_sum_over_interleavings` |

**One argument covers every layer.** "These layer aggregates multiply by interleaving" is a property that composing keeps
(`Interleaves.cutSum`), so it is enough to check one step.

| Step | Equation | Shape |
|---|---|---|
| cut and interleave in either order (`interleaveSum_cutSum`) | interleave, then cut = cut, then interleave | a way across the whole rectangle, stopped at a point, is a way across each of two smaller rectangles |
| check one step (`step_interleaves`) | (k·vᵢ)·(k·vⱼ) = k·(k·vᵢvⱼ) | one step's rectangle is all corner |
| carry (`layerAggregatesOfSteps_interleaves`) | the rule for every link gives the rule for the aggregate | join the rectangles corner to corner |

**A curve is the same rule with the weight closing in on 0.** Cut the curve into steps δ wide, and read a corner as δ times the
product of the two *slopes*. The rule then holds exactly, with weight δ, and every entry stays bounded however fine the cut is.
So all the ways with a diagonal together are at most δ times one fixed number, and they vanish in every layer at the same time
(`interleaveSum_near_weight_zero`, `Curve.layerAggregates_interleaves`).

## 3. What the totals lose

**A chain of steps can be read back from its layer aggregates, except for two things** (Lean,
`yield_equal_layer_aggregates_iff_reordered_along_lines`):

1. steps of nothing;
2. the order of neighbouring steps along one straight line.

They lose nothing else. A chain that turns at every corner is pinned down exactly, step by step (`eq_of_same_sums_of_turns`).

![A walk; the same walk with two steps on one line trading places, which has the same layer aggregates; the same steps with one moved past a turn, which doesn't](figures/what-it-forgets.png)

**How the proof finds the first step: it hits the wall.** Read the layer aggregates against the first step v₀. Each step then acts as a line
y = m·x + b, with slope m = 1 − c·vᵢ, and c is chosen so that v₀ itself has slope 0. A slope of 0 wipes out everything after it, so
the whole reading is 0. The other chain has the same layer aggregates, so it reads 0 as well. A step along the same line has another slope,
which can be divided out. A step off the line would leave the biggest box behind it standing. So the other chain meets slope 0
before it turns, and the step there is v₀. Take it off both chains, and go on.

![Two walks with the same layer aggregates, read backwards from 1: each step multiplies, and the step with slope 0 brings both to 0](figures/found-at-the-wall.png)

**The same thing in standard algebra.** Write a step v as 1 + v in the free algebra on the directions, where letters don't
commute. A chain is then a product, and the claim is that two such products are equal only when neighbouring proportional factors
have traded places. It follows quickly from known tools (by hand):

1. Read each step v as the slope 1 − c(v), with c(v₀) = 1, and take the derivative twisted by that slope: D(v) = v ⊗ 1 and
   D(a·b) = D(a)·b + slope(a)·D(b). For (1 + v₀)·Q it is v₀ ⊗ Q, since the first slope is 0.
2. For the other product it is a sum of uₛ ⊗ (the factors after uₛ), up to the first step with slope 0. Those later factors have
   different degrees, so they are independent.
3. So every one of those uₛ is along v₀, and the last of them is v₀. Move it to the front, cancel, and go on.

This is the proof above with the walk down the chain done in one stroke. It could replace it, if the library had the free algebra.

A single number is stuck at the wall, 1 + k·a = 0. Here the wall is what makes the step visible.

**To keep more, total more.** With products of directions as extra letters (how much of i times i each step has), the order along
a line is kept as well, and only steps of nothing are lost. That is known (Diehl, Ebrahimi-Fard and Tapia). Keeping every box in
place of its total loses nothing, not even a step of nothing (`links_fullStructure`); that is the full structure of page
[9.2.5.9.1.5](../9_2_5_9_1_5__full-structure/README.md), and the layer aggregates are its totals.

**Steps and curves lose different things.** A step out and the same step back is not nothing for a chain: it leaves the corner
−k·v² (`face_of_two_steps`). For a curve it is nothing, because a curve keeps no corners.

### What the curve case would take

For a curve, the known answer is that the signature loses the speed and any stretch that is walked and then walked back, and
nothing else (Chen for smooth paths; Hambly and Lyons for paths of finite length). It is not proved here; page
[9.2.5.9.1.7](../9_2_5_9_1_7__steady-curves/README.md) proves it in Lean for curves that never stop and turn gently. The proof above doesn't
carry over as it stands: a straight piece of a curve acts with the slope e^(−c·v), and that is never 0, so there is no wall to
hit. Three steps lead there, easiest first:

1. **A curve with a direction that always rises**, such as time. The entries with one letter for the height and the rest for time
   are the height's moments, and moments pin down a height of bounded speed. This needs the approximation of a curve by
   polynomials, which the library doesn't have yet.
2. **A curve made of straight pieces.** Compare how fast the readings grow as c grows, instead of looking for a 0. The fastest
   growing piece takes the place of the step at the wall.
3. **Any curve with a top speed.** "Walked and walked back" has to be said without deciding whether a curve ever stands still,
   which can't be done constructively. A form with an error is the likely statement: layer aggregates that agree closely, in many layers,
   come from curves that agree closely once what is walked back is cut away.

## What didn't work

- **Doing the layers one by one.** Degree two by parts and degree three by hand give no pattern for the fourth. Asking what composing
  keeps, instead of what each layer equals, gave all of them.
- **Bounding each corner by its size.** Reading a corner as Δxᵢ·Δxⱼ makes it small, but then every layer needs its own estimate of how
  small. Reading it as δ·slope·slope keeps every entry bounded and leaves a single δ in front.
- **Comparing the top layers.** The biggest box gives each step up to a scale, and the next layer down starts to fix the scales, but
  the scales along one line stay tangled. Looking for the step at the wall avoids the scales.

## What this could replace

Proposals only; nothing is deleted.

- **The filling rule with one letter** (`Curve.length_mul_entry_eq_insertedSum`, with `insertCorners` and its bounds) is the case of a
  one-letter word here (`insertedSum_eq_interleaveSum`). One proof could serve both, if the general rule moved before page
  9.2.5.9.1.1's reading of it.
- **Fill** (`yield_opposite_faces_and_step_corners_equal_product_of_lengths`) and the two faces of a curve are the case of one
  letter each.

## Assumptions

- The filling rule for steps asks for a commutative semiring: adding and multiplying, with no subtraction and no order. Merged
  letters must hold products; `iteratedSum_mul` builds them for any chain.
- For curves, as on page 9.2.5.9.1.1: a top speed, and fraction places at fraction times.
- Question 3 asks for a field where equality can be decided (the fractions, say), a dial that can be divided by, and finitely many
  directions. Constructive reals are not covered, since whether two of them are equal can't always be decided. For them a statement
  with "visibly different" in place of "different" is the natural next form.
- By hand only: the remark on other number systems in section 1, and all of "What the curve case would take". The figures' script
  checks the drawn examples on fractions.

## Known vs new

| Here | Status |
|---|---|
| the filling rule for chains of steps | **known**: the quasi-shuffle identity (Hoffman; Diehl, Ebrahimi-Fard and Tapia, also over semirings); with a weight, Guo and Xie |
| the filling rule for curves | **known**: the shuffle identity (Ree; Chen) |
| one weight from steps (k) to curves (0) in one proof, constructive, with no choice and no real numbers | **ours**: the route, not the mathematics |
| layer aggregates with products of directions as letters pin down a chain up to steps of nothing | **known**: Diehl, Ebrahimi-Fard and Tapia, Theorem 3.15 of the semiring paper; not proved here |
| with plain directions only, exactly the order along a line is lost as well | **a short consequence of known algebra**, by the argument in section 3 (derivatives in a free algebra, after Fox and Magnus). The exact statement was not found in print in two searches; the case where every step has 1 along a fixed direction, such as a clock, is Lemma B.8 of Toth, Bonnier and Oberhauser. Ours: the Lean proof, and its picture of the wall |
| signatures of paths in Lean | no finished version found in a search in December 2026; an open issue of the mathfinlib project plans one on Mathlib |

**Is there a lead?** Yes: the curve case in constructive form, proved in Lean for curves that never stop and turn gently on page [9.2.5.9.1.7](../9_2_5_9_1_7__steady-curves/README.md). A second one, steps that may be undone, is settled on page
[9.2.5.9.1.6](../9_2_5_9_1_6__undone-steps/README.md). The dial on its own is not one, and the main statement above is not new mathematics.

## Next steps

- **Steps that may be undone** (answered on page [9.2.5.9.1.6](../9_2_5_9_1_6__undone-steps/README.md)). The layer aggregates then lose one more
  thing: if the tips of three steps a, b, c lie on one straight line, a, undo b, c has the same layer aggregates as c, undo b, a. That, a step
  against its own undo and a step of nothing are everything, proved in Lean. [`checks.py`](checks.py) is the first search, on short
  chains in the plane.
- The curve with a rising direction, then the curve of straight pieces, as above. Both are covered by hand on page
  [9.2.5.9.1.7](../9_2_5_9_1_7__steady-curves/README.md), by one argument; curves that never stop and turn gently are done in Lean.
- "Visibly different" steps, so that question 3 covers constructive reals.
- The two replacements proposed above.

## Sources

The arXiv papers were consulted online in December 2026 for the points named here, not read in full.

- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Time-warping invariants of multidimensional time series", *Acta Applicandae
  Mathematicae* 170 (2020). https://arxiv.org/abs/1906.05823
- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Tropical time series, iterated-sums signatures and quasisymmetric functions" (2020).
  https://arxiv.org/abs/2009.08443 (Lemma 2.13, Theorem 3.15).
- L. Guo and B. Xie, "Structure theorems of mixable shuffle algebras and free commutative Rota–Baxter algebras" (2008).
  https://arxiv.org/abs/0807.2267
- M. E. Hoffman, "Quasi-shuffle products", *Journal of Algebraic Combinatorics* 11 (2000) (from memory).
- R. Ree, "Lie elements and an algebra associated with shuffles", *Annals of Mathematics* 68 (1958) (from memory).
- K.-T. Chen, "Integration of paths: a faithful representation of paths by noncommutative formal power series", *Transactions of
  the American Mathematical Society* 89 (1958) (from memory).
- B. Hambly and T. Lyons, "Uniqueness for the signature of a path of bounded variation and the reduced path group", *Annals of
  Mathematics* 171 (2010). https://arxiv.org/abs/math/0507536
- C. Toth, P. Bonnier and H. Oberhauser, "Seq2Tens: An efficient representation of sequences by low-rank tensor projections" (2020).
  https://arxiv.org/abs/2006.07027 (Lemma B.8).
- R. H. Fox, "Free differential calculus I", *Annals of Mathematics* 57 (1953) (from memory).
- P. M. Cohn, *Free Rings and Their Relations* (from memory), for unique factorisation in a free algebra, a second way to the statement.
- mathfinlib, "Signatures of paths", issue 538 (opened November 2026).
  https://github.com/formal-applied-math/formal-mathfin/issues/538
