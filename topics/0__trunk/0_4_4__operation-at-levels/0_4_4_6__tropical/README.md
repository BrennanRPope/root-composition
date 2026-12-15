# Tropical numbers: the operation becomes a tropical line, and the wall becomes its corner (Dec 15, 2026)

**Tree [0.4.4.6-W](../../../../docs/TREE.md)** · working · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 6 of [0.4.4](../README.md) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

**What this is.** The operation a ∘ₖ b = a + b + k·ab worked out in tropical numbers (min-plus), with a Lean proof in
Root Composition Language and exact checks. It closes the open item "Prove a tropical slice in Lean" on
[0.4.4.1 number jobs](../0_4_4_1__number-jobs/README.md) and [0.4.4.3 the number recipe](../0_4_4_3__number-recipe/README.md),
where tropical numbers were listed as unproven. Status: **working** until the Lean file builds (it was written in a
session that can't run Lean; a Mac build is needed). Parent: [0.4.4](../README.md).

Brennan, Dec 15, 2026 (call): "let's go ahead and work on tropical."

Lean: [`Lean_0_4_4_6__Tropical.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_6__Tropical.lean)
(no `sorry`, no real numbers; **not built yet**). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **14 of 14 pass** (exact fractions, p = 2, 3, 5). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/).

## The picture first

In tropical numbers you keep only a number's size class: think of a fraction by how many times a prime p divides it
(its p-adic valuation, written v). Adding two numbers of different size classes keeps the bigger one, which is the
smaller valuation; multiplying adds valuations. So "plus" becomes **min** and "times" becomes **+**.

Read the operation that way and it becomes **min(A, B, K + A + B)**, with A = v(a), B = v(b), K = v(k). Plot where the
minimum is won and the plane splits into three regions along three rays from one corner: a **tropical line**.

![The operation in tropical numbers is a tropical line; the corner sits at the wall](figures/fig1-tropical-line.png)

- Above or to the right of the corner, A or B wins: composing **adds** (keeps the bigger number).
- Below and to the left of the corner, K + A + B wins: composing **multiplies** (the k·ab term rules).
- The **corner** sits at (−K, −K): exactly the valuation of the wall, −1/k. The wall, which in ordinary numbers absorbs
  everything, becomes the crease where adding turns into multiplying.
- The **dial slides the corner** along the diagonal; at k = 0 (K = +∞) the corner leaves the plane and only adding is
  left.

![The dial slides the corner](figures/fig2-dial-slides-vertex.png)

## The result

1. **Root composition holds in tropical numbers, with no new proof.** Tropical integers (ℤ with +∞) are a commutative
   semiring (`instCommSemiring`), so the operation is already defined on them and reads min(A, B, K + A + B)
   (`tropical_compose_fin`). Grouping, either order and the do-nothing value (+∞) come from the proof language's own
   moves, run unchanged (`yield_tropical_composition_grouped_ordered_with_identity`): one proof per fact.
2. **There is no wall in tropical numbers.** A tropical slope is min(0, K + A), never +∞, so no line is flat
   (`yield_tropical_slope_never_tropical_zero`), and no value absorbs on any dial
   (`yield_no_absorbing_element_in_tropical_numbers`). The would-be wall only clamps: it absorbs what is above it and
   passes what is below. Above the corner (K + A ≥ 0) the slope is tropical one and composing is plain min
   (`yield_tropical_composition_equal_tropical_sum_above_corner`).

   ![No wall: the crease](figures/fig3-no-wall-crease.png)
3. **Counting powers of p carries the operation to its tropical self, at the dial's count.** For any valuation v:
   v(a ∘ₖ b) ≥ (v a) ∘_(v k) (v b) (`yield_valuation_of_composition_at_least_tropical_composition`); exactly on slopes,
   v(1 + k(a ∘ₖ b)) = v(1 + ka) + v(1 + kb) (`yield_valuation_of_slope_of_composition_equal_tropical_product`); the
   wall goes to −v(k), the corner (`yield_valuation_of_wall_equal_negative_valuation_of_dial`,
   `yield_valuation_of_wall_equal_neg`); and a sum is exact when its two valuations differ
   (`yield_valuation_of_sum_equal_tropical_sum_when_valuations_differ`).

This is the finite, real-free version of the "cold limit" (Maslov dequantization) that 0.4.4.1 cited: no limit and no
real number, only whole-number valuations. That is the reason for taking this route.

## Misses and what is not derived

- **Equality off the line is only checked, not proved.** When the minimum is won once, v(a ∘ₖ b) equals the tropical
  value exactly (check T2, 10,406 cases). The Lean file proves the bound and the two-term case, not the three-term one.
- **On the line the bound can be strict** (check T2b: 841 of 1,594 ties). Where two terms tie, cancellation can push
  the valuation up. This is the usual tropical rule, kept as a negative result.
- **The wall does not survive.** Tropically there is no absorbing value at all; anything that leans on the wall in
  ordinary numbers has no tropical shadow except the corner.
- **Mostly known math.** The tropical semiring, valuations and the ultrametric inequality are textbook. What is ours is
  the reading below.

## The lead, and whether it is worth following

- **Counting zeros from coefficients.** A Newton polygon (the lower hull of the points (i, v(cᵢ)) of a polynomial's
  coefficients) counts, from the coefficients alone, how many roots have each valuation. That is a global count with no
  case split, the shape of the open question from Dec 10 ("a global way to count zeros from coefficients"). Over
  p-adic numbers it is exact. Over ordinary complex numbers the same picture only bounds the sizes of roots
  (Hadamard, Ostrowski, Pólya), so it does not by itself prove Lee–Yang, whose zeros sit on the unit circle where all
  sizes tie. Worth following as a tool for the count, not as a Lee–Yang proof.
- **Above the corner, composing becomes adding in a finer sense.** There the slope 1 + ka is 1 plus a multiple of p,
  where the p-adic logarithm converges and turns the operation into ordinary adding of logs (the multiplicative formal
  group; known). This links the tropical "adds" region to [0.4.4.3](../0_4_4_3__number-recipe/README.md)'s p-adic
  completion. Not proved here.

## Candidate moves (not promoted)

- **yield composition equal sum where slope equal one** (`yield_composition_equal_sum_where_slope_equal_one`, any
  commutative semiring; use count 1). A value whose line has slope one just shifts, so composing with it adds it.
- **view as valuation** (tropicalize: read each number by its count of a prime). Not reversible, since it forgets the
  unit part, so it stays a candidate; use count 1 (the bound in result 3).

Neither is in the move register yet; both wait for a second real use.

## Open

- Build the Lean file on the Mac and regenerate the theorem list (docs/SETUP.md step 5); then this page can go S.
- Prove the three-term equality off the tropical line (check T2) in Lean.
- Newton polygon in RCL: the zero count from coefficients, p-adic first.

## Assumptions

- Tropical numbers here are ℤ ∪ {+∞} (min-plus); max-plus is the same with signs flipped.
- `AddValuation` takes whole-number values: v 0 = +∞, v 1 = 0, v(xy) = v x + v y, v(x + y) ≥ min(v x, v y). The
  p-adic valuation on fractions is one; it is used in the checks, not built in Lean here.
- Results 1 and 2 are for tropical integers; result 3 is for any commutative semiring (the wall and the strict sum need
  a commutative ring).
- Checks are numerical samples with exact fractions (seed 20261215); only what is in Lean is proved.

## Known vs new

| Claim | Status |
|---|---|
| Tropical integers form a commutative semiring | known (Pin 1998; Litvinov and Maslov 2005; Mathlib `Tropical`) |
| v(f(a, b)) ≥ the tropicalized polynomial, equal off the corner locus | known (Einsiedler, Kapranov and Lind 2006; the fundamental theorem of tropical geometry) |
| Strict triangle inequality for valuations | known |
| The operation's tropical form is a tropical line with its corner at the wall's valuation (−v k, −v k) | reframing (the line is standard; reading the corner as the wall is ours) |
| No wall in tropical numbers: the absorbing value becomes a corner | reframing |
| The same proof-language moves prove the tropical operation's grouping, order and identity | new here (as a Lean instantiation) |
| Newton polygon as the global zero count asked for on Dec 10 | known tool, lead only |

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt): the 14 exact checks.
- [`figures.py`](figures.py), [`figures/`](figures/): the three pictures.
- [`Lean_0_4_4_6__Tropical.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_6__Tropical.lean).
