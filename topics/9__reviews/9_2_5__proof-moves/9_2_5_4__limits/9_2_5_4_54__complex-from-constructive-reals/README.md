# Complex numbers from the constructive reals (Dec 20, 2026)

**Tree [9.2.5.4.54-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_54__ComplexFromConstructiveReals.lean`

## What this is

The bridge from the constructive reals to the complex numbers, built in Lean with nothing that reaches
`Classical.choice`: complex numbers as pairs of constructive reals, a commutative ring with i·i = −1, with inverses
wherever the size is apart from zero, and shown to be exactly the maps of the plane of numbers that keep a quarter
turn. Status: working. Parent: [9.2.5.4 Limits](../README.md); it builds on
[9.2.5.4.53, constructive reals](../9_2_5_4_53__constructive-reals/README.md) and the fractions of
[9.2.5.7](../../9_2_5_7__fractions/README.md). Lean:
[`Lean_9_2_5_4_54__ComplexFromConstructiveReals.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_54__ComplexFromConstructiveReals.lean),
with [`Lean_9_2_5_4_54__ApartFromZero.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_54__ApartFromZero.lean) for products that are 0 (Dec 27, 2026; page 7.2.12 counts zeros with it);
core Lean only, no `sorry`, no real-number type. Its physics use is core result 2.9, values are complex
([4.4.29.32](../../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md)).

## The picture

![Left: an F-shaped patch; a turn-and-stretch map gives the same picture before or after a quarter turn, a shear gives two different pictures. Right: a bracket pinning e and its reciprocal bracket, each end flipped, closing in on 1/e](figures/complex-from-constructive-reals.png)

- **Left.** Turn the plane of numbers a quarter turn, (x, y) ↦ (−y, x). A map that only turns and stretches (blue) gives
  the same picture whether it is done before or after the quarter turn. A shear (orange) gives two different
  pictures. The maps that agree with the quarter turn this way are exactly the turn-and-stretch maps
  [[a, −b], [b, a]], and composing two of them multiplies a + bi by c + di. So the complex numbers are the plane of
  constructive reals read through one quarter turn, not a new kind of number laid on top.
- **Right.** A number pinned above 0 by its bracket (blue, here e) has an inverse whose bracket is the same one with each
  end flipped, 1/hi to 1/lo (orange). At every step the number's lower end times its flip is exactly 1, so the two
  multiply to 1. The same flip, applied to the squared size |z|², inverts any complex number whose size is apart from 0.

## The journey

1. **Where it started.** Page 9.2.5.4.53 already had complex numbers whose parts are constructive reals, `BracketConstructiveComplex α`, with
   i·i = −1, and on Dec 18, 2026 its whole page was free of choice for any ordered field α. Two things were missing.
   The only worked example was at core Lean's fractions (`Rat`), whose lowest-terms lemmas reach choice, so the
   complex numbers people would actually use were not constructive. And complex numbers were only a record of two
   parts with a product: no ring of their own, no inverse, and nothing saying why these are the right pairs.
2. **The root of the choice.** Core `Rat` can't be changed from here, so the fix is at the root the library controls:
   the constructive reals proper are now named on the choice-free fractions of page 9.2.5.7,
   `ConstructiveReal = BracketConstructiveReal Fraction`, and the complex numbers on them, `ConstructiveComplex`.
   Page 9.2.5.4.53's worked example moved to those fractions.
3. **A ring, once.** The complex record of page 7.2.2 became a commutative ring in core Lean's sense for any
   commutative ring of parts (`ComplexNumber.instCommutativeRing`): every law is the parts' law. So `z + w`, `z * w` and
   `constructive_ring` work on complex numbers, and complex numbers whose parts are complex numbers (two cells, page
   4.4.29.32) are a ring too, with no new code. The conjugate and the squared size came with it: z·z̄ = |z|².
4. **i is new.** No constructive real squares to −1 (`mul_self_ne_neg_one`). The proof is a picture: a square's
   bracket always holds a point at or above 0 (the lower end times itself); if the square were −1 it would also hold
   −1 at every step, so its width would stay at least 1, but every bracket narrows. One global argument, any
   ordered field.
5. **Inverses.** A bracket whose lower end is above 0 at some step has a reciprocal bracket, its ends flipped from that
   step on (`recipOfPos`); it narrows because 1/a − 1/b = (b − a)/(ab) and ab stays above the square of that first
   lower end. The number times its reciprocal holds 1 at every step, so they multiply to 1 (`mul_recipOfPos`). A
   constructive real is apart from 0 when some bracket for it has a step lying wholly above or below 0 (`Apart`), and
   then it has an inverse (`exists_mul_eq_one_of_apart`). A complex number with |z|² apart from 0 has the inverse
   z̄/|z|² (`ConstructiveComplex.exists_mul_eq_one`). This is the constructive field property (Bishop's Heyting
   field): an inverse needs a witness of being apart from 0, not just "not equal to 0".
6. **Why these pairs: the quarter turn.** On any commutative ring, `turnStretch` sends a + bi to [[a, −b], [b, a]],
   turns sums into sums and products into products, sends i to the quarter turn J, and is one to one. Every 2×2 map
   that commutes with J is one of these (`eq_turnStretch_of_commutes`), read off two places of A·J = J·A. So the
   complex numbers are exactly the maps of the plane that keep the quarter turn
   (`commutes_with_quarter_turn_iff_turn_stretch`). This is the geometric underpinning: the reals' own plane plus
   one quarter turn, nothing else.
7. **Halves.** 2·½ = 1 among constructive reals (`two_mul_half`), so an equation whose sides differ by twice a number
   forces it to 0, and 4x = 0 forces x = 0. Page 4.4.29.32 uses both to rule out the quaternion rung and to prove
   local tomography over the constructive reals.
8. **A miss caught by the checks.** A first draft stated "i is not a constructive real" here and "a real cell has no
   quarter turn" on page 4.4.29.32 with the same statement; the identical-statements check flagged it and the copy
   here was taken out (one proof per fact). The general fact, for brackets over any ordered field, stays here.

## What is proved

All of these reach only `propext` and, where the quotient is used, `Quot.sound`.

| Lean | Statement |
|---|---|
| `ConstructiveReal`, `ConstructiveComplex` | constructive reals on page 9.2.5.7's fractions, and complex numbers whose parts are them |
| `ComplexNumber.instCommutativeRing` (page 7.2.2) | complex numbers over any commutative ring are a commutative ring |
| `ComplexNumber.conjugate`, `ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm`, `ComplexNumber.conjugate_mul`, `ComplexNumber.conjugate_add`, `ComplexNumber.conjugate_conjugate` (page 7.2.2) | the mirror across the real line; z·z̄ = |z|² |
| `ComplexNumber.imaginaryUnit_mul_self_eq_neg_one`, `ConstructiveComplex.imaginaryUnit_mul_self_eq_neg_one` | i·i = −1 |
| `mul_self_ne_neg_one` | no constructive real squares to −1 (brackets over any ordered field) |
| `two_mul_half`, `eq_zero_of_sub_eq_two_mul`, `eq_zero_of_four_mul_eq_zero` | halves and quarters |
| `recipOfPos`, `mul_recipOfPos` | a positive bracket's reciprocal, and their product is 1 |
| `Apart`, `exists_mul_eq_one_of_apart` | every constructive real apart from 0 has an inverse |
| `apart_of_nonneg_sub`, `eq_zero_of_mul_eq_zero_of_apart`, `exists_prodL_mul_eq_one` | a number at least a fraction c > 0 is apart from 0; a factor apart from 0 divides out; so does a product of them |
| `mem_of_prodL_sub_eq_zero` | when z₁, z₂, … stand a known gap apart and (x − z₁)(x − z₂)⋯ = 0, x is one of them, and the proof says which |
| `ConstructiveComplex.exists_mul_eq_one` | every complex number whose squared size is apart from 0 has an inverse |
| `turnStretch`, `turnStretch_add`, `turnStretch_mul`, `turnStretch_one`, `turnStretch_imaginaryUnit`, `turnStretch_injective` | a + bi as the map [[a, −b], [b, a]], a one-to-one ring map |
| `quarterTurn_mul_self` | the quarter turn done twice is −1 |
| `turnStretch_commutes`, `eq_turnStretch_of_commutes`, `commutes_with_quarter_turn_iff_turn_stretch` | the maps that keep the quarter turn are exactly the complex numbers |

## Cleanups made on the way

- **One "bigger positive, smaller inverse" fact.** `inv_le_inv_of_le` (0 < p ≤ q gives q⁻¹ ≤ p⁻¹) lived on page
  9.2.5.4.17 although it needs nothing past an ordered field. It moved to the shared `OrderedFieldFacts`, with its
  name and statement, and the number pages that used it now cite it there; the reciprocal here uses it too.
- **One complex ring.** Complex numbers became a ring on page 7.2.2, where the record lives, so page 4.4.29.32's own
  complex record and its own record of two complex cells went: two complex cells are now complex numbers with complex
  parts.

## Assumptions

- Numbers are brackets of fractions (page 9.2.5.4), equal when they share a point at every step (page 9.2.5.4.3),
  glued by Lean's `Quotient` (page 9.2.5.4.53); the fractions are page 9.2.5.7's pairs of whole numbers.
- Apart from zero is the constructive notion: a step of some bracket lies wholly above or below 0. A number that is
  only "not equal to 0" may not have an inverse that can be built, and none is claimed for it.
- Nothing is checked only numerically; `figures.py` draws the picture (floating point, for the picture only).

## Known vs new

Known: complex numbers as pairs of reals (Hamilton, 1837) and as the real 2×2 matrices commuting with a complex
structure J (the standard matrix representation of ℂ); constructive reals and inverses of numbers apart from zero
(Bishop, Foundations of Constructive Analysis, 1967; Bridges and Richman, 1987); interval arithmetic's reciprocal. Ours:
the build on brackets of choice-free fractions in core Lean, with no Mathlib, no real-number type and no choice, and
its use on page 4.4.29.32 to rule out the other rungs over the constructive reals. A reframing, not new math.

## Next steps

- Division as an operation (a reciprocal defined on the quotient, carrying its witness of being apart from 0), and
  the order on constructive reals as its own page, so that sizes, distances and the unit circle of complex numbers
  can be stated with plain `≤` between numbers.
- Page 4.4.29.32.1's `ReadingsFromCore.commutes_with_J` proves the same fact as `eq_turnStretch_of_commutes` here on
  its own 2×2 record; moving it onto page 7.1.2's shared record would leave one proof.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/complex-from-constructive-reals.png`](figures/complex-from-constructive-reals.png)
