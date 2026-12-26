# Constructive reals: equal brackets glued into one number (Dec 17, 2026)

**Tree [9.2.5.4.53-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_53__BracketConstructiveReals.lean`

## What this is

Constructive reals: brackets that are equal (≈) glued into one number, so numbers are a commutative ring with plain `=`, and complex
numbers whose parts are numbers come for free from the library's one complex record. This is the groundwork for
rungs 8 to 10 of the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)),
which need complex numbers on paths. Choice of Dec 17, 2026: glue equal brackets first, the option that is
better in the long run. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_53__BracketConstructiveReals.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_53__BracketConstructiveReals.lean),
core Lean only, no `sorry`, no real-number type.

**The name.** The goal (Dec 17, 2026) is constructive reals, even while the numbers are only computable. They were "glued numbers" when they were built, "composable reals" for an afternoon and computable
reals for a day, since every definition here computes (fraction bounds to any step, `#eval`). Constructive needs every
definition and proof about these numbers to be free of `Classical.choice`, checked on every build
([docs/CHOICE-FREE.md](../../../../../docs/CHOICE-FREE.md)). On Dec 18, 2026 the page reached that: the type takes its
fractions from any ordered field, `BracketConstructiveReal α`, and every definition and proof on the page, the ring
instance included, reaches only `propext` and `Quot.sound`. Built on the choice-free fractions of page
[9.2.5.7](../../9_2_5_7__fractions/README.md) nothing reaches choice; on core Lean's `Rat`
(`BracketConstructiveReal Rat`) only core's own fraction arithmetic still does. Page [9.2.5.4.54](../9_2_5_4_54__complex-from-constructive-reals/README.md) names the choice-free ones `ConstructiveReal` and builds the complex numbers on them, and the usage example here now uses those fractions. The type was renamed the same day.
The Lean type is `BracketConstructiveReal` (tactic `bracket_constructive_real_ring`; was `BracketComputableReal`),
with `Bracket` in front so it never reads as Alex Meiburg's ComputableReal package (`Computableℝ`), the same quotient
built on Mathlib's real numbers, which the no-reals check forbids, so it is credited, not used. Coq's CoRN is the main
constructive library outside Lean.

## The picture

![Two builds of e, the series and compound interest, close in with different brackets that share a point at every step; glued, they are one number](figures/constructive-reals.png)

A number is a run of shrinking brackets of fractions (page [9.2.5.4](../README.md)). The same number can be built
many ways: e from its series and e from compound interest have different brackets at every step, but the brackets
always overlap, so the two builds are equal (≈, page [9.2.5.4.3](../9_2_5_4_3__equality/README.md)). Gluing takes
the whole class of equal builds as one object. Then "equal" is plain `=`: rewriting works, and every structure the
library already has for a commutative ring, the complex record of page [7.2.2](../../../../7__pure-math/7_2_2__complex-analysis/README.md)
among them, works over numbers without carrying equality proofs by hand.

## What is proved

| Lean | Statement | Moves |
|---|---|---|
| `BracketConstructiveReal α` | the quotient of brackets of α by ≈ (α any ordered field; `Rat` for fractions) | Lean's `Quotient` |
| `sound`, `exact`, `mk_eq_mk_iff` | same constructive real exactly when the brackets are equal | — |
| `+`, `-`, `*` on constructive reals | sums, negatives and products of classes | the congruences `add_congr`, `neg_congr`, `mul_congr` of page 9.2.5.4.3 |
| `add_comm`, `add_assoc`, `add_zero`, `mul_comm`, `mul_assoc`, `mul_one`, `left_distrib`, `zero_mul`, `neg_add_cancel` | the ring laws with `=` | each is the bracket law of page 9.2.5.4.3 glued, or `bracket_ring` |
| `instance : Lean.Grind.CommRing (BracketConstructiveReal α)` | constructive reals are a commutative ring in core Lean's sense | — |
| `BracketConstructiveComplex α` | `ComplexNumber (BracketConstructiveReal α)`: complex numbers whose parts are numbers | the shared record of page 7.2.2 |
| `Coe Bracket BracketConstructiveReal` | a bracket read as its constructive real, `(x : BracketConstructiveReal Rat)` | — |
| usage example | i · i = −1 for them, as a setting of page 7.2.2's `ComplexNumber.mul_imaginaryUnit_imaginaryUnit_eq_wall` | — |

## Cleanups made on the way

Project rule (Dec 17, 2026): refactor as soon as a chance is noticed, and take every chance to centralize.

- **One tactic for identities of numbers.** `bracket_ring` lived on the Γ page (9.2.5.4.34) and a second copy with
  scalings, `bracket_ring_scaled`, on the Stirling page (9.2.5.4.42). Both are now one `bracket_ring` (scalings
  included) on the equality page 9.2.5.4.3, where every piece it uses already lives, together with
  `equal_of_points` and `holds_chain`. The eight ring laws of page 9.2.5.4.3 are now each `by bracket_ring`
  instead of a hand-walked point; `sub_congr` moved there from page 9.2.5.4.42.
- **One complex record.** Page [9.2.5.4.8](../9_2_5_4_8__i/README.md) had its own pair of fractions `Pt` with its
  own sum and product, the same as page 7.2.2's `Cx` at fractions. `Pt` is now `Cx Rat`; its sums and products are
  `Cx.add` and `Cx.mul`, its i is `Cx.I`, and i · i = −1 is page 7.2.2's new `I_mul_I` (any commutative ring), set
  at fractions. Theorem names and statements on page 9.2.5.4.8 keep their meaning. Since Dec 26, 2026 the record is
  `CircleOp.ComplexNumber`, its i is `imaginaryUnit`, and the last fact is `mul_imaginaryUnit_imaginaryUnit_eq_wall`.
- **One way to state equality (moving under way, Dec 17, 2026).** Older number pages state their identities with
  ≈; they are moving to plain `=` between constructive reals one page at a time, keeping theorem names, with the proofs
  still showing the brackets equal and `BracketConstructiveReal.sound` gluing them. Pages
  [9.2.5.4.4](../9_2_5_4_4__series-product/README.md) (exp (a + b) = exp a · exp b),
  [9.2.5.4.5](../9_2_5_4_5__sin/README.md) (cos² + sin² = 1) and [9.2.5.4.6](../9_2_5_4_6__log/README.md)
  (log 1 = 0, log (1/y) = −log y) are moved; pages not yet moved read these back as ≈ with `BracketConstructiveReal.exact`.
  To make this possible the page builds right after the equality page 9.2.5.4.3.

## Assumptions

- Numbers are brackets of fractions as on page 9.2.5.4; equality is page 9.2.5.4.3's shared point at every step.
- Lean's built-in `Quotient` (a core type former, with its soundness principle `Quot.sound`, one of Lean's
  standard axioms that CI already allows). No real-number type and no Mathlib.
- Nothing is checked only numerically; `figures.py` draws the picture (floating point, for the picture only).

## Known vs new

Known math: the real numbers as a quotient of Cauchy sequences or of nested intervals (Cantor, Méray, 1872;
Mathlib's `Real` is such a quotient, a field by `Real.instField`), and the complex numbers as pairs (Hamilton, 1837).
What is ours: the same quotient on brackets of fractions in core Lean, kept free of any real-number type, so the
library's generic complex record and `grind` work over numbers. A reframing, not new math.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/constructive-reals.png`](figures/constructive-reals.png)
