# Chebyshev's real zeros, seen from the circle (Dec 8, 2026)

**Tree [7.2.12-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.2 Analysis and probability · names: [collisions](../../../docs/NAMING-COLLISIONS.md) · builds on [7.2.6](../7_2_6__dynamical-systems/README.md) (Chebyshev is zⁿ through Joukowski) and [0.1.1](../../0__trunk/0_1_1__axioms/README.md) (the lift: slopes multiply)

**What this is.** Chebyshev's polynomials seen from the operation: compose a turn with itself n times and look from the side.
The page asks whether the number of real zeros can be read off that view, and answers it: all of them are real, and the circle
shows where they are.

Lean: [`Lean_7_2_12__ChebyshevView.lean`](Lean_7_2_12__ChebyshevView.lean) (18 theorems, built against Mathlib in CI,
no `sorry`, standard axioms only). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**9 of 9 pass**. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

**In the core library (Dec 22, 2026).** [Lean_7_2_12__ChebyshevFromTheCircle.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_12__ChebyshevFromTheCircle.lean) proves the page's results without Mathlib, without real numbers
and without choice, and widens two of them.

- **Composition:** T_m(T_n(u)) = T_nm(u) over any commutative ring. Turn an arrow on the circle n times and read its shadow,
  then turn that n-fold turn m times.
- **Real zeros and levels:** every solution of T_n(x) = c with −1 ≤ c ≤ 1 is real and lies between −1 and 1, looked for among
  all complex numbers. Walk along the arrows T₀(x), T₁(x), T₂(x), …: each step turns them the same way, by the imaginary part of x
  times a sum of squares that starts at 1. Meeting a level in the band would need the turning to undo itself.
- **Where it holds:** any commutative ring with a notion of "not negative": every ordered field, and the constructive reals,
  where a sign can't always be decided.

![The arrows wind one way](figures/4-the-arrows-wind-one-way.png)

[Lean_7_2_12__ZerosOnTheCircle.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_12__ZerosOnTheCircle.lean) lists the zeros from the circle: T_n(cos X) = cos(n·X) for every constructive real X, so T_n is zero at
cos((2j + 1)π/(2n)) for every j.

**Exactly n zeros (Dec 27, 2026).** [Lean_7_2_12__ZerosCounted.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_2_12__ZerosCounted.lean) counts them.

- **The n listed zeros are n different numbers:** the cosine falls all the way from 0 to π, so each is below the last, by at least
  27/(64n³) (`zeros_on_circle_fall_in_order`).
- **There are no others:** dividing out the n zeros leaves T_n(x) = 2ⁿ⁻¹·∏(x − zⱼ), and a number x with T_n(x) = 0 is one of the zⱼ. The
  proof finds which one (`every_zero_is_listed_on_circle`).

Two general steps have files of their own: dividing a zero out of any polynomial
([Lean_9_2_5_1__DividingOutAPoint.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__DividingOutAPoint.lean)) and which factor of a product is 0
([Lean_9_2_5_4_54__ApartFromZero.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_54__ApartFromZero.lean)).

This is what `roots_count` says in the Mathlib file, for the constructive reals. The
square root of a complex number and the side view (z + 1/z)/2 of every x are no longer needed for the result.

## The result first

**Every zero of Chebyshev's Tₙ is real and strictly between −1 and 1, and the reason is one picture: a zero is the
shadow of a point z with z²ⁿ = −1, every such point lies on the unit circle, and shadows of circle points are real.**
The same picture proves Tₘ ∘ Tₙ = Tₘₙ (because (zⁿ)ᵐ = zᵐⁿ) and says when Tₙ(x) = c has only real solutions (exactly
when the level c is inside [−1, 1], where zⁿ lands on the circle).

All of this is classical (Chebyshev 1854); what is ours is the route through the operation and the Lean proofs.

## The view: compose, then look from the side

At dial k = 1 the element a has slope z = 1 + a (the slope m of 0.7, written z here because it will turn complex), and composing a with itself n times has slope zⁿ (`slope_iter`).
Look at z from the side, x = (z + z⁻¹)/2. Then Tₙ is "compose n times", seen from the side:

> Tₙ((z + z⁻¹)/2) = (zⁿ + z⁻ⁿ)/2  (`T_eval_half`; in the operation's own terms, `T_eval_operation`)

On the unit circle z⁻¹ is z's mirror image, so the side view is just the shadow: x = Re z, which is cos θ when
z = e^{iθ}. That is the familiar Tₙ(cos θ) = cos(nθ), read as a picture.

## Real zeros: they live on the circle

![The 10 points with z¹⁰ = −1 on the circle, and their 5 shadows, the zeros of T₅](figures/1-zeros-from-the-circle.png)

*Top: the 10 points with z¹⁰ = −1 sit on the unit circle. Drop each one straight down; mirror pairs land on the same
spot, so 10 points give 5 shadows. Bottom: the shadows are exactly where T₅ crosses zero.*

The proof, step by step (`roots_real_inside`):

1. Any number x, real or complex, is a side view x = (z + z⁻¹)/2 of some z ≠ 0 (`exists_side_view`: solve
   z² − 2xz + 1 = 0).
2. If Tₙ(x) = 0, the bridge gives zⁿ + z⁻ⁿ = 0, so z²ⁿ = −1 (`pow_eq_neg_one_of_root`).
3. Then |z|²ⁿ = 1, so |z| = 1: z is on the circle (`norm_eq_one_of_pow_eq_neg_one`).
4. On the circle the side view is the shadow, so x = Re z is real and −1 ≤ x ≤ 1 (`side_view_eq_re`). It can't be ±1,
   because then z = ±1 and z²ⁿ = 1, not −1.

No cosines and no counting are needed for "all real". How many and where comes from the same picture: the 2n points
with z²ⁿ = −1 are e^{iπ(2j+1)/(2n)}, mirror pairs share a shadow, so there are n zeros, at cos((2j+1)π/(2n)). In Lean
the count and places are Mathlib's `roots_T_real` (Yuval Filmus, 2025), used here as is (`roots_count`: n roots, each
once). The number-system recipe ([0.4.4.1](../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md))
picks the complex numbers for this step, since the moves are turns whose square can be −1; the shadow brings the answer
back to the real line.

## Composing is turning

![z, z³ and z⁶ on the circle with their shadows](figures/2-composing-is-turning.png)

*Composing z with itself three times triples its angle; twice more doubles it. From the side, x goes to T₃(x), then
to T₂(T₃(x)) = T₆(x).*

Tₘ ∘ Tₙ = Tₘₙ holds at every side-view point because (zⁿ)ᵐ = zᵐⁿ (`T_comp_eval_half`). The points from z = 1, 2, 3, ...
are all different fractions, so the two polynomials agree at infinitely many fractions and are equal over ℚ
(`T_comp_rat`); from there the identity carries to every commutative ring (`T_comp`). So the composition rule is
proved on the fraction core, with no real numbers at all. Mathlib proves the same identity (`T_mul`) by induction;
this is the view's proof.

## Whether there are real solutions: the level picture

![T₄(x) = c with four real solutions inside the band and two outside; w on and off the circle](figures/3-levels-inside-and-outside.png)

*Left: T₄(x) = 0.6 has 4 real solutions; T₄(x) = 1.6 has only 2. Right: why. Solving Tₙ(x) = c means zⁿ = w with
w + 1/w = 2c. For −1 ≤ c ≤ 1, w is on the circle, so every z is too and every shadow is real. For |c| > 1, w is off
the circle and only real z give real shadows.*

`level_roots_real`: for −1 ≤ c ≤ 1, every solution of Tₙ(x) = c, among all complex numbers, is real and in [−1, 1].
The answer can be read off in one look: see where w lands. For |c| > 1 at most two
solutions are real (checked for n ≤ 12, not proved here; Mathlib's `one_lt_abs_eval_T_real` gives the reason on the
real line: outside [−1, 1], |Tₙ| > 1).

## Where it stops

- The zeros themselves are not fractions: every zero except 0 is irrational (Mathlib, `irrational_of_isRoot_T_real`).
  So the fraction core holds the composition rule exactly but cannot hold the zeros; it can only bracket them.
  Real zeros are a statement about the real-number limit.
- The picture works because Tₙ is a pure power seen from the side. A polynomial that isn't a power in disguise gets no
  such picture for free.
- Lee–Yang: the step "zeros on the circle, so real zeros of the shadow" is the same step that turns a Lee–Yang circle
  statement into real-rootedness (known for self-reciprocal polynomials). Nothing here touches the ℓp cutoff question.

## Assumptions

- **The core files** (`Lean_7_2_12__ZerosOnTheCircle.lean`, `Lean_7_2_12__ZerosCounted.lean`): constructive reals over an ordered
  field whose whole numbers are unbounded, with a whole number above every element (the fractions, for one), and n ≥ 1 for
  the count. The count and places of the zeros are proved there in core Lean, with no Mathlib and no choice.
- **The Mathlib file**, which the rest of this list is about: Lean against Mathlib v4.37.0-rc1 (not core Lean, unlike the main
  library): Mathlib's Chebyshev `T` and `C`, its real and complex numbers, and its `roots_T_real` for the count. No `sorry`; standard axioms only.
- The operation is a ∘ₖ b = a + b + k·ab, defined in the file; only `slope_iter` (composing n times is the n-th power
  of the slope) is used from it.
- Labels: `slope_circ`, `slope_iter` are **derived** (from the operation alone). The bridge, the composition rule
  and the real-zeros proofs are **partly derived**: proved in Lean through the operation's powers, but on Mathlib's
  real and complex numbers, not the fraction core (the composition rule alone is proved on fractions). The count and
  places of the zeros are **unproven** in this file, in the repo's sense: proved in Mathlib by cosines and a degree count,
  not through this view.
- "At most two real solutions for |c| > 1" is checked numerically only.
- No forced fit: nothing was tuned to a target.

## Known vs new

| claim | status | source |
|---|---|---|
| Tₙ(cos θ) = cos(nθ); Tₙ has n real zeros at cos((2j+1)π/(2n)) | known | Chebyshev (1854); Rivlin (1990) |
| Tₘ ∘ Tₙ = Tₘₙ | known | Rivlin (1990); Mathlib `T_mul` |
| Tₙ((z + z⁻¹)/2) = (zⁿ + z⁻ⁿ)/2 | known (not in Mathlib in this algebraic form) | Rivlin (1990); Mathlib has only the cos and cosh forms |
| zeros on the circle become real zeros of the side view | known | self-reciprocal polynomials, e.g. Lalín and Smyth (2013) |
| Tₙ as n-fold composition of the operation, seen from the side | reframing | ours, on 7.2.6 |
| composition proved on fractions through the view, then carried to all rings | reframing (the proof) | ours |
| `C_eval_add`: Cₙ(z + w) = zⁿ + wⁿ when zw = 1, any commutative ring | known identity, a Mathlib gap | ours as a Lean proof |

## Sources

- P. L. Chebyshev, "Théorie des mécanismes connus sous le nom de parallélogrammes", *Mém. Acad. Sci. Pétersb.* 7 (1854).
- T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley (1990).
- M. N. Lalín and C. J. Smyth, "Unimodularity of zeros of self-inversive polynomials", *Acta Math. Hungar.* (2013).
- Mathlib: `Mathlib/RingTheory/Polynomial/Chebyshev.lean` (`T_mul`, `C_comp_two_mul_X`) and
  `Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/RootsExtrema.lean` (`roots_T_real`, Y. Filmus, 2025).

## Files

- [`figure_winding.py`](figure_winding.py): picture 4, needs only Pillow.
- [`Lean_7_2_12__ChebyshevView.lean`](Lean_7_2_12__ChebyshevView.lean): the 18 theorems. Built in CI as the `ChebyshevView`
  library of [`lean-library-mathlib/`](../../../lean-library-mathlib/) and checked by its `Check.lean`.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the 9 checks (exact fractions and whole-number
  polynomials; numpy only to find roots).
- [`figures.py`](figures.py) → [`figures/`](figures/): the three pictures (our own drawings, matplotlib only).
