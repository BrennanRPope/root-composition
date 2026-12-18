# Half the square: the bell's area grows like half a square (Dec 14, 2026)

**Tree [9.2.5.4.37-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_37__HalfSquare.lean`

## What this is

Step 3 of 5 toward Γ(1/2)² = π (Brennan's ask, Dec 14, 2026: "Start Γ(1/2)² = π"). A(x) is the area under the
bell e^(−t²) from 0 to x. Proved here: the area under A(x)·e^(−x²) from 0 to R is A(R)²/2 (half the square), and
each row along the ray y = x·s has area e^(−x²)·A(x). Both come from a new candidate move, yield area of rising
falling equal by antiderivative. Builds on [9.2.5.4.36](../9_2_5_4_36__area-by-substitution/README.md). Status:
working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_37__HalfSquare.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_37__HalfSquare.lean), core Lean only, no `sorry`.

## The picture

![The square of side A(R) cut along its diagonal; one row along the ray y = x·s](figures/half-square.png)

- **Half the square.** Put A(x) on both sides of a square. Walking x from 0 to R, the strip at x has width
  "rise of A" (about e^(−x²)·dx) and height A(x), so the strips fill the lower half of the square, under the
  diagonal. The mirror fills the upper half. So the strips add up to A(R)²/2.
- **Rows.** Along the ray y = x·s, as s goes from 0 to 1, y runs from 0 to x with dy = x·ds. So the area under
  x·e^(−x²(1 + s²)) for s from 0 to 1 is e^(−x²) times the bell's area from 0 to x.
- **One move does both.** If a rule Φ climbs on every short piece [x, y] by at least (y − x)·rising(x)·falling(y)
  and at most (y − x)·rising(y)·falling(x), then every lower box sum telescopes below Φ(b) − Φ(a) and every upper
  box sum above it, so the area is exactly Φ(b) − Φ(a). For the half square Φ = A²/2; for a row Φ(s) = e^(−x²)·A(x s).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The move | `yield_area_equal_by_antiderivative_of_rising_falling` (candidate) | area under rising × falling ≈ Φ(b) − Φ(a) when Φ's rises sit between the corner boxes |
| The bell | `bellOn`, `bellArea` | e^(−t²) on [A, X] as a rising-falling curve; A(X) its area from 0 |
| A(0) = 0 | `bellArea_zero` | the area over a single point |
| Rise of A | `bellArea_rise` | (v − u)·e^(−v²) ≤ A(v) − A(u) ≤ (v − u)·e^(−u²) |
| Half the square | `area_under_bell_area_times_bell_equal_half_square` | area under A(x)·e^(−x²) on [0, R] ≈ A(R)²/2 |
| Rows | `row_area_equal_bell_times_bell_area` | area under x·e^(−x²(1 + s²)) on s ∈ [0, 1] ≈ e^(−x²)·A(x) |
| Larger and smaller of two (parked on pages [9.2.5.4.25](../9_2_5_4_25__negative-powers/README.md), [9.2.5.4.26](../9_2_5_4_26__box-areas/README.md) and [9.2.5.4.34](../9_2_5_4_34__gamma-step-of-number/README.md), cited here since Dec 18, 2026; `max_eq_right` and `lt_min` stay here) | `OrderedFieldFacts.le_max_left`, `le_max_right`, `max_le`, `max_eq_left`, `min_le_left`, `min_le_right` | a ≤ max(a, b), b ≤ max(a, b), and max(a, b) ≤ c when a, b ≤ c; max(a, b) = a when b ≤ a; min(a, b) ≤ a and ≤ b. Picture: the corner boxes' heights are the curves' lower cuts clipped at 0, max(lo, 0), so every box stands on the axis and its top is never below the curve's cut |

The figure's printout checks both numerically ([`figures_output.txt`](figures_output.txt)).

## What is still open

Step 4: swap the order once. Adding the rows over x from 0 to R gives the half square, A(R)²/2; adding the same
rectangle the other way, columns over s, gives for each s the area under x·e^(−x²(1 + s²)), which is
(1 − e^(−R²(1 + s²)))/(2(1 + s²)). Its area over s is π/8 less a tail that shrinks with R. Step 5 lets R grow:
A(R)² → π/4, and Γ(1/2) = 2·A(∞), so Γ(1/2)² = π.

The move is the rising-falling version of yield area equal by antiderivative
([9.2.5.4.14](../9_2_5_4_14__integral/README.md)); a candidate to merge as a named setting at the next review.

## Assumptions

- The move: R is a rising-falling curve on [a, b] (rising and falling parts, both nonnegative); Φ is given on
  [a, b] with the two rise bounds on every piece.
- The bell: 0 ≤ u ≤ v; e^(−t²) falls on [0, ∞) (from e^(−x) falling in x ≥ 0).
- Nothing is checked only numerically; the figure is an illustration.

## Known vs new

- **Known:** the fundamental theorem of calculus for Darboux integrals; ∫₀^R A·A′ = A(R)²/2; the substitution
  y = x·s. These are the first steps of the classical proof of ∫e^(−x²) = √π/2 that substitutes y = x·s in
  the double integral instead of using polar coordinates. Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
  `integral_gaussian`.
- **Reframed (ours):** proved on brackets of fractions in core Lean, with box sums and telescopes, no derivative and
  no real-number type. Not new math.

## Files

- [`Lean_9_2_5_4_37__HalfSquare.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_37__HalfSquare.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/half-square.png`](figures/half-square.png); its printout is
  [`figures_output.txt`](figures_output.txt).
