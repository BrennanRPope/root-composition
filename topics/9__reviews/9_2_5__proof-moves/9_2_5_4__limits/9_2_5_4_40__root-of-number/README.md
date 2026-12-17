# The root of a number, and Γ(1/2) = √π (Dec 14, 2026)

**Tree [9.2.5.4.40-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_40__RootOfNumber.lean`

## What this is

The q-th root of any number X ≥ 0, not only of a fraction, and with it Γ(1/2) = √π (Brennan, Dec 14, 2026: "I could
have sworn we had a square root"; "Build it"). Page [9.2.5.4.24](../9_2_5_4_24__fraction-powers/README.md) had roots of
fractions only, so [9.2.5.4.39](../9_2_5_4_39__gamma-half-square/README.md) stated Γ(1/2)² = π as a square. No new
moves. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_40__RootOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_40__RootOfNumber.lean), core Lean only, no `sorry`.

## The picture

![The roots of π's two bracket ends close in on √π](figures/root-of-number.png)

- **Root each end.** A number is a shrinking bracket of fractions. At step k, take page 24's halving root of the
  bracket's lower end (raised to 0 if it is below) and of its upper end. The lower root's square is at most X, the
  upper root's square is above X.
- **The roots close in because the squares do.** For 0 ≤ l ≤ h, (h − l)^q ≤ h^q − l^q: the gap between two powers is
  at least the power of the gap. The two ends' q-th powers close in on X, so the ends themselves close in.
- **Γ(1/2) = √π.** Γ(1/2) is twice an area of a curve at or above 0, so Γ(1/2) ≥ 0. Its square is π (page 39), and
  √π is the only number ≥ 0 whose square is π.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The root | `rootOfNumber Q X` | the q-th root of X ≥ 0 (q = Q + 1); Q = 1 is √X |
| Its power | `rootOfNumber_pow` | (X^(1/q))^q ≈ X |
| Only one | `equal_rootOfNumber_of_pow` | x ≥ 0 with x^q ≈ X gives x ≈ X^(1/q) |
| On fractions | `rootOfNumber_ofRat` | on a fraction it is page 24's `rootNum` |
| The gap | `pow_sub_le_sub_pow` | (x − y)^q ≤ x^q − y^q for 0 ≤ y ≤ x |
| Γ(1/2) ≥ 0 | `gamma_half_nonneg`, `toInfinity_nonneg` | an area to infinity of areas ≥ 0 is ≥ 0 |
| Γ(1/2) = √π | `gamma_half_equal_sqrt_pi` | Γ(1/2) ≈ `rootOfNumber 1 pi` |

The figure's printout follows √π's bracket and checks it against Γ(1/2) numerically
([`figures_output.txt`](figures_output.txt)).

## What is still open

`rootNum` (page 24) is now the fraction setting of `rootOfNumber`; page 24's fraction powers could be rebuilt on it.
The log and t^s still take fraction bases only (page 30); `rootOfNumber` gives roots of numbers, not general powers.

## Assumptions

- X ≥ 0 (every upper end of X is at or above 0). Q is any whole number; q = Q + 1 ≥ 1.
- Γ(1/2): built on page 21 as 2 · ∫₀^∞ e^(−u²) du; π is Machin's bracket (page 9.2.5.4.7).
- Nothing is checked only numerically; the figure uses stand-in brackets for π and is an illustration.

## Known vs new

- **Known:** q-th roots of nonnegative reals by nested intervals; (x − y)^q ≤ x^q − y^q; Γ(1/2) = √π. Mathlib:
  `Real.sqrt`, `NNReal.rpow`, `Real.Gamma_one_half_eq`.
- **Reframed (ours):** the root of a number built from fraction roots of its two bracket ends, in core Lean, so
  Γ(1/2) = √π holds with no real-number type. Not new math.

## Files

- [`Lean_9_2_5_4_40__RootOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_40__RootOfNumber.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/root-of-number.png`](figures/root-of-number.png); its printout is
  [`figures_output.txt`](figures_output.txt).
