# B(a, b) as a number (Dec 17, 2026)

**Tree [9.2.5.4.48-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_48__BetaOfNumber.lean`

## What this is

Stage 6b of rung 6 on the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)):
B(a, b), the area under w^(a−1)(1 + w)^(−(a+b)) from 0 out to infinity, built as a number for every a and b each at
least some fraction above 0. It is built the way Γ(s) is ([9.2.5.4.33](../9_2_5_4_33__gamma-of-number/README.md)),
and the two now share one proof of the telescoping: page 9.2.5.4.33's `ShellBounds` takes two chains of shells, each
holding at most a constant times 1/(k + 1) − 1/(k + 2), and builds the area out to infinity. No new move. Stage 6c
will swap the order of a double area to get B(a, b) Γ(a + b) = Γ(a) Γ(b). Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_48__BetaOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_48__BetaOfNumber.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![w^(a−1)(1+w)^(−(a+b)) cut into halving shells near 0 and doubling shells far out, and the shell areas shrinking](figures/beta-of-number.png)

- **Two ends to tame** (left, a = b = 1/2, both axes on a log scale). Near 0 the height blows up like w^(a−1); far
  out it dies like w^(−b−1). The grey band is the first step, from 1/2 to 2. Each further step adds one shell at each
  end: [2^(−(k+2)), 2^(−(k+1))] near 0 and [2^(k+1), 2^(k+2)] far out.
- **Near 0 it is Γ's bound.** There (1 + w)^(−(a+b)) is at most 1, so the shell is no bigger than Γ's shell, and
  the same numbers bound it.
- **Far out the rings double.** Unit-wide pieces would not do when b < 1, because the height falls too slowly for
  them to add up. Doubling shells fix that: the box over [u, 2u] has corner (2u)^a · u⁻¹ · (u⁻¹)^(a+b), which is
  2^a · (u⁻¹)^b, a halving power like the one near 0. So each far shell is at most 2^K · 16/σ_b² times
  1/(k + 1) − 1/(k + 2), with K a whole number at or above a.
- **The shells shrink by a fixed factor** (right): near 0 the areas depend only on a and shrink like 2^(−a) per
  shell, far out only on b and shrink like 2^(−b). The proof needs less than that, only a telescoping bound.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The shape | `betaFalling`, `betaShape`, `betaPiece` | rising w^a times falling ((1 + w)⁻¹)^(a+b)/w on any [x, y] with 0 < x, so its area comes from boxes |
| A power taken back | `pow_mul_inv_pow` | u^A · (u⁻¹)^(A+B) = (u⁻¹)^B, the step that turns the far corner into a halving power |
| One far shell | `far_shell_le`, `far_numeric` | the shell [2^(k+1), 2^(k+2)] holds at most 2^K · 16/σ_b² · (1/(k+1) − 1/(k+2)) |
| One near shell | `near_shell_le` | the shell [2^(−(k+2)), 2^(−(k+1))] holds at most 32/σ_a² · (1/(k+1) − 1/(k+2)) |
| Shells to infinity (shared with Γ) | `ShellBounds`, `ShellBounds.outward` on page 9.2.5.4.33 | two telescoping chains of shells give the area out to infinity; Γ is `gammaShells`, B is `betaShells` |
| B(a, b) | `betaShells`, `betaOfNumber` | ∫₀^∞ w^(a−1)(1 + w)^(−(a+b)) dw as a bracket of fractions |

The figure's printout ([`figures_output.txt`](figures_output.txt)) checks the area against Γ(a)Γ(b)/Γ(a + b) for
seven pairs (a, b), by midpoint sums; this is what stage 6c will prove, not something proved here.

## Assumptions

- a and b are bracket numbers with a ≥ σ_a > 0 and b ≥ σ_b > 0 for fractions σ_a, σ_b; K is the whole number
  above a that page 9.2.5.4.33's `le_wholeAbove` gives. Powers are `powOfNumber` (exp of s · log); areas are the
  box-height squeezes of page 9.2.5.4.26.
- The constants 32/σ_a² and 2^K · 16/σ_b² are crude on purpose: the proof only needs the tails to settle, not a
  good rate. No real-number type.

## Known vs new

- **Known:** Euler's Beta integral in its w-form, B(a, b) = ∫₀^∞ w^(a−1)(1 + w)^(−(a+b)) dw (put x = w/(1 + w) to
  get the [0, 1] form). The convergence proof is the comparison test for improper integrals with a dyadic (shell)
  decomposition. Mathlib has `Complex.betaIntegral` on [0, 1]; we did not borrow it, since it brings real and
  complex numbers.
- **Reframed (ours):** the same area with numbers as brackets of fractions and areas as squeezes of box sums, in
  core Lean; and one shell builder shared by Γ and B, so the telescoping is proved once. Not new math.

## Files

- [`Lean_9_2_5_4_48__BetaOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_48__BetaOfNumber.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/beta-of-number.png`](figures/beta-of-number.png) (256 colours); its
  printout is [`figures_output.txt`](figures_output.txt).
