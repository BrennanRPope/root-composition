# e and t to the power of a number (Dec 14, 2026)

**Tree [9.2.5.4.30-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_30__PowerOfNumber.lean`

## What this is

e to any number, and t^s = e^(s·log t) for any number s and any fraction t > 0, not only fractions s. Step 1 of
the plan of Dec 14, 2026: build t^s for every number s, not just fractions, as e^(s·log t), so Γ's integral takes
any s. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_30__PowerOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_30__PowerOfNumber.lean),
core Lean only, no `sorry`.

## The picture

exp's series has every coefficient 1, so the build that gave cos and sin of a number
([9.2.5.4.10](../9_2_5_4_10__cos-of-a-number/README.md)) gives e to a number with no new work: at each step, take
the series at a fraction inside the number's bracket and widen it by how far the series can move across the bracket.
Then t^s is e^(s·log t), with log t from [9.2.5.4.6](../9_2_5_4_6__log/README.md). The two rules a power needs come
straight from e's: t^0 = 1, and t^(s + r) = t^s·t^r because e^(x + y) = e^x·e^y.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| e to a number | `expOfNumber`, `expOfNumber_holds` | exp's partial sums at fractions inside X's bracket sit inside e^X's bracket |
| Same as before at fractions | `expOfNumber_ofRat_equal` | e^(t as a number) = exp t |
| Equal numbers | `expOfNumber_congr` | X = Y gives e^X = e^Y |
| e^(X + Y) = e^X · e^Y | `expOfNumber_add_equal_mul` | the series product, for numbers |
| t to a number | `powOfNumber` | t^S = e^(S · log t), t a fraction above 0 |
| t^0 = 1 | `powOfNumber_zero_equal_one` | |
| t^(S + R) = t^S · t^R | `powOfNumber_add_equal_mul` | for any two numbers |
| The area under tᵖ·e^(Xt) from 0 to 1 | `areaUnderPowerTimesExp` | exp's series with its k-th term weighed by 1/(p + k + 1), for any number X |
| Its rule | `area_under_rate_of_power_times_exponential_equal_rise` | X·Aₚ + p·Aₚ₋₁ = e^X − 0ᵖ, already exact between partial sums; nothing is divided by X |

## Assumptions

- t is a fraction above 0; the exponent S is any number (a bracket of fractions).
- Open, the next step: e^(log t) = t, which ties t^s to t itself (t^1 = t) and to the fraction powers of
  [9.2.5.4.24](../9_2_5_4_24__fraction-powers/README.md). Then Γ's integral for any s.

## Known vs new

- **Known:** exp extends from the rationals to the reals by continuity; t^s = e^(s·log t) is the textbook definition
  of a real power, with t^(s + r) = t^s·t^r. Mathlib: `Real.exp`, `Real.exp_add`, `Real.rpow_def_of_pos`,
  `Real.rpow_add`, `Real.rpow_zero`.
- **Reframed (ours):** on brackets of fractions in core Lean, reusing cos's build for a number. Not new math.

## Files

- [`Lean_9_2_5_4_30__PowerOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_30__PowerOfNumber.lean): the theorems.
- [`Lean_9_2_5_4_30__AreasUnderExp.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_30__AreasUnderExp.lean): the areas under tᵖ·e^(Xt) (Dec 27, 2026).
