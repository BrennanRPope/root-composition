# Does the operation force amplitudes to add? (Nov 28, 2026)

**Tree [4.4.2.1-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean, not pushed.** Brennan, Nov 28, after `../4_4_2_5__quantum/` said the operation gives the multiplying
but not the adding: "That would be quite an insight if that were true"; he gave it the strongest go-ahead and added "Order does matter".
Builds on `../4_4_2_5__quantum/` (Q4, Q7), `../../../../3__quantum/3_2__spin-i-tie/3_2_9__interference-law/`, `../../../../3__quantum/3_2__spin-i-tie/3_2_20__matrix-operation/` and `helix-two-axes/`.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/ad1_law_adds.png`](figures/ad1_law_adds.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Yes, at the level of amplitudes the adding is already inside the axioms. Each lift is 1 + k·a, which reads "nothing happens" plus
"the step happens". Composing steps multiplies lifts, and multiplying them out is a sum over every history (which steps
happened), with a product along each one (P1). So the operation adds alternatives and multiplies along sequences at once. That
corrects `../4_4_2_5__quantum/`, which said the adding came from outside.**

1. **The operation is a sum over histories (P1).** (1 + ka₁)(1 + ka₂)(1 + ka₃)(1 + ka₄) is the sum over all 16 subsets of steps;
   a ∘ b ∘ c is the sum over the 7 non-empty ones.
2. **With k = i the histories interfere (P2).** For 14 small real-time steps, the 16,384 histories' sizes add to 15.2 but their sum
   has size 1.37: they cancel. As the steps shrink this is the Dyson series, Σ(−iEt)ⁿ/n! = e^{−iEt}.
3. **On two axes order matters, and that adds more interference (P3).** With kicks alternating between two axes, histories with
   the same number of kicks now differ in which axes and in what order, and they cancel each other by up to 100%. On one axis they
   are all identical and never cancel. So "order does matter" is exactly where the extra quantum cancelling comes from.
4. **It comes out quantum, not something else (P4).** Adding at the amplitude level and then squaring (the full turn of `../4_4_2_5__quantum/` Q6)
   gives interference between pairs only, which is quantum mechanics' rule (Sorkin). The operation used directly on odds would give a
   three-path term k²abc, which experiments rule out (`spin-i-tie/interference-law`, `three-slit-cap`).
5. **When order isn't known, the two orders average to plain adding (P5).** (A∘B + B∘A)/2 = A + B + k·cos(angle), so exactly at 90°,
   where the two flips anticommute, the order-averaged law is plain addition (matches `matrix-operation` R3).

**What still comes from outside:** squaring to get odds (the Born rule), though `../4_4_2_5__quantum/` Q6 reads it as two half turns; and
when to add at all, which needs the histories to be ones nobody can tell apart (otherwise decoherence leaves plain odds, the operation at
k = 0, as in `interference-law` Q5).

![ad1](figures/ad1_law_adds.png)

*ad1. A: three steps give eight histories; each branch is "nothing happens" (grey, the 1) or "the step happens" (magenta, k·a), and
all eight are added. B: one axis in real time; the groups of histories by number of kicks alternate in phase and cancel. C: two
axes; histories with the same number of kicks but different axes and order cancel (orange), while on one axis they never do (green).*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Π(1 + xᵢ) = sum over subsets of products | known (elementary algebra) | standard |
| Real-time evolution as a sum over histories; the Dyson series | known | Dyson 1949; Feynman 1948 |
| Order of non-commuting kicks matters (time ordering) | known | Dyson 1949 |
| Quantum interference stops at pairs | known | Sorkin 1994; Sinha et al. 2010 |
| Reading the operation's own lift 1 + k·a as "nothing happens + the step happens", so the operation itself is the sum over histories, and the two-axis order as the source of extra cancelling | **new here** (a reading; not lit-checked beyond the pieces above) | tested here |

## Does it open a lead?

**Yes.** Superposition no longer has to be added to the operation from outside; it is there in the lift. Given the square rule (still an outside piece, below), interference is quantum's
pairs-only kind, not the all-orders kind ruled out by experiment. The two remaining outside pieces are the square (Born
rule) and when histories count as indistinguishable. The natural next test is the first: whether the half-turn reading of
`../4_4_2_5__quantum/` Q6 forces the square, rather than some other power, from the axioms alone.

Not unification. G still enters from outside.
