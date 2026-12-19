# When do histories stop adding? (Nov 28, 2026)

**Tree [4.4.2.3-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: tests whether the operation's order-averaging
(`../4_4_2_1__adding/` P5) says when histories stop adding (decoherence). Builds on `../4_4_2_1__adding/`, `../4_4_2_2__born/` and `../4_4_2_8__sign/`.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/dc1_records.png`](figures/dc1_records.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Order-averaging alone doesn't decide it. Records do. Histories stop adding when each leaves a record in its surroundings. Two
histories then interfere only in proportion to how much their records overlap. The overlap of many records multiplies, which is
the operation at k = −1. Full decoherence, overlap 0, is the operation's −1/k point. That is the same point that erases in the arrow of time.**

1. **The record's overlap sets the interference (D1).** Two paths whose records overlap by g give odds |a|² + |b|² + 2 Re(a b̄ ḡ).
   With no record (g = 1) amplitudes add; with a perfect record (g = 0) odds add, which is the operation at k = 0.
2. **Records compose by the operation, and full decoherence is −1/k (D2).** If record j loses a share x_j of the overlap, the total
   overlap is (1 − x₁)(1 − x₂)… = 1 + k·(x₁ ∘ x₂ ∘ …) at k = −1. Overlap 0 is A = 1 = −1/k. One perfect record (x = 1, a step onto
   −1/k) erases the interference by itself, and no later step brings it back, since (−1/k) ∘ y = −1/k.
3. **Many weak records decay like the master equation with a real exponent (D3).** N records of strength 0.5/√N give
   cos(ε)ᴺ → e^{−Nε²/2}, built step by step by the operation at k = −1. That is 1 + kA = e^{−Γt}: decoherence runs on the side of the
   equation that decays rather than turns, approaching −1/k without reaching it in finite time.
4. **This is exactly when order-averaging stops cancelling (D4).** Both flips happen and the order isn't known. With no record of
   the order, AB and BA cancel completely (P5's averaging; odds 0). With the order recorded, the odds are 1/2, the plain average of
   the two orders. In between, odds = (1 − g)/2.
5. **It holds for whole histories (D5).** 8 steps on two axes, 256 histories, each step leaving a record with overlap g: the
   interference share of the odds of ending back in |0⟩ goes −0.373 (g = 1), −0.122 (g = 0.5), 0 (g = 0). Summed over every outcome
   the cross terms cancel at any g, so records move odds between outcomes but leave the total unchanged.

**What still comes from outside:** what makes a record form and how strongly (the coupling to the surroundings, which sets each
x_j and the rate Γ), and which basis gets recorded. The operation composes records; it doesn't say when the world writes one. G and stable
matter are still outside too.

![dc1](figures/dc1_records.png)

*dc1. A: both flips happen with the order unknown; the odds fall from 1/2 (order recorded) to 0 (no record, the two orders cancel).
B: records composing by the operation at k = −1; weak ones (blue) creep toward −1/k = 1, while one perfect record (orange) lands on it and
stays. C: 256 two-axis histories; the interference share of the odds fades as each step's record sharpens and is gone at g = 0.*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Interference weighted by the overlap of environment records; decoherence | known | Zeh 1970; Zurek 1981, 2003; Joos & Zeh 1985 |
| Consistent / decoherent histories (odds add when the cross terms vanish) | known | Griffiths 1984; Gell-Mann & Hartle 1990 |
| Overlaps of independent records multiply; many weak ones give exponential decay | known (standard) | as above |
| Reading the record overlap as the operation at k = −1, with full decoherence at −1/k and its irreversibility as the same erasing as the arrow | **new here** (a reading; not lit-checked) | tested here |
| Decoherence as the decaying (real-exponent) side of 1 + kA = exp(−kEt/ħ) | **new here**, suggestive only; Γ is not derived from E here | D3 |

## Does it open a lead?

**Yes, a modest one.** It gives the −1/k point a fifth job: the place where interference is erased for good, by the same absorbing
property that gives the arrow of time. It also answers "when do histories add?" in the operation's own terms: while the composed record
hasn't reached −1/k. What it doesn't give is when or how strongly records form, so it doesn't derive decoherence rates. The natural
next test is whether records can only form in the arrow's direction (stable matter, energy bounded below, from `../4_4_2_8__sign/`), which
would tie decoherence's arrow to time's arrow.

Not unification. G still enters from outside.
