# Letting the dial roll, from the axioms itself

**Tree [4.4.2.11-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

> **Update (CMB test):** adding Planck's CMB rules out the horizon-sized dial (+112 in chi-squared vs Λ at c = 1). The rolling dial survives with a smaller edge. See [../4_4_2_10__cmb-test](../4_4_2_10__cmb-test/README.md).

![rd1](figures/rd1_rolling_dial.png)

**Result.** Sized by the universe's future horizon, the operation's own tie (Λ = 3/L²) is holographic dark energy with its constant fixed at c = 1, and supernovae + DESI BAO, left free, pick c = 0.99. It beats a cosmological constant by 3.4 in chi-squared. That c = 1 is also exactly the horizon's temperature × entropy spread over its volume, the entropic value.

## Does it open a lead?

Yes, a modest one. The size of the dial is not fitted, and the data land on it. It is not yet a discovery:

- Holographic dark energy is known (Cohen, Kaplan and Nelson 1999; Li 2004), and entropy-driven expansion is known (Easson, Frampton and Smoot 2010; Padmanabhan 2012). The new part is the operation's tie landing on c = 1.
- It has not been tested against the CMB. That test is the one most likely to kill it.
- The plain rolling dial fits slightly better, by 1.5 in chi-squared.

## The two ways to roll (picture, panels A and B)

| | rolling dial (law's exponential) | horizon-sized dial (law's tie, c = 1) |
|---|---|---|
| what is derived | the shape of the potential | the size and the constant |
| what is fitted | slope λ = 0.818 (0.612 to 0.974) | only matter, 0.272 |
| w0, wa | −0.90, −0.15 | −0.91, **+0.38** |
| chi-squared (Λ: 1416.14) | 1411.30 | 1412.77 |

They bend w in opposite directions as you look back in time. Euclid-class errors (wa to 0.07–0.2) can tell them apart. A rolling dial can never push w below −1, so data showing a crossing would rule that version out.

## What it does not fix

Rolling does not untie curvature. The dial's energy falls only 11–26% since z = 10, so the literal tie still gives Ω_k ≈ −0.66, against a measured value near 0.

## Readings, checked

- **Entropy (H6):** ρ = T·S/V for the horizon, with T = 1/(2πL) and S = πL²/G, gives exactly 3/(8πG L²), the c = 1 density.
- **Light speed (H7):** in conformal time (each tick stretched by the size of the universe), light moves at exactly c, and distant clocks look slowed by 1 + z. This is standard, and supernova light curves show the slowing. It describes the expansion; it adds no new physics by itself.
- **Size choice (H2):** the slice radius gives w = −1/3 and the Hubble radius gives w = 0. Neither accelerates, so only the future horizon works.

## Files

- `checks.py`: 13/13 pass (`checks_output.txt`, `results.json`). Uses `../../../../5__fields/5_5_2__dial-potential/quintessence.py`.
- `figures.py` → `figures/rd1_rolling_dial.png`.

Sources: Li arXiv:hep-th/0403127; Cohen–Kaplan–Nelson arXiv:hep-th/9803132; Hsu arXiv:hep-th/0403052; Easson–Frampton–Smoot arXiv:1002.4278; Padmanabhan arXiv:1206.4916; DESI DR2 arXiv:2503.14738; Euclid forecasts arXiv:1505.02165.

This is not a unification, and nothing here is checked against the CMB.
