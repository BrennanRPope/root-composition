# More quantum in the one equation: levels, interference, and Hawking heat as entanglement (Nov 28, 2026)

**Tree [4.4.2.5-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: a round asking how much more quantum physics the one equation gives.
Follows `../` (1 + k·A = exp(−k·E·t/ħ)) and `../4_4_2_8__sign/`.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **7 of 7 pass** (seconds; numpy, scipy, sympy).
Numbers in [`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/qt1_more_quantum.png`](figures/qt1_more_quantum.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Three hallmarks of quantum mechanics come out of the same equation, each with the point −1/k at its centre:**

1. **Quantised levels: the helix has to close (Q1 to Q3).** Wound round a ring, the helix fits only whole turns, so momentum
   comes in steps of ħ/R and the energies are 0, ½, 2, 4½… (grid agrees to 8 × 10⁻⁴). In the oscillator the loop phase must be
   2π(n + ½), giving E = (n + ½)ħω (grid agrees to 4 × 10⁻⁴). On a horizon the Euclidean loop allows only rates n × 2πk_BT/ħ.
2. **Interference: helices add (Q4, Q7).** Composing one after another multiplies lifts, so the size stays 1. Taking either path
   adds them, and |L₁ + L₂|² swings from 0 to 4. A double slit gives fringes every λL/d (10.05 against 10). Measured from −1/k,
   the operation is multiplying and superposition is plain adding (Q7), so both use −1/k as their origin. **Correction (Nov 28, `../4_4_2_1__adding/`):**
   the adding is inside the axioms after all: the lift 1 + k·a is "nothing happens" plus "the step happens", so composing steps is
   already a sum over histories.
3. **Hawking heat as entanglement (Q5, Q6).** Across a horizon the far side is half a turn round −1/k (Q6: half the loop sends
   every point to its mirror across the horizon). Each pair of modes has amplitude equal to the half-loop lift e^{−nEβ/2}. Hide
   the far side and the near side is left exactly thermal, at Hawking's temperature: the weights are e^{−nE/k_BT} (difference
   3 × 10⁻¹⁷), and the entanglement entropy equals the thermal entropy to 12 digits. Amplitude is half a turn; probability, its
   square, is a full turn.

![qt1](figures/qt1_more_quantum.png)

*qt1. A: a helix wound round a ring; a whole number of turns closes (green), anything else leaves a seam (orange). B: two helices
one after the other keep size 1 (magenta), added as alternatives they beat between 0 and 4 (blue). C: the double slit made by
adding two paths. D: across a horizon, half-loop amplitudes (magenta) square to probabilities (blue) that sit exactly on the
Boltzmann curve (green).*

## The checks

| Check | What it tests | Result |
|---|---|---|
| Q1 | ring: helix closes only for p = nħ/R; levels vs grid | pass, 8 × 10⁻⁴ |
| Q2 | oscillator: loop phase 2π(n + ½) gives E = n + ½ | pass, 4 × 10⁻⁴ |
| Q3 | horizon loop allows rates n × 2πk_BT/ħ = n × κ/c | pass |
| Q4 | sequence: \|L₁L₂\| = 1; alternatives: \|L₁ + L₂\|² = 2 + 2cos(ΔE t); double-slit spacing | pass, 0.5% |
| Q5 | half-loop pair amplitudes → near side exactly thermal; entanglement entropy = thermal entropy | pass, 10⁻¹⁶ |
| Q6 | half a Euclidean loop maps Z → −Z, the mirror across the horizon | pass (symbolic) |
| Q7 | measured from −1/k: law = multiplying, superposition = adding | pass (symbolic) |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Levels from a wave closing on itself; the ½ from turning points | known | Bohr–Sommerfeld 1913–16; de Broglie 1924; Maslov |
| Euclidean loop allows only frequencies 2πnk_BT/ħ | known | Matsubara 1955 |
| Interference from adding amplitudes | known | standard quantum mechanics |
| Horizon pair state, far side traced out → thermal at Hawking/Unruh T | known | Unruh 1976; Israel 1976 (thermofield double) |
| Half a Euclidean turn maps one side of a horizon to the other | known | Bisognano–Wichmann 1975 |
| Reading all three through the one equation with −1/k as the shared centre: closing the helix, adding from −1/k, and the far side as half a turn round −1/k | **new here** (a reading) | tested here; not lit-checked beyond the pieces above |

Every result here is known quantum physics, reproduced from the one equation. What is new here is that they all read off the same
picture: the helix round the axis −1/k.

## Does it open a lead?

**Yes, one** (now followed up in `../4_4_2_1__adding/`, which found the adding is inside the operation's lift). This page first said the operation gives the multiplying (things in sequence) but not the adding (alternatives). Q7 shows both are natural once you measure from −1/k. A concrete next test: whether a law-native rule fixes
when to add and when to multiply, for instance whether the two-axis helix from `../../../../3__quantum/3_2__spin-i-tie/3_2_19__helix-two-axes/` (where order
matters) forces amplitudes to add. If it does, superposition would come from the axioms too; if not, it stays an outside rule like G.

Not unification. G still enters from outside.
