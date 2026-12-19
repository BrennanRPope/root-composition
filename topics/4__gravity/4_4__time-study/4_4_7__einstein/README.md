# Does the chain's entropy supply Jacobson's inputs to Einstein's equation? (Nov 28, 2026)

**Tree [4.4.7-S](../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_12__probability/`, which found that only "nothing is here"
removes the riding-along pieces. The rule behind that statement is Einstein's equation: matter sets those pieces. This is a lean
first round testing whether the chain's entropy supplies the inputs of Jacobson's 1995 route to it.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **8 of 8 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) jc1 to jc3. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Partly. The chain supplies three of Jacobson's inputs, and each of those is known physics read through the chain: the
temperature, the heat law, and entropy that adds up patch by patch. It doesn't supply the constant that sets Newton's G, so G
stays an input, as it was in the bridges study.** The bridges result "phase per loop = 2 × entropy" can't be the input either,
because it's an output of Einstein's equation. This is a real lead with a clear gap, not a derivation of gravity.

Jacobson's route: on every small horizon through every point, take entropy = η × area, temperature = Unruh's a/2π, and heat
in = T × entropy change. Then the riding-along pieces must equal matter, which is Einstein's equation with G = 1/(4η) and a free Λ.

| Jacobson's input | Does the chain give it? | How | Check |
|---|---|---|---|
| Unruh temperature T = a/2π | **yes** (known, read through the chain) | i turns boost steps (d = −1) into turn steps (d = +1); the turn chain closes after one full turn, and asking the horizon to be smooth then fixes T = a/2π | J1, J2 |
| Heat law δQ = T δS near equilibrium | **yes** (known) | the chain's real steps build the thermal state e^(−2πK); small changes then obey δS = δQ/T exactly to first order | J3 |
| Entropy linear in area | **yes** (known; the k reading is the bridges study's) | entropies of separate patches add only at k = 0, the point the quantum rounds already force | J4 |
| Area, not volume | **partly** (known) | neighbour-only steps give an area law: a block's entropy stops growing once the chain has a gap | J5 |
| The constant η = 1/4G | **no** | where the entropy stops depends on the cutoff, so the chain gives no number | J6 |
| Phase per loop = 2S as the input | **no, circular** | the 2 is the power in S ∝ M², true only for Einstein's black hole; Jacobson needs the step-by-step form δS = β δM (factor 1) | J7 |
| Heat flux from matter, T_ab | **no** (an input, as in Jacobson) | matter is put in by hand | J8 |
| Λ | **no** | a free constant in every version of the route | J8 |

**Where G stands.** It was assumed in the bridges study and it still is. Jacobson's route doesn't remove the assumption; it
moves it into η, the entropy per unit area, and the chain doesn't fix η (J6).

**Link to the last round.** Jacobson's final step (J8) says: if a tensor vanishes on every light direction, it's a multiple of
the metric. So his inputs force "riding-along pieces = matter". With no matter, they vanish (up to Λ). That is the vacuum
statement the probability round needed, now as the consequence of a rule, but only with Jacobson's inputs supplied.

## Pictures

![Scorecard](figures/jc1_scorecard.png)

*Figure 1. Each of Jacobson's inputs and whether the chain gives it: green = gives (known physics read through the chain),
orange = partly, red = no.*

![Closing](figures/jc2_closing.png)

*Figure 2. Where the 2π in Unruh's temperature comes from. a: in imaginary time the chain (d = +1) closes after one full turn,
64 steps back to the start. b: in real time the same chain (d = −1) creeps toward light speed and never returns. i flips one into the other.*

![Area law](figures/jc3_area_law.png)

*Figure 3. A neighbour-only chain of coupled oscillators: a block's entanglement entropy stops growing with its size (an area
law), but the value it stops at changes with the cutoff, so the chain doesn't fix η and therefore doesn't fix G.*

## Checks

| # | Check | Result |
|---|---|---|
| J1 | i flips boosts into turns; the turn chain closes after one full turn, the boost chain never does | pass |
| J2 | the closing gives T = a/2π: the detector's correlator repeats in imaginary time 2π/a (half period fails) | pass |
| J3 | real chain steps build e^(−2πK) (error 8e-8); δS − δQ/T shrinks like ε² | pass |
| J4 | patch entropies add only at k = 0 | pass |
| J5 | neighbour-only chain: block entropy saturates (area law) | pass |
| J6 | saturation value changes with the cutoff (0.999, 0.545, 0.156) | pass |
| J7 | M·β = 2S because S ∝ M²; any S ∝ Mⁿ gives n·S; the step form has factor 1 | pass |
| J8 | a tensor vanishing on all light directions is a multiple of g | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Einstein's equation from δQ = T δS on local horizons | known | Jacobson 1995 |
| Unruh temperature; smooth Euclidean horizon fixes 2π | known | Unruh 1976; Bisognano–Wichmann 1976; Gibbons–Hawking 1977 |
| First law of entanglement δS = δ⟨K⟩ | known | Blanco–Casini–Hung–Myers 2013 |
| Entanglement entropy follows area; area law for gapped chains | known | Bombelli et al. 1986; Srednicki 1993; Hastings 2007 |
| The area coefficient depends on the cutoff | known | Srednicki 1993; Jacobson 1994 on G's renormalization |
| M·β = 2S (Smarr) | known | Smarr 1973 |
| k = 0 is where horizon entropy adds | the bridges study's reading (B6, D1) | `../../4_5_1__bridges-study/` |
| The chain supplies Jacobson's temperature, heat law and additivity; the 2π is the turn chain closing | **our reading**, not lit-checked | tally U19 |

Not a unification. No new dial: d and k are two of the seven (k, d, p, t, r, q, s).

## What would close the gap

The chain would have to fix η, the entropy per unit area, without a cutoff put in by hand. One known idea is that η is set by
counting the chain's states per unit of area (as in loop quantum gravity's area spectrum, or induced gravity, Sakharov 1967).
A next round could test whether the operation's own dial values pin a number for η. That is a lead worth testing because it is
exactly the one red item that matters for G; it isn't a promise that it works.
