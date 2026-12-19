# Can the operation's dials fix the entropy per area, and so G? (Nov 28, 2026)

**Tree [4.4.9-X](../../../../docs/TREE.md)** · **forced fit** · dead end, kept · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_7__einstein/`, where the chain supplied three of Jacobson's
inputs but not η, the entropy per unit area, which sets G = 1/(4η). A new dial may be added if it
earns its place. So: can any of the seven dials (k, t, s, d, q, r, p) fix η? If none can, what would a new dial need to be,
and does it earn its place?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **8 of 8 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) gd1 to gd3. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**No dial fixes η, because η is a number per unit area and every one of the seven dials is a pure number with no length in
it. A new dial would have to be a length, the chain's step size. That step fixes G only by being set to match G, so it doesn't
earn its place yet as a dial; it's a unit the operation needs, the way c sets speed.** The k dial does do one real thing: counting
fields makes entropy = area/4G come out automatically, whatever the step is.

1. **Units (F1).** With ħ = c = 1 every quantity is a power of one length. η goes as 1/length². The dials act on the chain's
   dimensionless steps (speeds over c, phases, entropies), so no setting of them carries a length. Change the unit of length
   and η changes while every dial stays put.
2. **What k gives (F2–F4).** Reading the Rényi order as n = 1 − k at k = 0, each field's horizon entropy comes out as
   A/(48π·cutoff²). The same fields induce gravity (Sakharov 1967): G = 12π·cutoff²/N for N fields. Put together, entropy =
   area/4G holds exactly for any N and any cutoff (ratio 1). So species counting applies and fixes the ratio, but not the level.
   (For fields with a curvature coupling the entropy needs a known contact term; it is taken from the literature, not derived.)
3. **The other dials (F1, F8).** p is already fixed at the area law (bridges D7). t, s, q and r are pure numbers; r is a ratio
   of two lengths, never a length itself. d is the one dial that can carry units, read as a curvature. Its real value is the
   cosmological constant, and using it for η gives G about 10¹²² times too big.
4. **A new step-length dial (F5).** It is not one of the seven in disguise: it's the only quantity that changes when you change
   units. Set it to match G and it lands at ℓ = ℓ_Planck·√(N/12π), from 0.16 to 16 Planck lengths for 1 to 10,000 fields.
   One number in, one number out, so G itself is fitted, not predicted.
5. **Does it tie anything else? (F6, F7)**
   - **Species scale:** more fields means a longer step, which is Dvali's species bound (2007). A real tie, but known.
   - **Light:** a chain with a step makes higher-energy light very slightly slower. For the gamma-ray burst GRB 090510 that's
     about 10⁻¹⁸ s against a bound of about 1 s: allowed, and untestable for now.
   - **Empty-space energy:** the same step predicts it at 9/N in Planck units, about 10¹²² times what's seen. That's the
     cosmological constant problem. Jacobson's route leaves Λ as a free constant, which avoids the clash but means no tie either.

## Does it open a lead?

Not a strong one. A step length is needed (the operation has c and the phase's i, but no length), and it would sit at the species
scale. But a dial earns its place by predicting something it wasn't set to, and the only clean new prediction, light delay,
is 18 orders of magnitude below what can be measured. The one bold prediction, empty-space energy, fails unless Λ is left free.
What would change this: a reason inside the axioms for the number of states per step (for example a fixed count per cell), which
would turn η·ℓ² into a predicted pure number. That's the open question, and it's honest to say nothing here answers it.

## Pictures

![Dials](figures/gd1_dials.png)

*Figure 1. Each dial against η. Orange: k gives the per-field number and makes entropy = area/4G automatic, but not the cutoff.
Red: no length, so it can't fix η. Magenta: the new step-length dial.*

![Species](figures/gd2_species.png)

*Figure 2. Horizon entropy (coloured) and area/4G from the same fields (dashed) lie on top of each other for 1 and 100 fields.
Slide the cutoff and both move together, so the ratio is fixed but G's value is still free.*

![Step dial](figures/gd3_step_dial.png)

*Figure 3. a: fit to G, the step length grows with the number of fields (the species scale). b: what that one fitted step then
says, as log₁₀(prediction / measurement): G is fitted (0), light delay is 10⁻¹⁸ of the bound (untestable), empty-space energy is 10¹²² too big.*

## Checks

| # | Check | Result |
|---|---|---|
| F1 | all seven dials are pure numbers; η ∝ 1/length² changes with units, dials don't | pass |
| F2 | k (n = 1 − k at k = 0) gives each field's entropy A/(48π ε²) | pass |
| F3 | the same fields induce G = 12π ε²/N | pass |
| F4 | entropy / (area/4G) = 1 for any N and cutoff | pass |
| F5 | a step dial fixes G only by fitting: ℓ = ℓ_P √(N/12π) | pass |
| F6 | light delay for GRB 090510 ≈ 5 × 10⁻¹⁹ s vs ~1 s bound | pass |
| F7 | empty-space energy 9/N Planck units, ~10¹²² too big | pass |
| F8 | d read as curvature, at its real value, gives G ~10¹²² too big | pass |

## Forced fit

- **Tuned:** A new step-length dial ℓ for the chain, set so that the entropy per area η gives G = 1/(4η). It lands at ℓ = ℓ_Planck·√(N/12π), from 0.16 to 16 Planck lengths for 1 to 10,000 fields.
- **Against:** The measured value of Newton's G. One number in, one number out, so G itself is fitted, not predicted.
- **Where it broke:** The same fitted step predicts empty-space energy at 9/N in Planck units, about 10¹²² times what is seen. Its one clean new prediction, a light delay of about 10⁻¹⁸ s for GRB 090510 against a bound of about 1 s, is untestable for now.

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Induced gravity: fields generate 1/G ∝ N/cutoff² | known | Sakharov 1967; Visser 2002 review |
| Entanglement entropy = area/4G_induced, ratio 1 | known | Susskind–Uglum 1994; Jacobson 1994 |
| Replica cone heat kernel, contact terms | known | Callan–Wilczek 1994; Solodukhin 2011 review |
| Species bound ℓ ∝ ℓ_P √N | known | Dvali 2007 |
| Light-delay bound from GRB 090510 | known | Abdo et al. (Fermi) 2009 |
| Vacuum energy ~10¹²⁰ too big; Λ free in Jacobson's route | known | Weinberg 1989; Jacobson 1995 |
| The repo's own finding that G sets the units, so ratios are G-free | already in the repo | `../../4_3__newton-g/` |
| Reading the replica order as the k dial (n = 1 − k) | the bridges study's reading | `../../4_5_1__bridges-study/` |
| A step-length dial for the chain, at the species scale | **new here, tested: doesn't earn its place yet** | tally U20 |

Not a unification. The step length was checked against the seven: it is none of them.
