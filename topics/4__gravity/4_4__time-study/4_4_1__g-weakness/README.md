# Where could gravity's weakness come from? Two routes (Nov 28, 2026)

**Tree [4.4.1-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: how can G be derived? This page takes two routes: the strong coupling's chain and its −1/k wall (W), and the quantum helix reading of G (H). Builds on
`../4_4_9__g-dial/` (no dial fixes G: G carries a length), `../4_4_2__one-equation/` (the −1/k point, the Wick/Hawking loop, βM = 2S) and
`../4_4_18__winding-twist/` (area step 4 ln 2 Planck areas).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) gw1 to gw3. Hashes: [`SHA256SUMS`](SHA256SUMS).
Colour key: **blue = law check, green = known physics, magenta = our reading, orange = still from outside.**

## The result first

**G's value in metres and kilograms can't be derived by any theory, because it sets the unit of length. What can be derived is how
weak gravity is next to matter: α_G = G m_p²/(ħc) = 5.9 × 10⁻³⁹, the proton mass over the Planck mass squared. Both routes reach
that number, and they fit together. The wall route explains why it is so tiny; the helix route says what it is, in quantum terms.**

1. **The strong coupling is a chain of law steps (W1).** Read each step down in scale as q = α_before/α_after − 1. Two steps compose
   as q₁ ∘₁ q₂ = q₁ + q₂ + q₁q₂, exactly (symbolic), and across quark thresholds. That one-loop running is a circle-op flow was
   already in `../../4_3__newton-g/`; here it's the strong force.
2. **The chain falls to −1/k (W2).** Run down from the Planck mass (α_s ≈ 0.019 there), the chain's total q reaches −1 at 142 MeV.
   That is where the strong force becomes strong (Λ_QCD at one loop).
3. **The e-fold budget (W3).** Planck to proton is 44.0 e-folds. The chain to the wall is 45.9; the proton sits 1.9 e-folds above
   the wall (m_p/Λ ≈ 6.6 with the one-loop Λ).
4. **Why it's tiny (W4).** The wall's distance is about 2π/(b·α), so a modest number (0.019) gives an exponential gap. 10% more
   coupling at Planck makes the proton 28 times heavier, gravity 780 times less weak. Known physics (dimensional transmutation;
   Wilczek's "mass without mass").
5. **The helix reading (H1, H2).** α_G is the proton helix's turn per Planck tick, squared: 7.7 × 10⁻²⁰ rad per tick. And the black
   hole whose Hawking loop lasts exactly one proton helix turn weighs 1/(4α_G) = 4.2 × 10³⁷ protons (7 × 10¹⁰ kg).
6. **G as quantum area (H3, H4).** Winding a hole's own helix once round its Wick loop gives phase 2S for every Kerr–Newman hole
   (energy M − 2ΩJ − ΦQ; Smarr, known), so horizon area per radian is 2ħG/c³ everywhere. With winding-twist's area step,
   G = c³ΔA/(4 ln 2 · ħ): G is "area per quantum step". This is a reading; ΔA is only known in Planck areas.
7. **Joined (H5, an identity).** α_G = (m_p/Λ)² × e^(−2 × wall distance) = 43 × e^(−91.8). The helix gives the square, the wall
   gives the exponent.

**Still from outside:** the strong coupling at one scale (0.118 at the Z), the quark masses, m_p/Λ (a bound-state number from lattice
QCD), and the Planck length as the unit. So G's weakness is traded for one coupling, not derived from nothing.

## Does it open a lead?

**Yes, a narrow one, and it's worth stating exactly.** The routes turn "why is G so small?" into "why is the strong coupling 0.019 at
the Planck scale?", one pure number. A pure number is the kind of thing the operation's dials could fix, which G itself never was
(`../4_4_9__g-dial/`). Nothing here fixes it yet. The helix route alone does not open a lead: it rewrites G in quantum units, which is
known (Planck units, Bekenstein–Hawking), though the picture of two helix clocks is a clean way to see it.

Caveats: one-loop running throughout; the one-loop wall is scheme-dependent (the 4-loop Λ is about 0.34 GeV, putting the proton
about 1 e-fold above it); the wall marks where the chain stops describing the force, not a physical place.

## Pictures

![gw1](figures/gw1_wall.png)

*gw1. a: the strong coupling as a chain of law steps (blue) falls to −1/k (orange) 45.9 e-folds below Planck; the proton (magenta)
sits 1.9 above. b: proton mass over Planck mass against the coupling at Planck; the measured point sits on the curve.*

![gw2](figures/gw2_helix.png)

*gw2. a: Planck tick, proton helix turn, and the Hawking loop of the hole that matches it, on one log time axis. b: area per radian
of the hole's helix phase is 2ħG/c³ for six holes with and without spin and charge.*

![gw3](figures/gw3_scorecard.png)

*gw3. What the operation supplies (blue), what is known physics (green), our readings (magenta), and what still comes from outside (orange).*

## Checks

| # | Check | Result |
|---|---|---|
| W1 | coupling's scale steps compose by a ∘₁ b, exactly | pass |
| W2 | chain from Planck reaches q = −1 at Λ = 142.5 MeV (matches closed form) | pass |
| W3 | 44.0 = 45.9 to the wall − 1.9 wall to proton | pass |
| W4 | α_s(M_Pl) ≈ 0.019 gives 7.7 × 10⁻²⁰; +10% gives ×28 | pass |
| W5 | outside inputs listed: α_s at one scale, quark masses, m_p/Λ | pass |
| H1 | α_G = (m_p c² t_P/ħ)² | pass |
| H2 | hole with Hawking loop = one proton turn weighs 1/(4α_G) protons | pass |
| H3 | phase 2S, area per radian 2ħG/c³, six Kerr–Newman holes | pass |
| H4 | G = c³ΔA/(4 ln 2 · ħ) with winding-twist's step | pass |
| H5 | α_G = (m_p/Λ)² e^(−2 × wall distance) (identity) | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| G sets the unit; only α_G is a real number to derive | known | Planck 1899; Dirac's large numbers |
| Proton mass from where the strong coupling turns strong | known | Gross–Wilczek–Politzer 1973; Wilczek 1999–2001 |
| One-loop running composes as the circle op | already in the repo | `../../4_3__newton-g/` |
| The strong-force wall read as the operation's −1/k | **our reading, checked here** | this page, W2 |
| βM = 2S, Smarr's formula | known | Gibbons–Hawking 1977; Smarr 1973 |
| α_G as the proton helix's turn per Planck tick | **the helix reading, a restatement** | this page, H1 |
| G as area per quantum step | **reading of the winding-twist result** | `../4_4_18__winding-twist/`, H4 |
| Fixing α_s at Planck from the axioms | **open, the lead** | — |

Not a unification.
