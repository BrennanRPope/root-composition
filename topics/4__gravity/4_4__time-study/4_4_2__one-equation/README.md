# One equation for the four jobs of the −1/k point (Nov 28, 2026)

**Tree [4.4.2-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Question (Nov 28): is there one equation that ties all of these different ideas together? The hunches for its shape: c in it, i in it, quantities from
quantum mechanics, something that shows the axis of the helix, and, more tentatively, mass or energy too. Builds on `../4_4_4__tilt/` (arrow A9, speed limit S2), `../wick/` (W1 to W8), `../wick/hawking/` (H1 to H5) and
`../wick/signature/`.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** (about 2 seconds; numpy, sympy).
Numbers in [`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) oe1, oe2. Hashes:
[`SHA256SUMS`](SHA256SUMS). Colour key: **green = known, blue = check, magenta = our chain or reading, orange = limit / from outside.**

## The result first

**One equation does tie all four jobs. It is the operation's own lift written as an exponential:**

> **1 + k·A = exp(−k·E·t / ħ),   with k = e^{iθ}**

![eq1](4_4_2_9__summary/figures/eq1_one_equation.png)

$$1 + k\,A \;=\; \exp\!\left(-\,\frac{k\,E\,t}{\hbar}\right),\qquad k = e^{i\theta}$$

*eq1. The same equation in mathematical type. What A is, and how it matches the T-matrix of S = 1 + iT, is set out in
[`summary/`](4_4_2_9__summary/README.md#what-a-is).*

**New to the equation? Start with the step-by-step [explainer](4_4_2_9__summary/EXPLAINER.md).**

A is a chain of law steps composed with a ∘ₖ b = a + b + k·ab. The point −1/k is where the left side is zero, and zero is the one
value an exponential never takes. Each job is that zero seen from a different direction:

1. **Arrow (O3).** A chain of ordinary steps never reaches −1/k (1000 states stay 1000 after 2000 steps). One step exactly onto
   it sends all 1000 to one state, and nothing undoes it.
2. **Speed limit (O4).** For speeds the lift is the Doppler factor √((1 − v/c)/(1 + v/c)) = e^{−η}. Adding speeds multiplies
   lifts. The lift is zero only at v = c. Approaching −1/k is the limit; landing on it is the one-way step.
3. **Wick switch (O5).** θ = 90° (k = i) is real time: the lift circles −1/k at fixed size, the quantum phase. θ = 0 is imaginary
   time: it falls straight in. Turning k by i with t turned by −i changes nothing.
4. **Hawking temperature (O6, O7).** Near any horizon the same lift is the light-ray coordinate x − ct = ρ e^{−κt/c}. In real time
   it falls to the horizon, which is the light cone, so −1/k again. Wick-turned it circles the horizon, and the circle is smooth
   only if one loop takes ħβ = 2πc/κ. With κ = c⁴/(4GM) that gives **T = ħc³/(8πGMk_B)**, 6.17 × 10⁻⁸ K for a solar mass.

**The hunches, checked one by one (none forced in):**

- **i: yes, naturally.** It is k at θ = 90°, the setting where the chain is a helix.
- **c: yes, naturally**, but in the readings rather than as a new symbol: as v/c in the speed lift, as x − ct at a horizon, and
  through E = mc² below.
- **ħ: yes, naturally.** It turns energy × time into a turn of the helix.
- **The axis of the helix: yes, and it is −1/k itself (O2).** At k = i the chain stays exactly 1/|k| from −1/k for all time, so
  the chain is a helix wound round a straight line, and that line is the absorbing point carried along in time. An earlier
  picture, in which that line is the centre of the helix, is exactly this: the axis is straight time, the turns are the
  quantum phase.
- **Mass or energy: yes, in two places (O2, O8, O9).** E is the helix's turn rate; for a mass at rest E = mc², so one turn takes
  h/(mc²) (8.1 × 10⁻²¹ s for an electron). For a black hole, M also sets the loop length through κ. Winding the hole's own helix
  (rate Mc²/ħ) once round its own Euclidean loop gives a phase of exactly 2 × its entropy (O8). And any mode's helix wound once
  round the horizon has lift e^{−E/k_BT}, the Boltzmann factor; composing n loops and averaging gives Planck's spectrum (O9).
- **What still comes from outside (O3, O10):** the values of ħ, c and m (rescaling E and t together changes nothing, so the
  equation fixes shapes, not sizes); G, which is inside κ; and the sign of E (E ≥ 0), which is what picks the arrow's direction.
  The equation itself is unchanged by running E and t both backwards.

![oe1](figures/oe1_one_equation_four_jobs.png)

*oe1. A: real time (k = i). The chain (magenta) winds round a straight axis (green dashed), and the axis is the point −1/k; one
turn takes h/E. B: the Wick switch, the lift's path for θ = 90° (circles −1/k), 45° (spirals in) and 0° (falls straight in).
C: the speed lift falls to zero at v = c; adding 0.5c again and again (magenta dots) crowds up to c without reaching it. D: near a
horizon the Wick-turned lift circles the horizon; only the loop length 2πc/κ closes as a smooth disc (green), giving Hawking's T.*

![oe2](figures/oe2_map.png)

*oe2. The equation (centre), the four jobs it ties (top, all known physics), the helix and the place of mass/energy (bottom left),
and what it still takes from outside (bottom right, orange).*

## The checks

| Check | What it tests | Result |
|---|---|---|
| O1 | 1 + k(a∘b) = (1 + ka)(1 + kb); N-step chain → 1 + kA = exp(−kEt/ħ); k → 0 gives plain adding | pass (symbolic) |
| O2 | k = i: chain stays 1/\|k\| from −1/k (axis); one turn = h/(mc²) | pass, 2 × 10⁻¹⁶ |
| O3 | arrow: 2000 ordinary steps keep 1000/1000 states; one step onto −1/k leaves 1; (E, t) → (−E, −t) leaves the equation unchanged | pass |
| O4 | Doppler factor = e^{−η} = the lift; adding speeds multiplies lifts; E − pc = mc²e^{−η}; lift 0 only at c | pass (symbolic) |
| O5 | k → ik with t → −it leaves the lift unchanged; size e^{−x cos θ}, phase −x sin θ | pass |
| O6 | x − ct = ρ e^{−κt/c}; Wick-turned ρ e^{iκτ/c}; smooth only for period 2πc/κ | pass (symbolic; the cone ratio is a restatement) |
| O7 | κ = c⁴/(4GM), T = ħc³/(8πGMk_B); 6.17 × 10⁻⁸ K for a solar mass; Unruh at 1 g 4.0 × 10⁻²⁰ K | pass |
| O8 | (Mc²/ħ)(ħβ) = Mc²/(k_BT) = 2S_BH/k_B | pass (symbolic) |
| O9 | one horizon loop of a mode's helix: lift e^{−E/k_BT}; n loops multiply; average n = 1/(e^{E/k_BT} − 1) | pass, 3 × 10⁻¹⁶ |
| O10 | E → λE, t → t/λ changes nothing (scales from outside); κ contains G | pass |

## Already known vs new here

Quick literature check, Nov 28 (web search; see links).

| Item | Status | Who |
|---|---|---|
| x + y + kxy is the multiplicative formal group law; its logarithm is log(1 + kx)/k; the inverse has a pole at −1/k | known maths | formal group laws (Bochner 1946; Hazewinkel 1978); [Wikipedia](https://en.wikipedia.org/wiki/Formal_group_law), [arXiv 1907.06437](https://arxiv.org/abs/1907.06437) |
| exp never takes the value 0 | known maths | standard (Picard's little theorem) |
| Velocity addition = multiplying Doppler factors; c is the end point | known | Bondi k-calculus; Wilson 2006 |
| Real time ↔ imaginary time by t → −it | known | Wick 1954 |
| Rindler light-ray coordinate x − ct = ρe^{−κt/c}; Euclidean period 2π/κ ⇒ T = κ/2π | known | Unruh 1976; Gibbons–Hawking 1977; [review, gr-qc/0306103](https://arxiv.org/abs/gr-qc/0306103) |
| Periodic imaginary time = thermal state | known | KMS condition (Kubo 1957; Martin–Schwinger 1959); Bisognano–Wichmann 1975 |
| βM = 2S for a black hole | known | Gibbons–Hawking 1977 (Euclidean action) |
| A mass carries an internal clock at rate mc²/h | known | de Broglie 1924 |
| Reading all four jobs as the one zero of the operation's lift; the helix's axis as −1/k; the Boltzmann factor as one horizon loop of a mode's helix | **new here** (a reading in the operation's language) | search found no source that ties these four to one point of one law |

Plainly: every equation on this page is known. What is new here is the organisation: the four jobs, the helix and its axis, and where
mass and energy sit, all read off one equation built from the operation, with −1/k as the single point they share.

## Does it open a lead?

**Yes, a modest one, and it is about structure, not new numbers.** The equation gives no new prediction by itself; it re-derives
known results. What it does is say exactly what the operation supplies (the shapes: the helix, the axis, the zero, the loop) and what it
doesn't (the sizes ħ, c, m, the constant G, and the sign of E). That makes the open questions sharp. The two worth testing next:

1. **The sign of E.** The arrow's direction comes from E ≥ 0, not from the axioms. The horizon-inside study put the arrow in the
   sign of k. Checking whether those are the same fact (does k > 0 force E ≥ 0 in the chain, or the other way round?) would tie
   the arrow fully into the axioms.
2. **G.** κ is the one place an outside constant enters the horizon job. This is the same open item as `../4_4_9__g-dial/` and
   `newton-g/`.

Not unification. G comes in from outside, and nothing here goes beyond known semiclassical physics.

## Caveats

- One dimension of space at a time; no field theory and no curved-space quantum fields beyond the near-horizon form.
- O6's cone-ratio number is a restatement of the smoothness condition, not an independent test; the symbolic parts of O6 carry it.
- The c job and the Hawking job use the operation's lift in their own coordinates (Doppler factor, light-ray coordinate). That each is
  the same lift is checked (O4, O6), but choosing those coordinates is a reading.
