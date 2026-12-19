# Does the same chain give quantum phase? (Nov 28, 2026)

**Tree [4.4.13-S](../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study · also at 3.1

**Not proved in Lean.** Follows `../4_4_5__twist/` and `../4_4_3__shape/`. Can the chain bridge
right to quantum? Does the same rung-1 chain, with i in its steps, give a quantum particle's phase turning in time,
so that one chain carries both the wave's twist and quantum phase?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) qu1 to qu3. Hashes: [`SHA256SUMS`](SHA256SUMS).
Colour key: **green = known, blue = check, magenta = the chain or a reading, orange = drift.**

## The result first

**Yes. The same chain, with i in each step, turns exactly like a quantum phase, e^(−iEt). The same rate pattern that gives the
wave's twist also shifts the quantum phase, so one chain carries both through the same i.** This is quantum mechanics inside a
gravitational wave, a real bridge, but not quantum gravity and not a unification.

1. **Phase from the plain law.** Steps of −iE·dt composed on rung 1 give e^(−iET) (Q1). With a finite number of steps the helix
   spirals out a little: probability drifts from 1 by E²T²/(2N), which vanishes as the steps get fine (Q1). That links to the
   "probability ≠ 1" angle on the time map: the plain chain is exactly unitary only in the limit.
2. **Exact on the d = +1 setting.** The repo's two-dial law at k = 0, d = +1 (tangent addition, the setting for turns) keeps
   every step exactly on the circle and gives e^(−iET) exactly, even with 3 steps (Q2). That's the Cayley form used for exact
   unitary time steps (Crank–Nicolson). No new dial: d is one of the seven.
3. **i is the switch.** The same chain with a real step gives decay e^(−Eτ), the imaginary-time version (Q3, Wick rotation).
4. **The bridges helix is the two-step case.** Input i·v composed with itself gives real part 1 − v² and turns per loop
   2v/(1 − v²), exactly the bridges-study result (Q4).
5. **One rate pattern, two outputs.** Two quantum clocks a short way apart in a passing wave, each running the chain at its own
   winding rate, pick up a phase gap E·∫(N₁ − N₂)dt (Q5): the gravitational-wave phase shift atom interferometers aim to measure.
   The same pattern gives the twist B = i·E through the chain closing up (`../4_4_5__twist`).
6. **The same i.** A quarter turn of the chain's phase on d = +1 (tan π/8 composed with itself, then f) is exactly i, and a
   spin-2 pattern turned 45° is multiplied by exactly i (Q6). This shows the same i appearing in both places; it isn't a derivation.

![qu1](figures/qu1_phase_chain.png)

*qu1. A: twelve chain steps in the complex plane. Orange: the plain law spirals out (probability drifting). Blue: the d = +1
setting stays exactly on the circle and lands on e^(−iET) (green star). B: the plain law's drift shrinks as 1/N.*

![qu2](figures/qu2_switch.png)

*qu2. The same chain with i in the step turns (magenta); without i it decays (green).*

![qu3](figures/qu3_one_input.png)

*qu3. A: one rate pattern drives both the wave's twist and the quantum phase. B: the phase gap between two quantum clocks in a
passing wave, in millionths of a radian, growing and shrinking with the wave.*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Time evolution as composed short steps; path integrals | known | Feynman 1948; time-ordered products (Dyson 1949) |
| Cayley / Crank–Nicolson steps are exactly unitary | known | Cayley 1846; Crank–Nicolson 1947 |
| Wick rotation | known | Wick 1954 |
| Gravity in quantum phase; gravitational-wave phase in atom interferometers | known | Colella–Overhauser–Werner 1975; Dimopoulos–Graham–Hogan–Kasevich 2008 |
| One rung-1 chain carrying both the wave's twist and quantum phase through the same i; plain-law drift as the probability angle | **new here** (a reading; not lit-checked) | the chain reading, tested here |
