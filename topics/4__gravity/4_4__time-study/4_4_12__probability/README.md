# Does keeping probability at 1 supply "balanced for every observer"? (Nov 28, 2026)

**Tree [4.4.12-X](../../../../docs/TREE.md)** · dead end, kept · 4 Gravity, spacetime, time › 4.4 The time study · also at 3.3

**Not proved in Lean.** Follows `../4_4_3__shape/` and `../4_4_13__quantum/`. The
shape round needed one outside input, "balanced for every observer" (vacuum), to cut a wave's 6 curvature pieces to the 2
spin-2 ones. Does keeping probability at exactly 1, the quantum round's d = +1 setting, supply that input?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; sympy, numpy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) pb1 and pb2. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**No. Keeping probability at 1 doesn't supply it, because light can ride along with a gravitational wave while keeping
probability exactly 1.** The 4 riding-along pieces are matter moving at c. Only "nothing is here", Einstein's vacuum
statement, removes the last one, and that is an outside input, not something the chain gives.

1. **Keeping probability/energy conserved removes nothing (P1).** Conservation is automatic for every metric (contracted
   Bianchi identity), so it holds for all 4 riding-along pieces. 4 of 4 stay.
2. **Positive energy for every observer only bounds them (P0, P2).** An observer at velocity v sees energy
   a(1 − vz)² + b(vx² + vy²) + (1 − vz)(cx·vx + cy·vy). It stays non-negative exactly when a ≥ 0, b ≥ 0, c² ≤ 4ab.
   So c = 1.5 passes (minimum 0.001) and c = 2.5 fails (minimum −0.534), but none is forced to zero. 4 of 4 stay.
3. **"Moving at c, so massless" cuts to 1 (P3).** Massless scalar and light waves moving at c both give T = (energy)·kk,
   only the a piece, with b = c = 0. 1 of 4 stays: light riding along.
4. **That light keeps probability exactly 1 (P4).** A light mode stepped along with the wave stays at probability 1 to
   4.4 × 10⁻¹⁶ at every step while carrying energy. So probability = 1 can't tell "light is here" from "nothing is here".
5. **Nature agrees.** Gravitational waves and light do travel together: GW170817 arrived with its gamma-ray burst.

## Pictures

![Funnel](figures/pb1_funnel.png)

*Figure 1. How many riding-along pieces survive each test: 4 after keeping probability/energy, 4 after positive energy,
1 after "moving at c, so massless", 0 only after "nothing is here".*

![Observers](figures/pb2_observers.png)

*Figure 2. Energy seen by every observer for a spin-1 riding-along piece. Inside the bound (c² ≤ 4ab) every observer sees
energy ≥ 0, so positive energy allows it; outside, some observer sees negative energy.*

## Checks

| # | Check | Result |
|---|---|---|
| P0 | Energy seen by an observer at v, in terms of the riding-along pieces | pass |
| P1 | Conservation holds for all 4 automatically (removes 0) | pass |
| P2 | Positive energy bounds but doesn't remove (c = 1.5 min 0.001; c = 2.5 min −0.534) | pass |
| P3 | Massless scalar and light at c give T ∝ kk: only a, b = c = 0 | pass |
| P4 | Light riding along keeps probability 1 (max error 4.4e-16) | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Conservation is automatic (contracted Bianchi) | known | Bianchi 1902; Einstein–Hilbert 1915 |
| Energy conditions bound matter, don't remove it | known | Hawking–Ellis 1973 |
| Massless plane waves are null dust, T ∝ kk | known | textbook (null dust; Bonnor, Synge) |
| Vacuum = balanced for every observer | known | Baez–Bunn 2005 |
| GW and light travel together | known, observed | GW170817 (LIGO/Virgo, Fermi, 2017) |
| Probability = 1 through the chain as the balance input | **a reading, tested: it isn't the input** | tally U18 |

Not a unification. No new dial: d = +1 is one of the seven (k, d, p, t, r, q, s).
