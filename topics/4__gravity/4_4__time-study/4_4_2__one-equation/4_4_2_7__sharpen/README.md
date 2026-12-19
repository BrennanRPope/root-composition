# Sharpening the black-hole line test (Nov 28, 2026)

**Tree [4.4.2.7-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Of three next steps toward what unification would need, this is the easiest, taken
first: no new theory, just how clean a black-hole
ringdown must be to tell the chain's state counts apart. Builds on [`../../4_4_10__kerr-lines/`](../../4_4_10__kerr-lines/README.md) (the line
ladder for spinning holes) and [`../../4_4_11__ligo-check/`](../../4_4_11__ligo-check/README.md) (today's data allow every count).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy). Shared model:
[`model.py`](model.py). Numbers in [`results.json`](results.json). Picture: [`figures.py`](figures.py) →
[`figures/sh1_sharpen_line_test.png`](figures/sh1_sharpen_line_test.png). Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Today's best ringdown can't tell whether the black hole's main tone sits on one of the chain's lines: GW150914's spin is
known too loosely, so its tone's place on the ladder spans 1.5 to 4 line spacings. To tell, a single ringdown has to be about
15 to 40 times cleaner than GW150914's (ringdown SNR roughly 200 to 530): 15 times for 6 states per step, 38 times for 2.**
Next-generation detectors (Einstein Telescope, Cosmic Explorer) expect ringdowns above SNR 100 every year, so the larger counts
come within reach of their loudest events; 2 states per step sits at the edge. Rough scaling, illustrative only.

![sh1](figures/sh1_sharpen_line_test.png)

*sh1. A: where general relativity puts the main l = m = 2 tone on the chain's m = 2 line ladder, in line spacings, against the
hole's spin, one curve per count D. A count survives an event only if its curve sits on a whole number (grey lines) at the
measured spin. The grey band is GW150914's spin from its ringdown alone. B: the spread of that place on the ladder as every error
shrinks, for each count. The red dashed line is clean enough to tell on-line from off-line.*

## How it works

1. **The ladder (S1).** The chain's lines for a spinning hole sit at ω = n·T·ln D + 2Ω_H for the m = 2 wave (kerr-lines). For
   GW150914's remnant they start near 187 Hz and step about 11 Hz (D = 2); the GR tone is at 251 Hz.
2. **Spin alone decides (S2).** In general relativity the tone, the temperature T and the spin rate Ω_H all scale as 1/M, so
   where the tone sits on the ladder depends on spin only. This is the single-event test Foit and Kleban proposed in 2016.
3. **Today (S3).** With spin 0.63 ± 0.16 (Isi et al. 2019, ringdown only), the tone's place spans several lines for every count.
4. **How clean (S4).** Using GW150914's measured errors (tone from the ringdown, mass and spin from the full signal) and letting
   every error shrink by the same factor, the place on the ladder is pinned to ±0.125 spacing (2σ) at about ×15 (D = 6), ×19
   (D = 4), ×24 (D = 3) and ×38 (D = 2). The tone's own spread is the biggest error today.
5. **Cross-check (S5).** This is the same order as ligo-check's stacking route (about 20 times tighter to tell 2 from 3), found a
   different way.
6. **More events (S6).** A wrong count survives one clean event by luck 1 time in 4, and three events 1 time in 64.

## Does it open a lead?

**Yes, a slow but real one.** It turns the chain's count into a definite target for detectors that are being planned: one very
loud ringdown, or a few, could rule counts in or out, and the larger counts are easier. It can't move until those detectors run.

One caution that could close it: Coates, Völkel and Kokkotas (2022) argue the quantum line spectrum is washed out during and
after a merger, because the hole emits so fast. If they're right, no ringdown can show the lines at any loudness.

## Checks

| # | Check | Result |
|---|---|---|
| S1 | same ladder as kerr-lines: 251 Hz tone, lines from ~187 Hz, ~11 Hz apart (D = 2) | pass |
| S2 | GR's tone sits at a place on the ladder fixed by spin alone | pass |
| S3 | today GW150914's spin range covers 1.5 to 4 spacings | pass |
| S4 | telling on-line from off-line needs ×15 to ×40 cleaner (illustrative) | pass |
| S5 | same order as ligo-check's stacking estimate | pass |
| S6 | a wrong count survives by luck 1 in 4 per event, 1 in 64 for three | pass |

## What this rests on

- The 1/SNR scaling of every error is a rough rule, not a forecast; real errors depend on the detector, the source and the
  analysis. Mass and spin errors are treated as independent, which overstates today's tone spread.
- The tone fit is Berti, Cardoso and Will (2006). GW150914 numbers: Isi et al. 2019 (ringdown M = 68 ± 7, spin 0.63 ± 0.16 at 68%,
  post-peak SNR ~14); LIGO–Virgo 2016 full-signal remnant (spin 0.67, mass ±6.5%).
- Next-generation rates: Einstein Telescope science review (2025), ringdowns above SNR 100 yearly and percent-level tests needing
  SNR 150 to 500; Cosmic Explorer design study, median ringdown SNR 120 to 175 for its loudest 100 binaries.

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Single-event ringdown test of area steps; two spins rule out any α | known | Foit–Kleban 2016, arXiv:1611.07009 |
| Line ladder n·T·ln D + mΩ_H | known form (first law of black holes) | Bekenstein–Mukhanov 1995; kerr-lines |
| Washing-out objection | known | Coates–Völkel–Kokkotas 2022, arXiv:2201.03245 |
| The chain's count as the D being tested, and how clean each D needs | **new here (this round)** | |

Not a unification. No new dial.

Sources: https://arxiv.org/abs/1611.07009 · https://arxiv.org/abs/1905.00869 · https://arxiv.org/abs/2201.03245 ·
https://arxiv.org/abs/2503.12263 · https://arxiv.org/abs/2201.10668
