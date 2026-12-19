# The chain's line ladders against real LIGO–Virgo ringdowns (Nov 28, 2026)

**Tree [4.4.11-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_10__kerr-lines/`. Checks the 2-state and
3-state line ladders against published ringdown results for several LIGO events.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass**. Numbers in [`results.json`](results.json).
Picture: [`figures.py`](figures.py) → [`figures/lc1_counts_vs_ligo.png`](figures/lc1_counts_vs_ligo.png). Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**The data allow the chain's counts but can't pick one. 2, 3, 4 and 6 states per step all sit inside the published range, and
the data don't prefer area steps over plain general relativity.** So this is consistent, not confirmed.

The published comparison already exists: Laghi, Carullo, Veitch and Del Pozzo (2021) fitted the area-step model (Foit–Kleban
2019, built on Bekenstein–Mukhanov) to LIGO–Virgo ringdowns from events up to 1 October 2019. Their combined result is
α = 15.6 (+20.5, −13.3) Planck areas per step, with log odds 0.1 ± 0.6 against general relativity (abstract; the interval's
level isn't stated there). The chain's count maps to their α as α = 4 ln D (`../4_4_14__states` H3).

1. **The mapping (L1).** D = 2 gives α = 2.77, D = 3 gives 4.39, D = 4 gives 5.55, D = 6 gives 7.17.
2. **All allowed (L2, L3).** The published range, 2.3 to 36.1, allows any count from about 2 up to about 8,000 (middle about 49).
3. **No preference (L4).** Log odds of 0.1 ± 0.6 mean the data neither favour nor rule out area steps.
4. **What it would take (L5).** Telling 2 from 3 needs α pinned about 20 times better. A rough scaling gives some hundreds of
   events of today's quality (illustrative only). The authors say about 20 GW150914-like events at design sensitivity could
   confirm or rule out the model as a whole.

## Does it open a lead?

**Yes, but a slow one.** It's worth following because it's a real test against data that's coming in anyway: each new catalogue
narrows α, and the chain's small counts (2 to 6) sit at the low end, so they'd be among the first values ruled in or out. It
won't move until newer catalogue results are analysed this way; I found no follow-up past the 2021 talk on GWTC-2.

![Counts vs LIGO](figures/lc1_counts_vs_ligo.png)

*Figure 1. The chain's counts (dots, D = 2, 3, 4, 6) against the published range for the area step α (blue band) and its middle
value (blue line). Top axis: the same scale as states per step, D = e^(α/4).*

## Checks

| # | Check | Result |
|---|---|---|
| L1 | α = 4 ln D; lines match last round | pass |
| L2 | D = 2, 3, 4, 6 inside 2.3 to 36.1 | pass |
| L3 | allowed counts ≈ 1.8 to 8,300, middle ≈ 49 | pass |
| L4 | log odds 0.1 ± 0.6: no preference | pass |
| L5 | telling 2 from 3 needs ~20× tighter α (~400+ events, illustrative) | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Area-step ringdown model and its LIGO–Virgo test | known | Foit–Kleban 2019; Laghi et al. 2021, arXiv:2011.03816 |
| α = 4 ln D for D states per step | known form (Bekenstein–Mukhanov) | Bekenstein–Mukhanov 1995 |
| The chain's count as the D behind α | **new here; reading not lit-checked** | tally U23 |

Not a unification. No new dial.

Sources: https://arxiv.org/abs/2011.03816 · https://indico.desy.de/event/28202/contributions/105579
