# Where the state-count lines fall for spinning black holes (Nov 28, 2026)

**Tree [4.4.10-S](../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Not proved in Lean.** Follows `../4_4_14__states/`, which found that a fixed number of states per
step, D, would show up as evenly spaced lines in how a black hole takes in and gives out energy. This page works those
lines out for spinning black holes, the kind LIGO sees. D is a free input, as before.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) kl1, kl2. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**For a spinning black hole the lines sit at ω = n·T·ln D + m·Ω_H: the hole's temperature times ln D, plus its spin rate times
the wave's twist number m. Spin pushes them up and squeezes them together, and near full spin they crowd onto the main tone.
For GW150914's remnant they'd be 11 to 17 Hz apart, right around the 250 Hz tone LIGO measured.** No known ringing result
lands on them for a particular count, except Hod's ln 3, which holds only for non-spinning holes.

1. **The formula (K1).** Each step adds entropy ln D. The first law of black holes, dM = T dS + Ω_H dJ, turns that into lines
   at n·T·ln D + m·Ω_H. At spin 0 this is last round's n·ln D/8π.
2. **Spin hides the count (K2).** As spin nears its limit the temperature drops to 0, so the spacing T·ln D shrinks (36 times
   smaller at spin 0.9999 than at 0) and the lines bunch onto m·Ω_H. The main l = m = 2 tone heads to the same place. So
   slowly spinning holes are where the count would be easiest to see.
3. **Real units (K3, K4).** With GW150914's remnant (about 68 solar masses in the detector frame, spin 0.68) the main tone
   comes out at 251 Hz, matching what LIGO measured. The m = 2 lines would start just above 187 Hz and step about 11 Hz
   apart for D = 2, 17 Hz for D = 3.
4. **No fixed count sits on the main tone for every hole (K5).** The count that would put the first line on the tone falls
   from about 10,000 at spin 0 to small numbers near full spin. Each count meets the tone at just one spin: D = 6 near 0.88,
   D = 4 near 0.91, D = 3 near 0.93, D = 2 near 0.95 (the fit for the tone is less reliable up there). So the main tones LIGO
   sees aren't these lines; the lines would be extra, fainter features.
5. **Known ringing results.** Hod's ln 3 (the high-overtone limit for a non-spinning hole) matches the D = 3 line, but for
   spinning holes the high-overtone limit isn't T·ln 3 + m·Ω_H, so no count is picked out there (Berti and others 2003;
   Keshet–Neitzke 2008; not re-read here).

## Does it open a lead?

**Yes, a modest one, worth following because the count becomes a measurable number.** One D fixes a whole ladder of lines for
every black hole, at every mass and spin, so a single fit could be checked against many events. The honest limits: this is the
known Bekenstein–Mukhanov picture with the operation's count put in, LIGO–Virgo ringdowns have already been used to look for such
lines without a sign so far (Laghi et al. 2021; not re-read here), and the operation still doesn't pick D. What would move it
forward: comparing the D = 2 and D = 3 ladders against published ringdown fits for several events, which needs those numbers.

## Pictures

![Lines vs spin](figures/kl1_lines_vs_spin.png)

*Figure 1. Lines for D = 3 (magenta) and D = 2 (green), m = 2, against black-hole spin, above the edge 2Ω_H (grey dashed).
The blue curve is the main ringing tone. The lines ride up with spin and squeeze together, crowding the tone near full spin.
Red dotted: GW150914's remnant.*

![Real holes](figures/kl2_real_holes.png)

*Figure 2. a: the count that would put the first line on the main tone, against spin; each count meets it at one spin only.
b: GW150914's remnant: the lines for D = 2 and D = 3 sit 11 to 17 Hz apart around the 251 Hz tone (the band is illustrative,
not LIGO's error bar).*

## Checks

| # | Check | Result |
|---|---|---|
| K1 | lines at n T ln D + m Ω_H from the first law; spin 0 gives n ln D/8π | pass |
| K2 | spacing shrinks 36× by spin 0.9999; lines bunch at m Ω_H | pass |
| K3 | GW150914 remnant's main tone comes out at 251 Hz | pass |
| K4 | m = 2 lines start near 187 Hz, ~11 Hz (D = 2) and ~17 Hz (D = 3) apart | pass |
| K5 | the count on the main tone changes with spin; D = 2, 3, 4, 6 each meet it once | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| First law of black holes; Kerr temperature and spin rate | known | Bardeen–Carter–Hawking 1973 |
| Area steps giving lines, with the m Ω_H shift for spin | known | Bekenstein–Mukhanov 1995; Foit–Kleban 2019; Agullo et al. 2021 |
| Main tone fit for Kerr | known | Berti–Cardoso–Will 2006 |
| ln 3 fails for spinning holes | known | Berti et al. 2003; Keshet–Neitzke 2008 |
| LIGO–Virgo search for area lines | known | Laghi et al. 2021 |
| The chain's states per step as the count behind the lines | **new here; reading not lit-checked** | tally U22 |

Not a unification. No new dial: D is a free count, as last round.
