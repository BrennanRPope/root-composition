# Does the operation force the Born square, odds = |amplitude|²? (Nov 28, 2026)

**Tree [4.4.2.2-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** A follow-up (Nov 28) from `../4_4_2_1__adding/`, which
found the adding inside the axioms and left the square (the Born rule) as an outside piece. The starting position is that order matters.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/bn1_born_square.png`](figures/bn1_born_square.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Yes, once a step mixes the readings. Try odds = |amplitude|^q for any power q. The operation's sequences and a single phase-only axis
allow any q. But any turn that mixes the two readings keeps total odds at 1 only for q = 2; the two-axis helix is one such turn. Two other routes give the same answer: the
half turn round a horizon, and the pairs-only interference seen in experiments.**

1. **Sequences don't choose (B1).** Multiplying lifts multiplies odds for every q.
2. **One axis doesn't choose (B2).** Real time on one axis only turns phases, and every q keeps the total.
3. **Two axes choose q = 2 (B3).** After x-then-z helix turns, total odds drift by 0.3 for q = 1, 0.4 for q = 3, 1.0 for q = 4,
   and stay at 1 (to 10⁻¹⁵) only for q = 2. *Corrected Nov 29:* this page first said that order mattering is what forces the
   square. That claimed too much. What does it is the x turn mixing the readings, not the order: `../../../../3__quantum/3_2__spin-i-tie/3_2_5__born-needs/`
   (round 20) shows one mixing turn alone forces q = 2, including the operation's own single k = −2 step and real turns with no i.
4. **The half turn agrees (B4).** Across a horizon the pair amplitude is the half-loop lift and the near side's odds must be the
   full-loop Boltzmann weight; (half loop)^q = full loop only for q = 2. This route takes the thermal answer as known (KMS), so it
   is a consistency check, not a separate derivation.
5. **Experiments agree (B5).** Only q = 2 gives interference between pairs only; every other power has a three-path term.

**Still from outside:** when histories count as ones nobody can tell apart, so that they are added at all (decoherence). With the
sign page, G and stable matter, that is the short list of what the operation doesn't supply.

![bn1](figures/bn1_born_square.png)

*bn1. For every power q from 0.6 to 4. A: worst change in total odds under helix turns; one axis (green) keeps every q, two axes
(orange) keep only q = 2 because the x turn mixes the readings (the legend's "order matters" predates the Nov 29 correction). B: misfit between the half-loop amplitude to the power q and the full-loop Boltzmann weight. C: the
largest three-path interference term. All three dip to zero at q = 2 (dotted line).*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Only the 2-norm is kept by non-trivial mixing; other powers allow only phases and swaps | known | Aaronson 2004 ("Is quantum mechanics an island in theoryspace?"); the classic derivation is Gleason 1957 |
| Born rule | known | Born 1926 |
| Pairs-only interference | known | Sorkin 1994; Sinha et al. 2010 |
| Horizon pair state, half Euclidean turn | known | Israel 1976; Bisognano–Wichmann 1975 |
| Reading it through the operation: one axis (phases) leaves the power free; any turn that mixes the readings, including the operation's own single k = −2 step, fixes it at 2; the half turn as the square root | **new here** (a reading) | tested here |

## Does it open a lead?

**It closes one more gap more than it opens a new one.** Across `../4_4_2_1__adding/` and this page the operation now supplies the sum over
histories and, through any step that mixes the readings, the square. What's left outside is when to add (indistinguishable histories), G, and stable
matter (`../4_4_2_8__sign/`). The most physical of these to test next is the first: whether the operation's own averaging over orders
(`../4_4_2_1__adding/` P5) is enough to say when histories stop being added, which would bring decoherence inside too.

Not unification. G still enters from outside.
