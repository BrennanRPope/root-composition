# Can records only form in the arrow's direction? (Nov 28, 2026)

**Tree [4.4.2.6-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: tests whether records can only form in the
arrow's direction, which would tie decoherence's arrow to time's arrow.
Builds on `../4_4_2_3__decohere/` (records compose by the operation at k = −1; full decoherence is −1/k) and `../4_4_2_8__sign/` (stable matter).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/ra1_record_arrow.png`](figures/ra1_record_arrow.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**No, not from the axioms and stable matter alone. Records point away from a blank moment, the moment when nothing has been recorded
yet, and they do that in both directions of time. Stable matter supplies the blank tape and big surroundings make records stick,
but which side of now the blank moment sits on is one more input. What the test does show is that the record arrow and the entropy
arrow are the same arrow, fed by that same single input.**

1. **A record is not one-way in the operation's steps (R1).** 40 spins record a qubit; after time 3 the overlap is 0.000 (at −1/k).
   Running every spin exactly backward brings it to 1.
2. **From a blank start, records form toward the future and the past (R2).** g(−t) = g(t) exactly. The direction points away
   from the blank moment, whichever way that is.
3. **Big surroundings make records stick (R3).** Share of the time a record stays at −1/k, t from 5 to 2000: 2 spins 0.11,
   4 spins 0.37, 10 spins 0.95, 40 spins 1.00. With many holders, −1/k is absorbing in practice, not only for a perfect record.
4. **Undoing a record fails as the surroundings grow (R4).** Reverse every spin with a 5% error: echo 0.998 (4 spins), 0.970 (40),
   0.532 (400), 0.004 (4000).
5. **The record arrow is the entropy arrow (R5).** The qubit's entanglement entropy is a one-to-one function of the overlap:
   0 at g = 1, 1 bit at g = 0 = −1/k.
6. **Energy bounded below doesn't choose the direction (R6).** An excited atom next to 200 field modes in their lowest state (the
   field can't go lower). The odds that a photon record exists are 0.997 at t = +40 and 0.997 at t = −40. Stable matter gives a
   blank tape that stays blank until written, but records still form on both sides of the blank moment.

**What comes from outside:** that the blank moment is in the past, a low-record, low-entropy start (in physics, the past
hypothesis, a fact about the early universe). The operation also still doesn't say how strongly records form, nor give G.

![ra1](figures/ra1_record_arrow.png)

*ra1. A: record overlap from a blank moment at t = 0; it falls to −1/k toward the past and the future alike. B: with more spins
holding the record, it stays at −1/k nearly all the time (green) and a slightly wrong reversal can't undo it (orange). C: an excited
atom next to a field in its lowest state; the photon record forms the same way on both sides of t = 0.*

## In the operation's terms

The blank moment is A = 0, lift 1, the operation's identity. Every record composes away from it by the operation at k = −1 toward −1/k, and big
surroundings keep it there. So the arrow of records runs from the identity to −1/k. The operation fixes both ends and makes the trip
one-way in practice; it does not say which end of history is the identity.

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Microscopic laws are reversible; reversal undoes records (Loschmidt's objection; spin echo) | known | Loschmidt 1876; Hahn 1950 |
| Decay into a field in its lowest state; Fermi's rule | known | Wigner & Weisskopf 1930; Fermi |
| Records and entropy share one arrow; it needs a low-entropy past | known | Zeh, *The Physical Basis of the Direction of Time*; Albert 2000 (past hypothesis) |
| Record arrow as the operation's trip from its identity to −1/k, stuck there by big surroundings | **new here** (a reading; not lit-checked) | tested here |

## Does it open a lead?

**It closes this road, honestly.** The operation plus stable matter can't by themselves make records form only forward. It does narrow
time's arrow to one input: a blank past. The arrow of time, the arrow of records and the arrow of entropy then all follow from that
single start, with −1/k as the common end. Deriving the blank past itself would be cosmology, outside this work.

Not unification. G still enters from outside.
