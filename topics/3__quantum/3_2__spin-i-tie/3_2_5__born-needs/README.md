# Round 20: what does the Born square need? (Nov 29, 2026)

**Tree [3.2.5-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.2 Spin and i · also at 3.3

**Not versioned, not proved in Lean, not pushed.** Brennan said "Yes" on Nov 28 to testing whether the Born square
(odds = |amplitude|², from `../../../4__gravity/4_4__time-study/4_4_2__one-equation/4_4_2_2__born/`) needs the anticommuting sign, or any two axes where order matters.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/bn20_needs.png`](figures/bn20_needs.png).

## The result first

**Neither. The square needs only one turn that mixes the readings. The operation's single complex XOR step from round 14 already
forces q = 2, with one flip, no second axis, no order question and no anticommuting sign. Real turns with no i force it too.
So the Born square is cheaper than i, and the two come apart.**

![bn20](figures/bn20_needs.png)

*bn20. A: worst drift of total odds for each power q. A phases-only axis (green) keeps every q. The operation's one complex step, a
pair of axes at 30° that don't anticommute, and a real turn with no i all keep total odds only at q = 2. B: for q = 1, 3 and 4,
a turn by any angle except 0°, 90° (a swap) or 180° changes total odds. C: what the square needs set beside what i needs.*

1. **N1, baseline.** One axis that only turns phases keeps every q. This is the born round's B2.
2. **N2, the operation's own step.** (1 − x)I + xX with x = (1 − e^{it})/2 (round 14, k = −2) is one flip and mixes the two readings.
   Only q = 2 keeps total odds (drift 0.38 at q = 1, 0.99 at q = 4, 10⁻¹⁵ at q = 2).
3. **N3, any tilt.** Pairs of axes at 10°, 30° and 60°, which don't anticommute, force q = 2 just as 90° does.
4. **N4, no i.** Real rotations on real amplitudes force q = 2.
5. **N5, why.** For q ≠ 2 the only turns that keep total odds are no mix, a full swap, or back (zero drift only at 0°, 90°,
   180°). Any partial mix breaks it.

## What this changes

- *Correction, Nov 30 ([`../../3_3_1__born-from-operation/`](../../3_3_1__born-from-operation/README.md)):* "the operation alone fixes q = 2" holds only
  among powers |amplitude|^q. A non-square rule (the wiggle rule) passes every two-outcome turn. What restricts the chance to a
  power is the operation's composition (chances of composed steps multiply), so the full chain is composition first, then one turn.
- The born round's line "order does matter is what forces the square" is too strong. Its two-axis case works because the x turn
  mixes the readings, not because the order matters; the x turn alone would do. I haven't edited that page, since another thread
  owns it.
- The anticommuting sign keeps two of its jobs from rounds 16 to 18 (it forces i, and it's where the operation's order matters most),
  but the Born square isn't one of them.

## Ours vs known

| Item | Status | Who |
|---|---|---|
| Only the 2-norm survives non-trivial mixing; other powers allow only phases and swaps | known | Aaronson 2004; Gleason 1957 |
| Real quantum theory still has the Born rule | known | Stueckelberg 1960 |
| The operation's own k = −2 complex step is a mixing turn, so the operation alone fixes q = 2 | ours | this round, from round 14 |
| The Born square and i need different things and come apart | ours as a reading; follows from known results | this round |

## Lead?

**A small one, and it's a tidy-up more than a find.** The new piece is that the operation's single complex step fixes the square by
itself, which puts the Born rule one step closer to the operation than the born round claimed. But the maths behind it is Aaronson's,
and it separates the square from i instead of tying them. For this thread's question, the tie to i still runs through the
anticommuting sign alone.
