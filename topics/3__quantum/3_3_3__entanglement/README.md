**Tree [3.3.3-W](../../../docs/TREE.md)** · working · **forced fit** · 3 Quantum › 3.3 Born rule and probability

# Entanglement: one cell in two places

> **Since then (Dec 8, 2026):** values now have fraction parts ([0.9](../../0__trunk/0_9__fractions-underneath/README.md), Brennan: "Switch them"), so "exactly 2√2" below reads as a limit: 2√2 is no fraction, and fraction settings close on it from below (`FractionCore.tsirelson_not_exact`).

> **Update, Dec 2, 2026, 19:36.** The rule this page proposes was added as flagged axiom 4 (Dec 1, 23:18) and has since
> been retired: its no-sync part follows from 3D space and one light cone ([3.3.3.1](3_3_3_1__no-sync-threads/README.md),
> C95), and its other two parts from flagged axioms 6 and 7 ([3.3.3.2](3_3_3_2__threads-from-products/README.md), C98).
> Whether axiom 7's product is forced by the operation is asked in [3.3.3.3](3_3_3_3__product-forced/README.md) (Dec 3,
> C108): it is, for finite cells, given linearity and no order between cells.
> The page below is kept as written on Dec 1. The axioms as they stand are on [docs/AXIOMS.md](../../../docs/AXIOMS.md).

Brennan, Dec 1, 2026, 22:47: "one thing we haven't really looked at that I want to investigate in detail is
entanglement", and on the call: "I don't think entanglement falls out of the law that we have currently. But correct me
if I'm wrong."

**He's right.** Every model the axioms allow as they stand (operation, local frames, neighbour sync tending to agree)
stays at or below Bell's 2, and the 2015 loophole-free experiments measured past it. His later picture does work:
**treat the pair as one cell sitting in two places** ("Entangled particles are the same particle", 23:00). Reading
either end settles both, the axioms' own half-turn rule does the reading, and the result is exactly the measured
2√2, never more, with nothing sent through it. The catch is in his "same threads, just longer" (23:01): a long thread
can share the cell but **can't trade or sync** like a short one, or it would carry messages and reshape gravity. That
rule is not in the axioms; the wording is proposed below and waits for his yes.

![The answer in one picture](figures/en1_answer.png)

*Best CHSH value each model reaches. Grey: what the axioms allow as they stand. Orange: works only by fixing the
settings in advance. Blue: one cell in two places. Red: one cell with a sharp reading, which sends messages. Green:
Hensen 2015.*

## The journey

### 1. The test first: what the axioms give as they stand (E1, E2; Lean)

Two particles meet, share whatever they share, separate, and are each read with a setting chosen at the last moment.
With only local frames and neighbour sync, whatever they share is fixed at the split. Each pair then answers every
setting with a fixed ±1, and Bell's sum for one pair is always +2 or −2; any mixture stays inside [−2, 2]. That is
proved in Lean (`Entanglement.chsh_mix`). Numerically, every shared-start strategy hits ±2; a frame pair read sharply
gives a straight-line correlation (best 2.000); read with the half-turn rule it gives −cos θ / 3 (best 0.943). Neighbour
sync itself spreads one hop a tick and leaves cells outside that cone exactly untouched.

The experiments: Hensen et al. 2015 (Delft, 1.3 km) S = 2.42 ± 0.20, p = 0.039; Giustina et al. 2015 (Vienna) and Shalm
et al. 2015 (NIST) p = 3.7 × 10⁻³¹ and 2.3 × 10⁻⁷; Rauch et al. 2018 chose settings from quasar light at least 7.8
billion years old (9.3 sd). **So entanglement does not fall out of the axioms as they stand.**

### 2. Two kinds of neighbour (E3)

Brennan, 22:56: "I feel like the neighbor might mean something a little different than nearby in space." Tried: add six
long links to a 61 × 61 sync grid. If they sync like short links, a nudge crosses 56 cells in one tick and the sync field
around a mass changes by up to 31% ten cells away: messages faster than the neighbour cone, and light bending and
Mercury would move. If the links only hold a shared account (no sync, no trade), nothing changes at all: zero nudge,
zero change in the field. **A long thread must carry no trade.**

![Two kinds of neighbour](figures/en3_two_threads.png)

### 3. Brennan's far account (E4, E5, E6)

Brennan, 22:49: "The normal method is to trade with your neighbors, but sometimes, in certain circumstances, you can
trade with partners that are far away." Model: a joint account opened at a local meeting, settled at once when either
end draws: the partner's frame is set opposite to the draw, and the partner then reads it with the half-turn rule
(chance (1 + cos θ)/2, C44). Result: E = −cos θ exactly and CHSH = 2.828427, the quantum value.

What caps it? Try a family of reading rules, sharp to soft. On an even pair every rule is silent, and the cap moves:
4 for a sharp rule, 2√2 for the half turn, less for softer. On a lopsided pair (amplitudes 3/5, 4/5) every rule except
the half turn lets Alice's choice move Bob's own odds (by 0.62 for the sharp rule). **"No trade on any account" forces
the half-turn rule, and the half-turn rule caps the cell at 2√2.** Over 400 random pairs the half turn moves Bob's odds
by at most 4 × 10⁻¹⁶, and it doesn't matter who draws first, so no shared clock is needed (Lean: the arithmetic of the
3/5, 4/5 case, `half_turn_trades_nothing`, `sharp_rule_trades`).

![What caps the cell](figures/en4_cap.png)

### 4. One cell, made, chained, loosened and broken (E7, E8, E9)

Brennan, 23:00: "It is the same space." "Entangled particles are the same particle." The singlet's table of chances
can't be split into two independent frames (determinant 0.5, a product gives 0; Lean, `singlet_one_cell`). What one cell
in two places does:

- **Made only by meetings:** two separate cells turning locally stay at 2.000; a spin-trading meeting opens the thread
  (2√2 at a quarter swap).
- **Chained:** entanglement swapping gives A–D at 2√2 in each of the four outcomes, as at Delft.
- **Monogamy:** a cell can't fully share with two partners: S_AB² + S_AC² never passes 8 (Toner–Verstraete).
- **Broken by outside trade (decoherence):** an outsider trading with A takes the thread over; A–B drops below 2 at
  t = 0.79 and the outsider–B pair reaches 2√2. After a full trade A–B is exactly a product.
- **Three places (GHZ):** Mermin's sum is 4 (local models stop at 2), yet any two of the three alone stay at 2 and any one
  spot is pure chance: the cell is in all three places at once.
- **Looser thread = weaker pair:** 2√(1 + sin² 2α), above 2 for any α > 0 (Gisin 1991).
- **Length doesn't enter the numbers.** It enters survival: every meeting opens a thread and can break an old one, so
  most threads are short (median 2 cells when meetings are 5 cells apart, 10 when 20 apart).

![Threads made, broken, loosened](figures/en5_threads.png)

### 5. Evolution (E10, E11, E12)

Brennan, 22:52: "there's a pattern that existed from the beginning, and then everything else was a fork of that
pattern." Each tenet against Bell:

- **Common descent** is a shared start: perfect matches at equal settings, Bell's straight line in between (−0.50 at 45°
  where the cell gives −0.71). Matching traits, not the curve.
- **Inheritance with no variation:** if the settings themselves descend from the same ancestor, the curve can be faked,
  but it needs 0.046 bits shared with the later setting choices (Hall 2010). With copying error the shared bits fade fork
  by fork (34 forks at 1%); the cosmic test needs an error below 8 × 10⁻⁶² per Planck tick for 7.8 Gyr. That is
  superdeterminism.
- **Selection** is the detection loophole: keep only the pairs that click and you see 2.83; count the misses and it's
  1.41. Closed in 2015 (thresholds 82.8% and 2/3).
- **Writing the future:** paying the 0.046 bits from later entries breaks the append-only log (C25).
- **Contextuality** alone: 20,000 local context models, best 2.000 (E13).
- **Horizontal transfer** (genes between distant lines) is the one that matches: the far thread.

![Evolution against Bell](figures/en6_evolution.png)

### 6. The thread-length ladder (E14, E15)

Brennan, 23:04: "certain properties can exist at this length, and then at higher lengths, other properties ... like
the laws for numbers going up to the octonions ... it only leaves these bare properties at the very end. Like you can't
transfer things, but you can still ... do this one thing at the end." And 23:05: gravity "is a crowding effect ... a
network effect ... I don't think gravity is something that would be even on that continuum."

- **The end of the ladder is right:** the last rung is correlation with no transfer, and it doesn't fade. Weihs 1998
  (400 m, 2.73 ± 0.02) and Micius 2017 (1,203 km, 2.37 ± 0.09, channel noise included) put any fade length at ≥ 5,119 km.
- **The middle rungs are empty for long threads.** Give a long thread any leftover message, however small: with ε = 0.01,
  Bob reads it after 90,000 pairs, and it arrived in one tick, faster than neighbour sync. So a thread either stays
  inside the neighbour cone and carries everything, or outruns it and carries only correlation. Two rungs, not many.
- **Force ranges fit as a dial on the neighbour channel, not on threads.** Sync that leaks a little at each hop gives
  Yukawa's e^(−mr)/r on a 3D grid with exactly the expected range (m = 0.105, 0.205, 0.405 for leaks 0.01, 0.04, 0.16
  against 0.100, 0.200, 0.397). No leak gives 1/r: crowding over the whole net, gravity's shape, and **off the thread
  ladder**, as Brennan said; that agrees with the hunt's result that gravity comes from frame sync across the net
  (4.4.29.21). The strong force's short reach is a third shape: a thread whose cost grows with length snaps once it can
  pay for a new pair (the QCD string, known physics).
- **The number ladder is an analogy, not a derivation.** Like Cayley–Dickson, properties go in a fixed order and one bare
  one is left. The algebra lines up in one place: what the last rung keeps (the half-turn reading) is the operation's
  quaternion level (C23), where the half turn first appears. Nothing forced a rung-for-rung match.

![The ladder](figures/en7_ladder.png)

### 7. Entangle a big mass with a big mass? (E16)

Brennan, 23:14: "could we ... engineer, basically, an unnatural arrangement where there's a very large mass of
particles that's entangled to another very large mass of particles, would that bend space-time". And 23:15: "I wouldn't
say it would treat them as next-door neighbors ... unless they became next-door neighbors."

- **No extra bend from the threads.** Twenty-five account threads between two bodies 30 cells apart leave the sync field
  and its pull at the far body exactly unchanged. That matches his 23:15 correction: the threads don't make the bodies
  neighbours. (Threads that synced would: the field at the far body ×1.87 with one, ×7.25 with 25; that kind is ruled out.)
- **Even a thread that used up a short link** at each end would change the pull by about 1% per link. A lab case, 1 kg of
  atoms (about 6 × 10²⁶) paired with another 1 kg, bodies 10 cm across (about 2 × 10¹⁰¹ cells), touches a share 3 × 10⁻⁷⁵
  of the cells: about 10⁻⁷⁵ of the body's own pull.
- **Only the energy weighs**, as any energy does. A stable, separated pair holds no extra energy; the energy spent making
  the pairs (say 1 eV each) is about a microgram's worth even if all of it stayed, entangled or not.
- **Compare only:** in Van Raamsdonk's and Jacobson's picture space itself is woven from short-range entanglement, about
  10⁶⁹ bits across each square metre (Bekenstein–Hawking); a lab adds 4 × 10⁻⁴³ of that. ER = EPR's closest case to his
  arrangement is two black holes entangled as wholes: a bridge forms, but nothing can cross it and it adds no pull, which
  is what our no-trade thread says.

## What would need a new axiom

The one-cell picture needs a rule the axioms didn't have. Brennan, 23:18: "Let's add it, but then let's continue to try
to derive it... flag it. Let's add it, but flag it." It is now **axiom 4, flagged as a patch** in
[docs/AXIOMS.md](../../../docs/AXIOMS.md), unproven until derived:

> A neighbour is a thread in the log, not a place. A meeting can leave a thread whose two ends move apart. Such a thread
> carries no trade or sync, so nothing is sent along it and gravity doesn't see it, but its two ends are one cell:
> reading either end settles both. A trade with an outsider breaks it.

With it, everything in section 4 follows (checked); without it, the axioms stop at 2. Next step, to take the flag
off: derive it from how a thread forms in a local trade under axioms 1 to 3 (a spin-trading meeting already opens the
thread, E7; what's left is why sync can't run along it once the ends part, and why the reading is the half turn).

> **Later (Dec 2, 2026, 18:18 UTC onward): the no-sync part follows.** Given the thread part, any share of syncing
> threads ends 3D at large scales and any sync strength sends ahead of the light cone, so no partial sync fits
> ([3.3.3.1](3_3_3_1__no-sync-threads/README.md), C95). What's left is why meetings leave threads and why the reading
> is the half turn. The flag stays until Brennan says otherwise.
>
> **Later still (Dec 2, 2026, 19:19 UTC onward): the other two parts follow from axioms 6 and 7.** With axiom 7 a pair has one
> record; any meeting beyond local turns ties it, the ends' own turns can't untie it, and a reading that keeps its entry with
> half-turn chances is a projection that settles the far end ([3.3.3.2](3_3_3_2__threads-from-products/README.md), C98). So
> axiom 4 adds nothing to axioms 6 and 7. Brennan retired axiom 4 at 19:36 ("Retire it"); its flag now rests on axioms 6 and 7,
> and this page keeps its forced-fit label because those two are still unproven.

## Forced fit

- **Tuned:** one rule chosen, not derived: a long thread carries no trade or sync, and its two ends are one cell. No
  number is tuned; the half-turn reading and 2√2 then follow.
- **Against:** loophole-free Bell results (Hensen, Giustina, Shalm 2015; Rauch 2018) and no-signalling.
- **Where it broke:** nothing in these checks; the rule is still added by hand, and Brennan called it a patch. It says
  nothing about why threads form only at meetings beyond what E7 shows, or why most threads break (E9 models it).

## Ways out, in one table

| Way out | Verdict |
| --- | --- |
| Shared start / common descent | Follows from the axioms; stays ≤ 2; ruled out by experiment |
| Long threads that sync like short ones | Ruled out: messages faster than sync, 31% change in gravity |
| One cell in two places (far account), half-turn reading | Needs the new rule above; gives 2√2, sends nothing |
| One cell, any other reading | Ruled out: signals on lopsided pairs |
| Superdeterminism (inheritance, no variation) | Needs 0.046 bits fixed for ≥ 7.8 Gyr; not ruled out, very costly |
| Retrocausality | Conflicts with the append-only log |
| Selection | Detection loophole, closed in 2015 |
| Contextuality alone | Stays ≤ 2 |
| Middle rungs on a long thread | Ruled out: any leftover message is a message |
| Many threads between two masses bend space | No: unchanged; only the energy weighs (about 10⁻⁷⁵ even in the extreme variant) |

## Assumptions

- Lean (`Lean_3_3_3__Entanglement.lean`): outcomes are ±1 and fixed per pair at the split (the shared-start model);
  the one-cell and determinant results hold in any commutative ring with 1 ≠ 0. Since Dec 2, 2026 the half-turn rule's
  2√2 is in Lean too, for Reality Check's target Q5: `half_turn_never_more` shows 8 − S² is a sum of squares for unit
  directions (Tsirelson's bound, so S² ≤ 8 wherever squares aren't negative), `half_turn_reaches` gives S² = 8 at the
  usual settings with 1/√2 written as s, 2s² = 1, and `half_turn_no_signal` shows Bob's odds stay at 1/2. The library
  has no reals, so the bound is stated as that sum of squares. The other quantum values (cosines at general angles,
  Mermin's 4, monogamy) are checked numerically.
- Checked numerically only (E1–E16): grid sizes, step sizes, random samples as stated in `checks_output.txt`.
- Modelling: the half-turn reading rule is C44's; the "account" is the partner's frame set opposite to the draw; a thread
  carries no trade by assumption, and E3 and E14 show why it must.
- Experimental numbers are taken from the papers as published.

## Known vs new

Known: Bell 1964; CHSH 1969; Tsirelson 1980 (2√2); Popescu–Rohrlich 1994 (4 without signalling); Mermin 1990 (GHZ);
Horodecki 1995 (best CHSH of a state); Gisin 1991 (every pure entangled state violates); Gisin 1990 and Simon–Bužek–Gisin
2001 (a nonlinear reading rule signals, which is section 3's argument in its known form); Toner–Verstraete 2006
(monogamy); Garg–Mermin 1987, Eberhard 1993, Gisin–Gisin 1999 (detection loophole); Hall 2010 (0.046 bits); Wood–Spekkens
2015 (fine-tuning); Van Raamsdonk 2010, Maldacena–Susskind 2013 (ER = EPR) and Jacobson 2016 (entanglement equilibrium): entanglement
as geometry, a comparison only; Wheeler's one-electron idea (comparison only); Yukawa 1935; the QCD string.

Reframing (ours): the pair as one cell of the log in two places, with the axioms' half-turn rule as the reading and "no
trade on any account" as what fixes it; long threads as neighbours that carry no sync, so the gravity results stand; the
two-rung ladder. Not new physics: it reproduces quantum mechanics' predictions.

## Files

- `checks.py` (about 15 s) → `checks_output.txt`, `results.json`; rerun with `python3 tools/run_checks.py` from the repo.
- `figures.py` → `figures/en1`–`en7`.
- Lean: [`lean-library/FusedAlgebra/Topics/Lean_3_3_3__Entanglement.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_3_3_3__Entanglement.lean).

## Sources

Hensen et al. 2015, [arXiv:1508.05949](https://arxiv.org/abs/1508.05949); Giustina et al. 2015,
[arXiv:1511.03190](https://arxiv.org/abs/1511.03190); Shalm et al. 2015, [arXiv:1511.03189](https://arxiv.org/abs/1511.03189);
Rauch et al. 2018, [arXiv:1808.05966](https://arxiv.org/abs/1808.05966); Yin et al. 2017 (Micius),
[arXiv:1707.01339](https://arxiv.org/abs/1707.01339); Weihs et al. 1998, [arXiv:quant-ph/9810080](https://arxiv.org/abs/quant-ph/9810080);
Hall 2010, [arXiv:1007.5518](https://arxiv.org/abs/1007.5518); Toner–Verstraete 2006, [arXiv:quant-ph/0611001](https://arxiv.org/abs/quant-ph/0611001).
