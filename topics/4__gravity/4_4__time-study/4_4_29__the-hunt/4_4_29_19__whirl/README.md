# The skipping-rope whirl: can the rope carry spin without anything spinning, and where does spin ½ come from?

**Tree [4.4.29.19-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3 (quantum)

> Brennan, Dec 1, 2026, 20:15–20:17, on how a particle can carry spin when nothing spins: "pull on the center of a spring... Where nothing actually rotates, it's just moving in a rotated way"; a telephone cord; "Yes, like a skipping rope." Then: "Okay, so let's try to incorporate that into our model then," and "I mean, only if it checks out, you know."

**Result.** It checks out, with one honest split. A whirl, the rope circling its own centre line the way a skipping rope does, carries real turning while no bit of rope spins, and it changes the rope's spin without touching its charge: the whirl moves turns from twist into writhe, and the linking count, their sum, stays put. That settles a question the hunt had left loose. The charge has to be the linking count, not the twist, because a whirl changes the twist freely. But the whirl can't give the electron its half spin. One quantum of whirl always carries a whole spin, in either hand, exactly (ω·L = E, proved in Lean), so whirls are the force carriers' kind of spin: the photon's and the gluons'. The half comes from somewhere else, from the knot being tied into the net. Turn a knot once and the strings tying it in tangle in a way no wiggling undoes; turn it twice and they come free. That is Dirac's belt trick, and its arithmetic is already in the axioms: on the operation's quaternion level a full turn lands on −1 and two full turns come home (0.4.4, Lean). So the net sorts particles the way nature does: knots may be spin ½, waves on the rope are whole spins.

![A whirl on a closed rope; twist trades with writhe while the linking count stays; one whirl quantum is a whole spin; a full turn lifts to −1 and two come home](figures/wh1_whirl.png)

## The model

The rope of 4.4.29.15 is a ribbon: a centre line, plus a direction across it (the coil's frame). Three numbers describe how it turns. **Twist** is how much the ribbon turns about its centre line. **Writhe** is how much the centre line itself coils. The **linking count** is how many times the ribbon's edge winds around the centre line, a whole number. Călugăreanu's theorem says the linking count is twist plus writhe, and that it can't change unless the rope is cut.

A **whirl** is a circular wave: each bit of rope moves in a small circle around where the rope would rest, the circles in step down the rope, like a skipping rope or a telephone cord being swung. No bit of rope turns about itself.

## What the checks found (one-time run, saved)

`checks.py` runs W1 to W4 in about 3 s. All four pass. Numerical checks are one-time runs, not CI (Brennan, Dec 1).

| | Question | What came out |
|---|---|---|
| W1 | **Rule-it-out:** is the charge the twist or the linking count? | A ring with two turns of ribbon twist, then whirled (6 whirl turns around the ring, size 0 to 0.3 of the radius). Writhe goes 0 → −0.84 → −2.16 → −3.09, twist goes −2.00 → −1.16 → +0.16 → +1.09, and twist + writhe stays −2.000; the Gauss linking integral gives −2.000 at every size. The whirl moves turns freely between twist and writhe. A charge that a whirl can change isn't a charge, so it can't be the twist. |
| W2 | Does a whirl carry spin, and how much? | A string with 256 points, whirled, leapfrog stepping (energy kept to 1.5×10⁻⁹). Turning × frequency / energy = 1.0000 for either hand (opposite signs) and 0 for a flat wave. So one quantum (E = ħω) carries spin exactly 1. **Miss for spin ½, kept:** the whirl never gives a half. |
| W3 | **Rule-it-out:** can a knot tied into the net have a half spin? | On the unit quaternions (the operation's quaternion level): a full 2π turn moves no vector, but its lift ends at −1. 200 random wiggles of that loop all still end at −1 (largest end −1.0000): it can't be undone. The 4π loop shrinks to a point through loops that never pass the centre. So a 2π turn of a tied-in knot is a different state from no turn, and a 4π turn is the same: the 720° return spin ½ needs. |
| W4 | Does the sorting match the particle list? | Matter (electron, quarks, neutrinos): knots, may be spin ½. Photon, gluons: whirls, spin 1, two hands (W2). W and Z: spin 1 with three states, which a whirl gets only if the rope has a spring of its own there (untested). Higgs: spin 0, the width's breathing (in form only; it rests on the unproven width cost). Graviton: spin 2 as a stretch wave of the net (a reading, untested). |

## The sign the knot holds, from the loop theorem

Brennan said go on spin ½ (Dec 1, 21:01), and the plan was to build it from two core theorems already proved: a turn
held around a loop can't be synced away (4.4.29.18, `ClockSync.loop_invariant`), and the half turn on the quaternion
level (0.4.4). Put them together and the sign flip has a home.

1. **Where order matters, re-zeroing turns a loop's held turn H into g·H·g⁻¹** (Lean `Whirl.loop_conj`, three
   links). With commuting clocks that is just H again, which is 4.4.29.18's theorem.
2. **The half-turn sign −1 commutes with everything, so no re-zeroing moves it** (`sign_flip_stays`): a loop of
   strings that holds −1 holds it under every sync (`held_half_turn`).
3. **A knot turned once leaves −1 held around the loop of strings that tie it in** (W3: the 2π turn's lift ends at
   −1, and no wiggle changes that). Turned twice, the loop holds +1, which syncs away to nothing.

So the 360° sign flip is not a picture laid on top: it is a held turn of the kind the clock axioms already keep,
carried by the quaternion level of the operation. The rule-it-out question, whether the whirl alone gives the 720°
return, is answered no (W2): the whirl's turning is whole. The 720° return comes from the knot and the loop of strings,
which the axioms allow; no number is fitted, so nothing here is a forced fit. What is *not* shown is that the clocks on the
strings are quaternion-valued in nature: the axioms allow it (the operation runs on quaternions), they don't force it.

## What it means for the hunt

- **Charge is the linking count.** 4.4.29.14 and .15 used a kept turn count; this test says which count it must be. A count that only twist carries would be wiped by any whirl, so the yarn test (next) should track Lk, with Tw and Wr free to trade. Brennan's question of whether a quark's 2/3 is a third of a turn per strand becomes a question about Lk.
- **Spin has two sources, and they sort matter from force.** A whirl gives whole spins; tying a knot into the net gives the half. Nothing here forces a given knot to take the half: Finkelstein and Rubinstein (1968) showed the topology allows it, and which knots take it is a separate choice. The electron of 4.4.29.14 hasn't been checked for it.
- **The skipping rope fits Brennan's picture exactly:** spin without spinning. The whirl's turning sits in the rope's motion, not in any bit of it.
- **Nothing in the axioms changed.** The half turn was already there (0.4.4). The whirl is a piece of the rope model.

## Assumptions

- The rope is a ribbon with a centre line and a frame (4.4.29.15); the linking count is defined for a closed rope or one held at its ends.
- W2's rope is a linear string (tension and mass per length, small whirls). A real rope with its own springs (4.4.29.16) adds a third, flat state; that case isn't run.
- "One quantum carries E = ħω" is taken from quantum mechanics, not derived from the axioms (ħ is an unproven size, docs/AXIOMS.md section 4).
- W3 shows the half spin is *allowed*: a knot's turn space has the two-sheeted structure of the quaternions. It doesn't show that the electron's knot takes it.
- W4 is a sorting, not a derivation; the Higgs line rests on the unproven width cost (w² − 1)².
- Numerical only: W1, W2, W3's random wiggles. Exact (Lean): ω·L = E for a whirl, flat waves carry none, hands are opposite, the quaternion lifts, and a held −1 around a loop surviving every re-zeroing.
- The strings' clocks are taken to be quaternion-valued for the sign to be held; the axioms allow that, they don't force it.

## Lean

`FusedAlgebra/Topics/Lean_4_4_29_19__Whirl.lean` (core Lean, no `sorry`): `Whirl.whirl_spin` (ω·L = −h·E for a whirl of hand h, given c² + s² = 1 and the wave law T·q² = μ·ω²), `flat_no_spin`, `hands_opposite`, and on the operation's quaternions `two_pi_lift` (i·i = −1), `minus_one_moves_nothing` ((−1)·v·(−1) = v for every quaternion v), `minus_one_not_identity`, `four_pi_lift`; and for the held turn, `loop_conj`, `sign_flip_stays`, `held_half_turn`. The 0.4.4 theorems `half_turn` and `full_turn_home` are the general form.

## Known vs new

- **Known:** Călugăreanu's theorem Lk = Tw + Wr (Călugăreanu 1959, White 1969, Fuller 1971), and twist–writhe trading in supercoiled DNA and cables. Circularly polarised waves carry angular momentum E/ω (Poynting 1909 for light; Beth 1936 measured it). The belt trick and spin ½ from a 720° return (Dirac; SU(2) as the double cover of rotations). Spin ½ from a soliton tied into a field: Finkelstein and Rubinstein 1968, and in the Skyrme model, Witten 1983.
- **Reframing:** reading the rope's charge as the linking count *because* a whirl can move twist (a whirl test of which count survives); sorting matter as knots and forces as whirls on the same rope.
- **Not claimed:** that the electron's knot takes spin ½, that W and Z or the graviton come out right, or any derivation of ħ.

## Files

- `checks.py`, `checks_output.txt`, `results.json`, `figure_data.json`: the run and its saved results.
- `figure.py`, `figures/wh1_whirl.png`: the picture.
