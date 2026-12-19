# Can anything fix the strong coupling at the Planck scale? (Nov 28, 2026)

**Tree [4.4.1.1-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: chases the lead from `../`
(gravity's weakness): α_G = 5.9 × 10⁻³⁹ traces to one pure number, the strong coupling at the Planck scale, α_s ≈ 0.019. A pure
number is the kind of thing a dial could fix. This round tests the one known mechanism that fixes gauge couplings at Planck:
asymptotically safe gravity, which adds −f·g to every gauge coupling's running, with the same f for every force (f > 0 in the
literature: gravity antiscreens).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) fc1, fc2. Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**No: in its known form the lead closes. Gravity fixes hypercharge at the Planck scale but leaves the strong coupling free, because
of a sign. Two things from the axioms are worth keeping: gravity turns every coupling's lift into the one-equation exponential, and
which coupling gets fixed follows the same one-sign rule as the sign test.**

1. **Gravity gives the couplings the one-equation form (A1).** With gravity's term, the coupling's steps still compose by a ∘₁ b,
   and the lift becomes 1 + A = e^(2f·s). Without it the lift is a straight line that hits −1/k at a finite scale (the strong
   force's wall, `../`); with it −1/k becomes a fixed point that is only approached, never reached.
2. **The sign decides (A2).** A coupling settles at a fixed value only when gravity's sign is opposite its own screening sign. With
   gravity's known sign, only hypercharge settles. The weak and strong couplings run to zero, so their Planck values stay inputs.
   That is the same shape as the sign test (`../../4_4_2__one-equation/4_4_2_8__sign/`): only one pairing of signs settles.
3. **One number fixes hypercharge (A3).** Hypercharge sits exactly at gravity's fixed point if f = 0.0098 (0.0095 with the reduced
   Planck mass). Known mechanism (Eichhorn–Held and coworkers).
4. **A near miss, flagged (A4).** The strong force would need |f| 8–16% larger than hypercharge's, and of the opposite sign. The gap
   moves with which Planck mass you pick, so it's numerology, not evidence.
5. **What's left (A5, A6).** The only remaining door is a tie between the forces: if the three couplings met at one scale,
   hypercharge's gravity-fixed value would pass to the strong force and fix 0.019. In the Standard Model the three lines never meet
   (closest gap 3.6 in 1/α near 10¹⁴ GeV). Extra matter, such as supersymmetry, makes them meet; that is known and outside the operation.

## Does it open a lead?

**Not on its own merits.** The question "can a dial fix 0.019?" gets a clear no from the one mechanism known to fix couplings at
Planck, and the reason (a sign) is solid, not a truncation detail. What the round adds is a cleaner picture, not a new number:
gravity is what turns a coupling's straight-line lift into the operation's exponential, and the sign rule that picks the arrow also picks
which force gravity can pin. The tie-between-forces door is open but rests on new particles, not on the operation.

## Pictures

![fc1](figures/fc1_above_planck.png)

*fc1. a: above Planck with gravity on, hypercharge (green) stays at its fixed point; weak (orange) and strong (blue) fall toward zero,
so their Planck values are free. b: gravity off, the lift is a straight line that hits −1/k (a wall); gravity on, it is the
one-equation exponential that never reaches it.*

![fc2](figures/fc2_signs_and_tie.png)

*fc2. a: the gravity strength f each force would need to sit at a fixed point; only hypercharge needs the known sign. b: the three
couplings in the Standard Model (1/α against scale) never meet, so hypercharge's value can't pass to the strong force.*

## Checks

| # | Check | Result |
|---|---|---|
| A1 | with gravity, steps compose by a ∘₁ b and the lift is e^(2f·s) (symbolic) | pass |
| A2 | fixed point needs sign(f) = −sign(b); with f > 0 only hypercharge settles | pass |
| A3 | hypercharge fixed point at its measured value: f = 0.0098 (0.0095 reduced) | pass |
| A4 | strong would need |f| ×1.08–1.16 and opposite sign; scale-dependent | pass |
| A5 | with that f, weak and strong run to zero above Planck | pass |
| A6 | SM couplings never meet: closest gap 3.6 near 2 × 10¹⁴ GeV | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Gravity adds −f·g to every gauge coupling, same f, f > 0 | known | Robinson–Wilczek 2006; Eichhorn, Held, Pawlowski and others |
| Gravity fixes hypercharge at Planck, leaves non-Abelian couplings free | known | Eichhorn–Held 2017–18; reviews 2018, 2026 |
| SM couplings don't meet; supersymmetry makes them meet | known | Amaldi–de Boer–Fürstenau 1991 |
| Gravity's term turns the lift into the one-equation exponential | **our reading in the operation, checked here** | A1 |
| Which force gets fixed follows the one-sign rule of the sign test | **our reading in the operation** | A2, `../../4_4_2__one-equation/4_4_2_8__sign/` |

Literature found by search, Nov 28 (abstracts and summaries, not read in full): arXiv 1709.07252, 1803.04027, 1810.07615, 2311.16066. Not a unification.
