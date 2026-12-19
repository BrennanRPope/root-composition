# The last door: if the forces meet, can gravity pin the 0.019? (Nov 28, 2026)

**Tree [4.4.1.2-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: tests the last door from
`../4_4_1_1__fix-coupling/`: gravity can't pin the strong coupling (0.019 at Planck) directly, but if extra matter makes the three forces
meet, a value pinned for the one unified coupling would pass down to the strong force, and from there to gravity's weakness (`../`).

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) fm1, fm2. Hashes: [`SHA256SUMS`](SHA256SUMS).
One loop throughout; the extra matter is the supersymmetric partners, switched on at 1 TeV (a choice).

## The result first

**The door opens, but only by choosing. With supersymmetric partners the forces meet, and a whole chain then runs from gravity's
fixed point down to gravity's weakness. But gravity can pin the unified coupling only if the unified theory has extra matter, and
then every amount of matter works with its own gravity strength. Two knobs for one target, so the 0.019 is traded, not predicted.**

1. **The forces meet (E1).** With the partners from 1 TeV, the three couplings meet at 1.0 × 10¹⁶ GeV with 1/α ≈ 26 (the strong
   line 0.6 off at one loop). Known (Amaldi, de Boer, Fürstenau 1991).
2. **Back down (E2).** Running the meeting value back down gives α_s(M_Z) = 0.110 against 0.118 measured. Two loops and mass
   thresholds are known to move it up; not redone here.
3. **The simplest version is shut (E3).** Minimal supersymmetric SU(5) antiscreens (b = +3), so with gravity's known sign it runs
   to zero above Planck and its value stays free: the same sign rule as `../4_4_1_1__fix-coupling/` A2.
4. **More matter opens it (E4).** Every amount of extra matter from b = −1 to −22 lets gravity pin the unified coupling, each with
   its own gravity strength f (0.003 to 1.7). Below b ≈ −22.9 the coupling blows up before Planck.
5. **Count the knobs (E5).** Matter content, gravity's strength and the partners' mass are choices; the target is one number. Same
   lesson as the clock dial in `../../../4_3__newton-g/`.
6. **The chain is sharp (E6).** Feeding the one-loop value 0.110 through the strong force's wall gives a proton 0.65 times as heavy
   and α_G 0.42 times the measured value: a 7% change at the Z moves gravity's weakness by more than a factor of 2.

## Does it open a lead?

**Not a lead toward deriving G.** The chain itself is real and complete: gravity's fixed point → unified coupling → the three forces
→ the strong force's wall at −1/k → the proton → gravity's weakness (fm2). But each orange link is a choice, and nothing in the axioms
picks the matter content or gravity's strength. What would turn it into a lead: a reason for one specific amount of matter (a fixed
b), or a computed value of f. Then the chain would predict α_s and gravity's weakness with nothing fitted. Neither exists here.

What stands from the three G rounds together: G's weakness is set by one pure number, gravity can pin couplings only on one side
of a sign, and the operation gives that pinning its one-equation form. That is a clean picture of where G's size comes from in known
physics. It doesn't derive it.

## Pictures

![fm1](figures/fm1_meeting_door.png)

*fm1. a: with partners (solid) the three forces meet near 10¹⁶ GeV; without them (dotted) they miss. b: the gravity strength f
needed to pin the unified coupling, for each amount of extra matter b. Red: antiscreening, gravity can't pin (minimal SU(5) at
b = 3). Gray: the coupling blows up before Planck.*

![fm2](figures/fm2_chain.png)

*fm2. The whole chain from gravity's fixed point to gravity's weakness. Orange links are choices (knobs), green known, blue the
law's check from `../`, magenta our helix reading.*

## Checks

| # | Check | Result |
|---|---|---|
| E1 | with partners from 1 TeV the forces meet at 1.0 × 10¹⁶ GeV, 1/α ≈ 26 | pass |
| E2 | back down: α_s(M_Z) = 0.110 at one loop (0.118 measured) | pass |
| E3 | minimal SUSY SU(5): b = 15 − 12 = +3, antiscreening, gravity can't pin | pass |
| E4 | b from −1 to −22 all work, each with its own f; floor b ≈ −22.9 | pass |
| E5 | knobs (b, f, partner mass) outnumber the one target | pass |
| E6 | 0.110 through the wall: proton ×0.65, α_G ×0.42 | pass |

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Couplings meet with supersymmetric partners | known | Amaldi–de Boer–Fürstenau 1991 |
| Minimal SUSY SU(5) is asymptotically free (b = 3) | known | standard group theory |
| Gravity pins couplings that screen, not ones that antiscreen | known | Eichhorn–Held and others (`../4_4_1_1__fix-coupling/`) |
| The full chain ending at the strong force's wall read as −1/k | **our reading, from `../`** | E6, fm2 |
| Fixing b or f from the axioms | **open, not found** | — |

Not a unification.
