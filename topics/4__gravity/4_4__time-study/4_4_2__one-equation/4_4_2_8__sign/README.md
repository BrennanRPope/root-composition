# Are the sign of k and the sign of E the same fact? (Nov 28, 2026)

**Tree [4.4.2.8-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** A follow-up (Nov 28) from `../` (one
equation, 1 + k·A = exp(−k·E·t/ħ)). That page found the arrow's direction comes from E ≥ 0, while `../../../4_5_1__bridges-study/horizon-inside/`
put it in the sign of k. This page asks whether those are two facts or one.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** (seconds; numpy, sympy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/sg1_one_sign.png`](figures/sg1_one_sign.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**They are one fact. The operation with −k is exactly the operation with k after flipping the sign of every step (S1), and a step is
−E·dt/ħ, so flipping k is flipping E. Only the sign of k·E means anything.** What the operation still can't supply is the physical part:
the energy levels have to stop on one side (S3). Once they do, the side they stop on and the sign of k together give the arrow.

1. **One sign, not two (S1).** −((−a) ∘ₖ (−b)) = a ∘₋ₖ b exactly. In the lift, flipping any two of k, E and t changes nothing.
2. **Which pairs give an arrow (S2).** On oscillator levels (bounded below), imaginary time settles onto the ground state for
   k > 0 with E ≥ 0 (overlap 0.9999999), and identically for k < 0 with E ≤ 0. The mixed pairs blow up (gain 10¹³⁷ by τ = 8).
3. **The real requirement (S3).** With levels running both up and down, both signs of k blow up: no arrow at all. So the operation
   needs one outside fact, that energy stops on one side (stable matter). Calling that side "positive" and k "positive" is then
   one choice, not two.
4. **The horizon agrees (S4).** With s = sign(k·κ), the light-ray coordinate falls to the horizon for s > 0 (black hole) and runs
   away for s < 0 (white hole); s → −s is exactly t → −t. That matches horizon-inside H4 and H6.
5. **The helix (S5).** A negative-energy helix is the positive one run backward in time: it winds the other way round the same
   axis −1/k. That is the known Stueckelberg–Feynman reading of antiparticles.
6. **Temperature (S6).** The horizon's Boltzmann weights add up (to 1/(2 sinh ½) for the oscillator) only for the settling sign;
   for the other they grow without bound, so no temperature exists.

![sg1](figures/sg1_one_sign.png)

*sg1. A: the four sign pairs on oscillator levels; the two green ones settle and are the same chain. B: why levels must stop on one
side; a level with k·E < 0 always explodes. C: the helix for positive energy (magenta) and negative energy (blue dashed), the same
helix run backward, round the same axis −1/k.*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Energy bounded below (the spectrum condition) is needed for a stable quantum theory and fixes which way imaginary time settles | known | Wightman axioms; standard |
| Negative energy forward = positive energy backward (antiparticles) | known | Stueckelberg 1941; Feynman 1949 |
| Black and white holes are time reverses | known | standard GR |
| k → −k is the operation's own symmetry a → −a, so the sign of k and the sign of E are one sign | **new here** (a short, exact fact about the operation) | tested here; elementary, likely noted for x + y + kxy somewhere, not searched further |

## Does it open a lead?

**It closes a question more than it opens one.** The arrow's direction is now fully accounted for in the operation's terms: one sign,
k·E, plus one physical fact the operation doesn't give, that energy stops on one side. "Why is k positive?" (from horizon-inside) and
"why is energy bounded below?" are the same question. The operation can't answer it alone; stability of matter does. The remaining
outside input on the one-equation page is G.

Not unification.
