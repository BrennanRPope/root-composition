# Does quantum need rotation, or i? A concrete test (Nov 29, 2026)

**Tree [3.1.12-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.1 Why quantum needs i

**Not versioned, not proved in Lean, not pushed.**

## The answer first

**Quantum needs rotation, but one rotation shared by every system, and a single shared rotation is exactly i under another name. A
separate rotation for each system is real quantum mechanics, and the 2022 network experiments rule that out.**

So the answer to "does quantum require rotation rather than i?" is **"same thing as i"**. The reframing is still useful for the paper:
it says *what* i is (one quarter turn that the whole world shares) and points at the one experiment that tests it.

**Does it open a lead?** Not a new one in physics. Every piece is published; the test reproduces it with only real numbers. What it
adds is a clean, checkable way to say the bridge paper's point, and it ties the theory argument in
[`../3_1_8__rotations-force-i/`](../3_1_8__rotations-force-i/) (every Hamiltonian must share one turn) to a measured number.

The question: "Would it be possible to frame all of quantum mechanics in a polar coordinate system?", "i is
only required because we're trying to look at the world in a rectilinear way", and "I think the real question is: does quantum
require rotation?" Then: "Let's make that a concrete test, because I think it would be really good for that paper."

Run: `python3 rotation_test.py` (about 45 seconds) → `results.json`, `output.txt`; `python3 figures.py` → `figures/r1`–`r3`;
`python3 checks.py > checks_output.txt`, **12/12 pass**.

Method: published work first. Anything not found in the sources is labelled *ours*.

---

## 1. Polar form: yes, quantum mechanics can be written with turns

![Three panels. Left: a wave as a length and an angle, with a turn J moving the angle. Middle: two systems whose turns agree, angles add 0.9 + 0.4 = 1.3. Right: turns opposite, angles subtract to 0.5.](figures/r1-polar-turns.png)

*r1. Left: Madelung's polar form. Middle and right: what happens when two systems each carry a turn of their own (ours, checks C2–C3).*

**Known.** Madelung (1926) wrote ψ = √ρ · e^{iS/ħ} and turned Schrödinger's equation into two real equations, one for the density ρ
and one for the phase S. Stueckelberg (1960) showed the whole theory can be written on real vectors, provided there is a real operator
J with J² = −1 that commutes with every observable. In that language i is never needed as a number; it is the quarter turn J.

**Check R1 (C1).** Take any real J with J² = −1 (we use a random one) and write the Hamiltonian with it. Real evolution
exp(−JHt) on real vectors matches complex exp(−iHt) to 10⁻¹⁴. So the polar picture holds for one system: the rectilinear i is
just the turn written in coordinates.

**Where it gets interesting: two systems.** If each system brings its own turn J_A and J_B, the pair has two turns. Their product
K = J_A J_B squares to +1 and splits the pair into two halves of equal size (C2):

- **K = −1, turns agree.** Turning A by 0.9 and B by 0.4 is one turn by 1.3. This half is ordinary complex quantum mechanics.
- **K = +1, turns opposite.** The same two turns give 0.5. This half behaves like A combined with the mirror image of B.

That split is standard algebra (ℂ ⊗_ℝ ℂ = ℂ ⊕ ℂ̄); the picture as two turns that can agree or disagree is *ours*. It is the whole
question in one line: **does nature tie every system's turn to one shared turn, or does each system turn on its own?**

## 2. The test: Renou's network game

![Network: Alice and Charlie each share a pair with Bob from two independent sources. Text: one shared turn scores 6√2, the complex value; a turn per system is real quantum theory, capped near 7.66.](figures/r2-network.png)

*r2. The game of Renou et al. (2021). Two sources that know nothing of each other; Bob makes a Bell measurement on his two halves.*

**Known.** Renou et al. (Nature 2021) found a three-party game where complex quantum mechanics scores 6√2 ≈ 8.49, while real quantum
mechanics, with the usual rule for combining systems and independent sources, can't pass about 7.66 (a numerical bound from their
relaxation method). Two experiments ran it in 2022:

- **Chen et al.** (superconducting qubits) scored **8.09 ± 0.01**, above 7.66 by 43 standard deviations.
- **Li et al.** (photons) used a related one-setting score W and measured 0.851 ± 0.022 against a real limit of 0.749 (4.7 standard
  deviations).

**What a "turn per system" theory is (ours).** Each system carries its own turn. Each source sets the turns of the pair it makes, in
either sector. Bob's measurement respects both of his turns. Nothing ties Alice's turn to Charlie's, because the sources are
independent. Every state and measurement in that theory is real, the state is a product over the two sources, and each party acts
only on its own pieces (check C11, errors 10⁻¹⁵). **So it is a special case of real quantum mechanics with independent sources, and
Renou's 7.66 applies to it.**

**What "one shared turn" is.** All four systems carry the same J. Section 1 already shows that this is complex quantum mechanics
with J in place of i.

## 3. The result

![Bar chart of the network score. Complex and one shared turn both 8.485. A turn per system: 5.657 natural, 6.828 best found. Lines at classical 6, real limit 7.66, complex 8.49. Chen et al. 2022 at 8.09.](figures/r3-scorecard.png)

*r3. Scores from `rotation_test.py`, with Chen et al.'s measured 8.09 on the same scale.*

| Theory | Score | Check |
|---|---|---|
| Complex quantum mechanics | 8.4853 = 6√2 | C4 |
| One turn shared by every system, real numbers only | 8.4853 = 6√2 | C5 |
| A turn per system, the complex strategy written with local turns | 5.6569 = 4√2 | C6 |
| A turn per system, best of 41 searches over Alice's and Charlie's measurements | 6.8284 = 4 + 2√2 | C7 |
| Any real local measurement (plain real QM, same states), best found | 6.8284 | C8 |
| Bounds | classical 6 · real ≈ 7.66 · complex 8.49 | |
| Experiment, Chen et al. 2022 | 8.09 ± 0.01 | |

**Why the per-system score drops.** In the complex strategy, Alice's third setting and three of Charlie's use the Y direction, the
one that needs i. With separate turns, the correlations that use Y average to zero between the two halves of each source, so those
terms are lost. Nothing in Alice's lab can tell which way Charlie's turn goes.

**Is the search any good?** The same search, started at random on the shared-turn state, finds 6√2 every time (C9). It found
nothing above 6.83 for separate turns. The search alone doesn't prove the maximum; the cap comes from section 2's containment and
Renou's bound.

## 4. What this means for the three questions

1. **"Can all of quantum mechanics be framed in polar coordinates?"** Yes. Madelung did it for wave functions; Stueckelberg did it for
   the whole theory with a real J. One reading worth putting in the paper (*ours*): for many particles Madelung's phase S(x₁, …, x_N)
   is **one angle for the whole configuration**, not one per particle. Polar form already uses a single shared turn.
2. **"i is only required because we look at the world in a rectilinear way."** Half right. The coordinates are a choice; you can drop
   the number i. You can't drop what i stands for: a turn that every system shares. A world of separate turns scores below 7.66,
   and the measured 8.09 is above it.
3. **"Does quantum require rotation?"** Yes, twice over, and both are already ours on file:
   - The Born square needs one turn that mixes readings, real or complex ([`../../3_2__spin-i-tie/3_2_5__born-needs/`](../../3_2__spin-i-tie/3_2_5__born-needs/), round 20).
   - Steady dynamics needs a quarter turn J with J² = −1, shared by every Hamiltonian ([`../3_1_8__rotations-force-i/`](../3_1_8__rotations-force-i/)).

   This test adds the third piece: the turn has to be shared across separate systems, and that is measured. A rotation that is the
   same everywhere and squares to −1 is i. **So "rotation, not i" and "i" are the same claim.**

**A sentence for the paper (suggested):** *Quantum mechanics does not need the number i; it needs one quarter turn that every system
shares. Writing that turn as a number gives i. Network experiments rule out the alternative in which each system turns on its own.*

## 5. The way out, and why it is still i

Real quantum mechanics can reach 6√2 if it drops the usual rule for combining systems: add one extra real "rebit" that every system
shares, and real theory copies complex theory exactly (McKague, Mosca and Gisin 2009; Aleksandrova, Borish and Wootters 2013, "a
universal rebit"). Finkelstein's comment on Renou and Hoffreumon and Woods (2025) make the same point: without the standard combining
rule, real quantum mechanics can't be falsified. In the language here, that universal rebit **is** the shared turn. So the loophole
doesn't separate rotation from i; it moves i into one global object.

## Assumptions

1. **The score.** We use Renou's CHSH3 combination, CHSH(1,2;1,2) + CHSH(1,3;3,4) + CHSH(2,3;5,6), with Alice relabelling her
   outcomes by Bob's result (signs read from the Bell states). We assume this is the same game as Renou's, so their 7.66 applies. Our
   complex value matches theirs (6√2), which supports this, but we did not re-derive 7.66.
2. **7.66 is numerical.** Renou et al. obtained it with a relaxation method; it is an upper bound to a stated precision, not a closed
   formula.
3. **Independent sources and the standard combining rule.** Both are the usual ones and both are assumptions of the experiments.
   Section 5 says what happens without the second.
4. **Our model is small.** Each party has one qubit's amplitudes and one turn plane (4 real dimensions). Renou's bound covers any
   dimension, so this only limits our search, not the conclusion.
5. **The search is a lower bound.** Alternating optimisation over Alice's and Charlie's measurements with fixed states and Bob's
   measurement. It shows typical values, not the maximum.

## Checks (`checks.py`, 12/12 pass)

| | Check | Result |
|---|---|---|
| C1 | One real turn reproduces complex evolution | error 9.7e-15 |
| C2 | Two turns split a pair into two equal sectors (agree, opposite) | [2, 2], exact |
| C3 | Phases add where turns agree, subtract where opposite | 1e-16 |
| C4 | Complex theory reaches 6√2 | 8.485281 |
| C5 | One shared turn, real numbers only, reaches 6√2 | 8.485281 |
| C6 | Turn per system, natural strategy, under 7.66 | 5.6569 |
| C7 | Turn per system, best found, under 7.66 | 6.8284 |
| C8 | Any real local measurement, best found, under 7.66 | 6.8284 |
| C9 | The search finds 6√2 when it is there | 8.4853 |
| C10 | Alice and Charlie act only on their own pieces | 8e-16 |
| C11 | The turn-per-system model is a real quantum network model | 9e-16 |
| C12 | No search result above the complex value | ok |

## Sources

- E. Madelung, "Quantentheorie in hydrodynamischer Form", Z. Phys. 40, 322 (1927; submitted 1926).
- E. C. G. Stueckelberg, "Quantum theory in real Hilbert space", Helv. Phys. Acta 33, 727 (1960).
- M. McKague, M. Mosca, N. Gisin, "Simulating quantum systems using real Hilbert spaces", Phys. Rev. Lett. 102, 020505 (2009).
- A. Aleksandrova, V. Borish, W. K. Wootters, "Real-vector-space quantum theory with a universal quantum bit", Phys. Rev. A 87, 052106 (2013).
- M.-O. Renou et al., "Quantum theory based on real numbers can be experimentally falsified", Nature 600, 625 (2021).
- M.-C. Chen et al., "Ruling out real-valued standard formalism of quantum theory", Phys. Rev. Lett. 128, 040403 (2022), arXiv:2103.08123 (score 8.09(1), from its Fig. 3).
- Z.-D. Li et al., "Testing real quantum theory in an optical quantum network", Phys. Rev. Lett. 128, 040402 (2022), arXiv:2111.15128.
- J. Finkelstein, comment on real-number quantum theory, arXiv:2103.12740.
- T. Hoffreumon, M. P. Woods, arXiv:2504.02808 (real quantum theory is not falsifiable without the tensor-product assumption).
- Ours, on file: [`../3_1_8__rotations-force-i/`](../3_1_8__rotations-force-i/) (one shared J from the energy-zero lever) and
  [`../../3_2__spin-i-tie/3_2_5__born-needs/`](../../3_2__spin-i-tie/3_2_5__born-needs/) (the Born square needs one mixing turn).

## Files

`rotation_test.py`, `results.json`, `output.txt`, `figures.py`, `figures/r1-polar-turns.png`, `figures/r2-network.png`,
`figures/r3-scorecard.png`, `checks.py`, `checks_output.txt`, `SHA256SUMS`.
