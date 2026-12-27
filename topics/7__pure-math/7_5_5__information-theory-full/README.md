# Information theory through the circle operation: the full pass

**Tree [7.5.5-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.5 Discrete maths and information

> **Names:** some words or symbols on this page (rung, Tsallis q) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

Page: [index.html](index.html) (self-contained). Checks: checks.py → checks_output.txt (28/28 pass). Lean: [Lean_7_5_5__InformationFull.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_5_5__InformationFull.lean) (compiles clean), lean/README.md.

Builds on information-theory ([page copy](../7_5_4__information-theory/index.html), Lean_7_5_4__InfoFused.lean), entropy-noise ([page copy](../../3__quantum/3_5_2__entropy-noise/index.html)), quantum-noise ([page copy](../../3__quantum/3_5_1__quantum-noise/index.html)), thermodynamics ([page copy](../../5__fields/5_2_1__thermodynamics/index.html)), q ([page copy](../7_4_4__q-across/page/index.html)), and the measure-probability page of this pass (its E[X ∘ₖ Y] = EX ∘ₖ EY engine).

## Findings
- Grafting a D-ary decision tree onto every leaf of another composes question counts by the dial with k = D − 1; leaves are the lift; the depth-n complete tree asks [n]_D questions (q = D). Counts classical; reading ours. Binary case proved on real trees in Lean.
- Tsallis q-log is the dial's logarithm: ln_q(xy) = ln_q x ∘ₖ ln_q y, k = 1 − q_T (Tsallis index q_T); e_q is its inverse (Tsallis 1988/1994).
- Tsallis' pseudo-additivity = "expectation passes through the dial" applied to q-surprise; one Lean lemma states the shared algebra for Tsallis (k ≠ 0, met by q-logarithms with whole-number exponents); as written, its Shannon corner (k = 0) and the Sharma–Mittal lemma for k ≠ 0 hold only for trivial functions over fractions, and restating them is open. Correlation adds exactly k·Cov. Proof route ours.
- Conventions: the q-number base k + 1 = 2 − q_T, which is Tsallis' known additive duality q ↔ 2 − q, i.e. the dial's sign flip.
- Sharma–Mittal H_{α,β} (1975) = Rényi_α pushed through the dial's exponential, composes by k = 1 − β; Tsallis is β = α, Landsberg–Vedral β = 2 − α.
- Any binary channel: the crossover sum a + b chains by the union rule (det multiplies); BSC and Z-channel are special cases.
- Dropped: the q-exponential as a rung flow (half-steps match e^x − 1 through x², fail at x³: 1/8 vs 1/6).

## Verdict
No new lead on its own merits; the pass explains where each weight comes from and makes information theory a derived branch of the measure picture. Worth revisiting only if a bent landscape law describes a real coding cost.

Polish (Nov 26): the Z-channel cascade capacities in check 7 (bounded search at xatol 1e-5) re-maximised to 1e-14 and checked against the closed form log₂(1 + (1−p)p^(p/(1−p))), p = 1 − 0.7ⁿ: confirmed 0.504, 0.314, 0.206, 0.138, 0.094, 0.065 (largest error 2×10⁻¹² bits before, 2×10⁻¹⁶ after), under 0.01 s; `polish.py`, `polish_output.txt`.

## The one-time pad and the wall (Dec 17, 2026)

The mathematics of secret information, in one picture.

![pad and wall](secret_wall.png)

A one-time pad hides a message by composing it with a key picked evenly at random and used once (Vernam 1917); it is
perfectly secret on any finite group (Shannon 1949). On the numbers mod a prime p with k ≠ 0, the slope view
a ↦ 1 + k·a turns ∘ₖ into multiplication mod p, so a ∘ₖ pad is a multiplication pad (grade: same thing, see
[ANALOGY-GRADES.md](../../../docs/ANALOGY-GRADES.md)). Every row of the table (left) is a reshuffle, so a known key
can be undone, except the wall a = −1/k, which absorbs every key. That leaves p − 1 keys for p messages, one short of
Shannon's key-count bound, and the picture shows where the bound bites: an ordinary message spreads evenly (middle),
the wall always comes out as itself (right). With messages spread over all p values the eavesdropper learns exactly
"is it the wall?", the binary entropy of 1/p (0.592 bits at p = 7). Mod p, only k = 0 (plain addition, no wall)
hides every message. Key exchange and secret sharing transfer unchanged through the same slope view, so they add
nothing. Not a lead: a bounding picture of where the operation keeps information and where it doesn't.

Checks and figure: `secret_wall.py` → `secret_wall_output.txt`, `secret_wall.png` (p = 7, k = 1).

**Assumptions.** Messages and keys mod a prime p, keys even and used once; checked by script for p = 7, k = 1 only,
not proved in Lean.

**Known vs new.** Known: Vernam (1917), Shannon (1949) perfect secrecy and the key-count bound. The wall-as-leak
reading through the dial is ours as a picture only; the fact is Shannon's bound on a group with one absorbing element.
