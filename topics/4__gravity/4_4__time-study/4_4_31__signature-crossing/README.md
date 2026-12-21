# One chain across the elliptic-to-hyperbolic line: does the phase stay finite, and what sits at the crossing?

**Tree [4.4.31-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · answers the "Signature and the i" test in [4.4](../README.md#the-map-angles-on-time) · builds on [0.1.9](../../../0__trunk/0_1_9__aggregate/README.md) and [3.1.1](../../../3__quantum/3_1__why-i/3_1_1__cayley-klein/README.md)

> **Names:** every step is a turn and a stretch; the turn's kind is elliptic, parabolic or hyperbolic by the sign of
> Δ = k² − 4d, and when the dials slide the kind belongs to each step. The "elliptic side" and "hyperbolic side" are the
> parts of a chain whose steps are of that kind. A hyperbolic turn is not a Lorentz boost unless the chain composes
> changes of frame, and here it doesn't (see the box below). "Chain" is
> the aggregate of [0.1.9](../../../0__trunk/0_1_9__aggregate/README.md). "Wall" is a zero of the generator 1 + kx + dx².
> See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

> **Not a signature in the dial's own geometry.** On this page the sign of Δ sorts how a wave behaves along one chain
> (oscillating against growing and decaying), which is the allowed and forbidden regions of one wave equation. It is not
> the signature of a spacetime: in de Sitter minisuperspace (step 7) the oscillating, elliptic side is the Lorentzian one,
> the reverse of the Cayley–Klein reading, where Δ < 0 is the Euclidean plane and Δ > 0 the Minkowski plane.

> **Parked area.** This touches Wick rotation, which is on [docs/PARKED-LEADS.md](../../../../docs/PARKED-LEADS.md). It
> does not reopen it: the result below is that the real dial crossing is a turning point, not a Wick rotation, which agrees
> with the checkerboard page ([3.1.2](../../../3__quantum/3_1__why-i/3_1_2__checkerboard/README.md)).

**Dec 19, 2026.** The time study left one test open on its "Signature and the i" row: compose the helix across a sign change
of the dial and see whether the phase stays finite. **It does, for every chain, and the crossing has a name: it is a turning
point.** A chain whose dial slides steadily from elliptic turns (Δ < 0) to hyperbolic turns (Δ > 0) is, in the small-step limit, Airy's equation. On the elliptic side
its state winds (a phase); on the hyperbolic side it stops winding and splits into one growing and one decaying part (the two null
directions); at the crossing the winding phase is finite and hands over with the known π/4, an eighth of a full turn. Nothing
here is new physics: the same crossing is the Lorentzian-to-Euclidean boundary of the simplest quantum-cosmology model (de
Sitter minisuperspace, Hartle–Hawking 1983, Vilenkin 1982–84). What is ours is the placement, a finite whole-step version of
it, and the finite-step offsets measured in the chain's own steps.

Checked: 10 of 10 checks (`checks.py`, output in [`checks_output.txt`](checks_output.txt), numbers in `results.json`; sympy
exact, mpmath for Airy; about 2 seconds). Picture: `figures.py` → `figures/`. **No Lean yet** (see Next steps).

![Panel (a): the (k, d) plane with the parabola Δ = 0; the chain runs straight down k = 0 from elliptic into hyperbolic turns. Panel (b): the chain's state oscillates on the elliptic side and, past the crossing, one start decays and the other grows; dashed curves are Ai and Bi. Panel (c): the state winds round in a loop, then runs straight out once the dial is past the line.](figures/sc1_chain_across_the_line.png)

*sc1. (a) The chain's path on the dial plane. (b) The chain's own steps (solid) against Airy's two solutions (dashed).
(c) The state itself: it winds while the steps are elliptic turns and runs straight out once they are hyperbolic turns.*

## The question, and the two tests left from earlier work

Earlier work on this line (Nov 25–28) found that k is one Cayley–Klein label at a time ([3.1.1](../../../3__quantum/3_1__why-i/3_1_1__cayley-klein/README.md)),
that "Wick rotation" is the right word only at k = 0 while in general the sign of Δ decides angle against size, and that
reflection positivity holds on one side of the dial only ([3.1.9](../../../3__quantum/3_1__why-i/3_1_9__reflection-positivity/README.md)). Two tests were left:

- **(a) Hawking temperature from a Wick-turned helix.** Already done: [4.4.2](../4_4_2__one-equation/README.md) O6–O7 and
  [4.5.1](../../4_5_1__bridges-study/README.md) B5 give T = ħc³/(8πGMk_B) from a smooth Euclidean horizon. Not redone here.
- **(b) Signature change along one chain.** Still open. The time study's row asks: compose the helix across a sign change of
  the dial and see whether the phase stays finite. This page does that.

The dial is the pair rule of [0.1.9](../../../0__trunk/0_1_9__aggregate/README.md): the state is re + im·ε with
ε² = k·ε − d, and each element a multiplies it by 1 + a·ε. Here, for the first time, the dials may change from one step to
the next, so a single chain can start among elliptic turns and end among hyperbolic turns.

## What came out, step by step

**1. Each step's kind is one global expression (C1, C4).** Written as a 2×2 map on (re, im), one step has determinant
1 + ka + da² (the generator) and

> trace² − 4·det = a²·Δ.

Equation view: the step's discriminant is the dial's discriminant times a². Shape view: a step's turn is elliptic, parabolic or
hyperbolic exactly as its dial is; no split by size of a is needed, and two steps on one dial keep the kind (Δ·(a ∘ b)², C4). This is
known (the Killing form of the generator, [7.1.3](../../../7__pure-math/7_1_3__groups-lie/README.md)); it is the starting fact.

**2. Turn steps never stop a chain (C2).** Completing the square,

> 4d·(1 + ka + da²) = (2da + k)² − Δ.

Equation view: on the elliptic side Δ < 0 forces d > 0, so the right side is a square plus a positive number and the generator
can never be zero. Shape view: an elliptic turn's unit curve is an ellipse with no asymptotes, so no slope is a wall. On the hyperbolic
side the generator vanishes at exactly two slopes (one of them at infinity when d = 0), the null directions (the speed limit in the relativity reading). One
argument covers the whole plane.

**3. The chain's size never notices the crossing (C3).** For three steps with three unrelated dials, the determinant of the
chain is the product of the three generators. Equation view: det is multiplicative, whatever the dials. Shape view: the state
is a point of the projective line carried by area-scaling maps; it reaches (0, 0) only if some step lands exactly on a null
slope. So **the phase stays finite** across Δ = 0 for every chain whose steps avoid the walls, and elliptic steps never meet one.
This answers test (b) as posed.

**4. What happens at the crossing (C5, C6).** Taking the centred dial k = 0 (a chain with constant k reduces to it by the
Möbius change of variable of 3.1.1; a chain whose k also slides is not covered, see Next steps), let d slide from +1 to −1. Exact rational chains (15 of them, three slide speeds, five starts) never reach (0, 0);
they wind on the elliptic side, and past the crossing the slope changes sign at most once more. The reason is one line (C5): with
d ≤ 0 and a ≥ 0 every entry of the step's matrix is ≥ 0, so the positive and negative quadrants are kept. Each contains
the step's growing null direction (re = √(−d)·im), and the state is drawn toward it. Equation view: no minus sign is left
to turn the state. Shape view: the helix seen end-on stops circling and runs straight out toward the growing null
direction, which itself moves as d slides (panel c).

**5. The crossing is a turning point (C7).** In the limit of small steps the chain's pair obeys im″ = −d·im. With the dial
sliding at a steady rate, d = −g·t, that is Airy's equation im″ = g·t·im, the textbook equation at a classical turning
point. The chain's own steps follow Airy's Ai and Bi across the crossing (panel b), with an error that falls in step with
the step size (0.09 at a = 0.01, 0.021 at a = 0.0025: first order).

**6. The quarter at the crossing (C8, C9).** Write s = −g^(1/3)·t for the distance into the elliptic side. There the accumulated
phase is ζ = (2/3)·s^(3/2), finite at the crossing (it starts there at zero). The decaying solution on the hyperbolic side fixes
the elliptic-side phase: its n-th winding sits at ζ = (n − 1/4)·π, an eighth of a full turn short, the π/4 of the WKB (JWKB)
connection formula (known: Jeffreys 1924; Wentzel, Kramers and Brillouin 1926; each simple turning point adds 1 to the
Maslov index). Measured in the chain's own steps (C9), the offset is −0.218 at a = 0.01 and −0.244 at a = 0.0025: it
converges to the smooth value −1/4 at first order, as expected, since at k = 0 the chain is the forward Euler scheme for
Airy's equation. The finite-step offsets are the chain's own; the quarter is the limit.

**7. Where this crossing already lives in physics (C10).** In de Sitter minisuperspace the wave function of the universe
obeys ψ″ = (R² − H²R⁴)·ψ, with R the scale factor (R, not a, since a is the chain's element on this page). Read as a chain,
its dial is d(R) = H²R⁴ − R², which crosses zero once for R > 0, at R = 1/H, with nonzero slope 2/H: a single clean
crossing (it also touches zero at R = 0 without crossing). For R > 1/H it is on the elliptic side (oscillating, the Lorentzian
universe); for R < 1/H on the hyperbolic side (growing or decaying, the Euclidean region). The two standard boundary conditions
differ exactly in which mix of the two hyperbolic-side parts the chain carries: Hartle–Hawking is real and Ai-like (it dies away
from the crossing into the hyperbolic side, so it grows with the scale factor toward R = 1/H), and Vilenkin's has only an
outgoing wave on the elliptic side (Ai + i·Bi-like).

## The misses and limits, kept

- **The step is not a pure turn.** Each elliptic step has determinant 1 + d·a², slightly above 1, so the state swells a
  little along the elliptic side. That is why the chain matches Airy only to first order (C7). It is the chain as the axioms
  give it; a normalised step would match better but would be a different chain.
- **A hyperbolic turn here is not a Lorentz boost.** In the minisuperspace reading the hyperbolic side of the dial is the
  *Euclidean* region and the elliptic side is the *Lorentzian* one, the opposite of what "boost" for the hyperbolic kind
  would suggest; this is why the repo names the kinds elliptic, parabolic and hyperbolic turn.
  3.1.1 already warned that k labels whatever motion the chain composes; this is a sharp case of it.
- **No bridge is shown.** The crossing joins an oscillating phase to a growth-and-decay pair. That is the same structure on
  both sides in quantum tunnelling and in quantum cosmology, both known. Nothing here unifies quantum theory and gravity.
- **Test (a) was not redone**, since it is on 4.4.2 already.

## Assumptions

- The chain is the pair rule of 0.1.9 with dials allowed to change per step; the chain itself is axiom 1's operation on the
  two dials (docs/AXIOMS.md), with one extension: the dial may change from step to step.
- Steps 4–6 use the centred dial k = 0. A chain with constant k reduces to it by the Möbius change of variable of 3.1.1
  (only κ = −Δ/4 is invariant), cited, not re-checked here. When k changes from step to step the change of variable changes
  too and does not cancel, so that case is not covered.
- Steps 5–6 compare the chain with Airy functions in floating point (mpmath, 30 digits); only C1–C6 and C10 are exact.
  Step 6's offsets are measured at two step sizes; their limit −1/4 follows from Euler convergence, not proved here.
- Step 7 uses the minisuperspace equation in units with its constants set to 1; it is a reading of a known model, not a
  derivation of it from the axioms (unproven, in the repo's labels).

## Known vs new

| Claim | Status |
|---|---|
| trace² − 4 det = a²Δ; kind of a step from the sign of Δ | known (Killing form; Möbius classification) |
| Completing the square: elliptic steps have no wall | known (elementary) |
| det of a chain = product of generators, any dials | known (multiplicativity of the norm) |
| Quadrants kept on the hyperbolic side; at most one more sign change; the state drawn toward the growing null direction | known (discrete Sturm non-oscillation) |
| Slow dial slide = Airy equation in the small-step limit; π/4 at the crossing | known (Airy 1838; WKB connection formula: Jeffreys 1924, Wentzel, Kramers, Brillouin 1926; Maslov) |
| de Sitter minisuperspace has one simple crossing at R = 1/H | known (Hartle–Hawking 1983; Vilenkin 1982–84) |
| The time study's signature test, answered: one chain across Δ = 0 is a turning point, finite throughout | ours (placement) |
| The chain's offsets converge to −1/4 | known in the limit (forward Euler convergence); ours: the finite-step offsets, −0.218 at a = 0.01 and −0.244 at a = 0.0025 |

## Does it open a lead?

**Yes, a modest one, and it is not the quantum-gravity bridge itself.** The crossing is fully known mathematics, so on its
own it adds no physics. What it could become is a finite, choice-free model of a signature change: every object above is a
whole-step chain with exact rational states, so the winding count, the at-most-one-more-winding rule and the kept quadrants are all
statements that could be proved in core Lean with the library's `constructive_ring`, with no real numbers.

The sharper opening is a question the literature argues about: **which boundary condition does the chain pick?** Hartle–Hawking
and Vilenkin choose different mixes of the two hyperbolic-side parts, and the choice is still debated. The repo has rules of its
own that could choose (the append-only log and the sign of E that sets the arrow, [4.4.30](../4_4_30__append-only-from-axioms/README.md)).
If those rules force one mix without being tuned to, that would be a result worth having; if they can't choose, that bounds
the operation, which is also worth keeping.

## Next steps

1. Prove C3 and C5 in core Lean next to `Lean_0_1_9__Aggregate.lean` (det of a mixed-dial chain; quadrant kept for
   d ≤ 0, a ≥ 0; at most one more sign change), choice-free.
2. State the winding count in whole numbers (sign changes of re) for a rational chain, with an explicit bound on its offset
   from −1/4 in terms of the step a. That bound, not the limit, is where something of the chain's own would start.
3. Check a chain whose k slides as well as d, which the change of variable to k = 0 does not cover.
4. Ask the boundary-condition question above: run the chain from the hyperbolic side under the append-only rules and see which
   mix survives.
