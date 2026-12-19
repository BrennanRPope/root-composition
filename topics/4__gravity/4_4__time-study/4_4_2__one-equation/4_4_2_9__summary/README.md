# The one equation, all seven rounds on one page (Nov 28, 2026)

**Tree [4.4.2.9-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Nov 28: pulls the seven rounds of `../` into one
picture-led page. Every number here comes from the rounds' own checks; nothing new is claimed. **44 of 44 checks pass** across
the seven rounds (counts read from each round's `checks_output.txt` by [`figures.py`](figures.py), saved in
[`summary.json`](summary.json)). Time-helix drawing: [`helix_figure.py`](helix_figure.py) → th1. Equation in math type: [`eq_figure.py`](eq_figure.py) → eq1. **New to the equation? Start with the step-by-step [explainer](EXPLAINER.md).** Hashes: [`SHA256SUMS`](SHA256SUMS).

## In plain sentences

There is one equation, the operation's own lift written as an exponential: **1 + k·A = exp(−k·E·t/ħ), with k = e^{iθ}**. The point −1/k
is where the left side is zero, the one value an exponential never takes. That single point does five jobs: it is the arrow of
time, the speed of light, the Wick switch, the Hawking temperature, and full decoherence. The same equation gives the quantum
helix, quantised levels, superposition as a sum over histories, the Born square and horizon entanglement. What it can't give is
G, the sizes of ħ, c and m, stable matter, how strongly records form, and a blank past.

![eq1](figures/eq1_one_equation.png)

$$1 + k\,A \;=\; \exp\!\left(-\,\frac{k\,E\,t}{\hbar}\right),\qquad k = e^{i\theta}$$

*eq1. The one equation in mathematical type, with what A is and where the jobs come from. Drawn by [`eq_figure.py`](eq_figure.py).*

### What A is

$A$ is the running total of everything that has happened up to time $t$, combined by the operation. It starts at $A = 0$ and each tick
of time $\Delta t$ composes in one more step:

$$A = a_1 \circ_k a_2 \circ_k \cdots \circ_k a_n,\qquad a \circ_k b = a + b + k\,a\,b,\qquad a = \frac{1}{k}\left(e^{-kE\,\Delta t/\hbar} - 1\right),\qquad t = n\,\Delta t .$$

The operation adds steps inside $A$; the lift $1 + kA$ on the left just multiplies, $(1 + ka)(1 + kb) = 1 + k\,(a \circ_k b)$.

**A in standard physics.** At $k = i$ the left side is the familiar way of writing a scattering matrix, $S = 1 + iT$, so $A$ is
the T-matrix, the "something happened" part. The circle $|A + 1/k| = 1/|k|$ that the time helix winds round is the known
unitarity (Argand) circle; amplitudes that lose some of what comes in sit inside it, and total absorption ($S = 0$) sits exactly
at its centre, $A = -1/k$. Known: $S = 1 + iT$ and the Argand circle are textbook scattering theory. New here: taking the way $A$
combines as the operation itself and tying every job to the point $-1/k$. Checked by the asserts in
[`eq_figure.py`](eq_figure.py) (200 random partial waves).

![sm1](figures/sm1_one_equation_summary.png)

*sm1. Centre: the equation and its point −1/k. Top: the five jobs (green, each known physics; tying them to one point is new here).
Bottom left: what the operation gives for quantum mechanics (blue, checked). Bottom right: what still comes from outside (orange).
Far right: checks by round.*

## The time helix, drawn as the operation's own chain

![th1](figures/th1_time_helix_chain.png)

*th1. A: start at the identity 0 and compose one fixed step a again and again by the operation, x → x ∘ a = x + a + k·x·a, with
k = i (24 steps per turn, 3 turns shown). Laid out along time, the dots wind round a straight line, and that line is the point −1/k
carried along in time: every dot stays exactly 1/|k| from it (largest error 4 × 10⁻¹⁶). After one turn, h/E (h/mc² for a mass at
rest), the chain is back at 0. B: looking down the axis, in the lift plane 1 + k·A where −1/k sits at 0. At θ = 90° the chain circles
−1/k forever (the helix); tilt k to 60° and it spirals in; at 15° it falls straight in (the Wick side). Drawn by
[`helix_figure.py`](helix_figure.py), which checks both facts before drawing.*

## The seven rounds, one picture each

| Round | Question | Answer | Checks | Picture |
|---|---|---|---|---|
| [`../`](../README.md) | One equation for the four jobs? | Yes: 1 + k·A = exp(−kEt/ħ); i, c, ħ and mass sit in it naturally | 10/10 | oe1, oe2 |
| [`../4_4_2_8__sign/`](../4_4_2_8__sign/README.md) | Are the signs of k and E one fact? | Yes; only k·E counts, and the arrow needs energy to stop on one side | 6/6 | sg1 |
| [`../4_4_2_5__quantum/`](../4_4_2_5__quantum/README.md) | More quantum? | Levels (the helix closes), interference, Hawking heat as entanglement | 7/7 | qt1 |
| [`../4_4_2_1__adding/`](../4_4_2_1__adding/README.md) | Does the two-axis helix force adding? | Yes; the lift 1 + k·a already is a sum over histories; order adds cancelling | 5/5 | ad1 |
| [`../4_4_2_2__born/`](../4_4_2_2__born/README.md) | Does the operation force the Born square? | Yes, once a step mixes the readings (the operation's single k = −2 step is enough): only q = 2 keeps total odds at 1 | 5/5 | bn1 |
| [`../4_4_2_3__decohere/`](../4_4_2_3__decohere/README.md) | When do histories stop adding? | When they leave records; overlaps compose at k = −1; overlap 0 is −1/k | 5/5 | dc1 |
| [`../4_4_2_6__record-arrow/`](../4_4_2_6__record-arrow/README.md) | Do records form only along the arrow? | No; they point away from a blank moment both ways; the arrow needs a blank past | 6/6 | ra1 |

![oe1](../figures/oe1_one_equation_four_jobs.png)
*oe1. The helix round its axis −1/k, the Wick switch, the speed limit, and the smooth loop round a horizon.*

![sg1](../4_4_2_8__sign/figures/sg1_one_sign.png)
*sg1. Only k·E matters; the negative-energy helix is the positive one run backward round the same axis.*

![qt1](../4_4_2_5__quantum/figures/qt1_more_quantum.png)
*qt1. Levels from closing the helix, interference from adding, horizon heat from hiding half of an entangled pair.*

![ad1](../4_4_2_1__adding/figures/ad1_law_adds.png)
*ad1. The lift as "nothing happens" plus "the step happens": composing steps adds every history.*

![bn1](../4_4_2_2__born/figures/bn1_born_square.png)
*bn1. Only the square keeps the odds right on the two-axis helix, at the horizon and in the three-slit test.*

![dc1](../4_4_2_3__decohere/figures/dc1_records.png)
*dc1. Records compose by the operation toward −1/k; the two orders cancel only while the order is unrecorded.*

![ra1](../4_4_2_6__record-arrow/figures/ra1_record_arrow.png)
*ra1. Records form away from a blank moment in both directions; big surroundings make them stick.*

## Already known vs new here

**The time helix.** The bare shape is known: a quantum phase e^{−iEt/ħ} drawn against time traces a helix, one turn every
h/E (de Broglie's internal clock, 1924, at h/(mc²); Feynman's turning arrow in *QED*, 1985). What is new here is the time helix as the
law's own chain at k = i, wound round the operation's point −1/k as its axis, and that one helix carrying the arrow, c, the Wick switch,
Hawking's temperature and decoherence. No source found ties the helix to one point of one law like that.

Each job and each quantum piece on its own is known physics: the Doppler factor, Wick rotation, Hawking 1975 and Gibbons–Hawking,
the Dyson series, Born's rule via Gleason 1957 and Aaronson 2004, Sorkin's pairs-only interference, decoherence (Zeh, Zurek,
Gell-Mann and Hartle) and the past hypothesis (Albert). **New here** is the reading that ties them to one point, −1/k of the operation
a ∘ₖ b = a + b + k·ab: the helix's axis as that point, the lift as a sum over histories, records composing at k = −1, and the
arrow as the trip from the operation's identity to −1/k. These readings are tested here but not checked against the literature beyond
the pieces named.

## What it opens, and what it doesn't

It opens a clear lead: one algebraic point organises five separate pieces of physics, and the operation carries most of quantum
mechanics' structure with it. It doesn't derive any of the sizes (ħ, c, m, G), stable matter, decoherence rates, or the blank
past, so it predicts no new number yet. The G question is its own task.

Not unification of quantum mechanics and gravity: G and the scales still enter from outside.

## What unification would still need

Question (Nov 28): why is this not a unification of quantum mechanics and general relativity, and what would it need?

**Why not yet.** Gravity goes into the equation instead of coming out of it. The gravity it touches, Hawking's temperature, is
quantum fields on a curved spacetime that is still classical. That bridge is known physics (Hawking 1975, Unruh 1976,
Gibbons–Hawking 1977, Jacobson 1995); the equation reads it through −1/k but doesn't make spacetime itself quantum. The
[Einstein round](../../4_4_7__einstein/README.md) found the chain supplies three of Jacobson's inputs to Einstein's equation, but not the
entropy per area that sets G, and the [G-weakness round](../../4_4_1__g-weakness/README.md) reaches gravity's weakness only with the
strong coupling at the Planck scale (≈ 0.019) put in by hand.

**What it would need, all three:**

| Needed | What it means | Where it stands here |
|---|---|---|
| Gravity as an output | Einstein's equation derived in full from the axioms, with gravity's weakness next to matter (α_G ≈ 5.9 × 10⁻³⁹) coming out | partly: three of four Jacobson inputs; the 0.019 is still an input (the G task) |
| Quantum spacetime | gravity that stays finite and sensible at the Planck scale, where its quantum effects are strong | not started |
| A new prediction | one result where quantum physics and gravity both matter, that standard physics doesn't give and an experiment could check | none yet |

The nearest open gap is the 0.019: if the operation fixed that number, gravity's weakness would follow from it.
