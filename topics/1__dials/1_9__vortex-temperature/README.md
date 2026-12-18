# Vortex temperature: the operation mapped onto a vortex crowd, with Bell's theorem at the heart

**Tree [1.9-O](../../../docs/TREE.md)** · open · 1 Dials › 1.9 Random-to-order dial (temperature) · also at 5.3, 3.3 (Bell)

> **Names:** some words on this page (wall, lift) also mean something else in standard math,
> physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which
> meaning is in play.

**open (Nov 30, 2026).** This page is written as the journey, in the order the work happened, because
the wrong turns teach as much as the result (Brennan: "I want this to be a journey not just a clean result ... an
instructive story on how to arrive at a solution"). The first pass ended in a "closed, not a lead" verdict; that verdict
and its negative findings are kept below, because they set bounds on the operation.

**Result first.** The operation maps onto a vortex crowd in three ways that pass tests the definitions don't decide: a vortex
core is the operation's wall, one scaling dial k runs from −1 (randomness) to −2 (order, the wall) along Onsager's
temperature, and deterministic rotation alone reproduces the random crowd. With one shared hidden rotation and the operation
at the dial i, Bell's cosine curve −cos(a − b) comes out of the composition, and 2√2 is its ceiling; two inputs (the
half turn and the Born square) are assumed, not derived.

Checked: 14 checks (`checks.py`, output in `checks_output.txt`, about 7 seconds). The runs that make the numbers are
`vortex_temperature.py` (the sweep, 4 s), `bell.py` (3 s) and `mappings.py` (about 1.5 minutes, so it is not a CI
check; output in `mappings_output.txt`). `figures.py` and `figures2.py` draw the pictures with Pillow only (`canvas.py`).

## How we got here, in order

1. **The ask and the sweep.** A dial from complete randomness to order: Onsager's temperature on a vortex crowd.
2. **First pass: neat ties that test nothing.** k = −β only by definition; the crowd's energy joins by a scale factor,
   not the operation. Written up as "closed, not a lead".
3. **Brennan: keep going.** Find a mapping onto vortices that could fail a test, and pass it.
4. **Mapping 1:** a vortex core is the operation's wall, and cores composed by the operation move right.
5. **Mapping 2:** one k runs from −1 (random) to −2 (the wall) along the temperature.
6. **Brennan's hidden rotation (mapping 3):** deterministic motion, no dice, gives the same k.
7. **Bell at the heart:** the cosine derived from one shared rotation composed by the operation, 2√2 as its ceiling.
8. **Where it stands:** the Born square is still an input. That is the open gap.

Plain names: the **scaling dial** k (affine name: trace dial), the **wall** −1/k, the **lift** 1 + k·a.

## Step 1. The ask, and the sweep

Brennan wanted "a dial that would take us from complete random to order", and called this test "exactly where we
should go next". Onsager's temperature is the textbook dial of that kind for a vortex crowd, so the first job was to
see it work.

20 point vortices, 10 spinning each way, in a disk with a solid wall (image vortices). Energy is the standard
Kirchhoff–Routh sum (Lin 1941), with a tiny soft core so a close pair never blows up. The crowd is sampled at
Onsager's inverse temperature β, 13 settings of β·N from +120 to −120, 300 samples each.

![Three settings of the temperature](figures/1-three-temperatures.png)

![Order along the dial](figures/2-order-along-the-dial.png)

All known physics: β = 0 is complete randomness (same-spin neighbour share 0.47, pure chance 9/19); positive temperature
pairs opposite spins; negative temperature clumps same spins into two big swirls, snapping between β·N = −40 and −60
(Onsager 1949).

## Step 2. First pass: three ties, none of them a mapping

The natural question was whether our scaling dial k tracks that temperature. Three ways to tie them were tried.

1. **The lift as the Boltzmann weight.** Set 1 + k·a = e^(−βE): then k = −β and the operation composes these elements as the
   energies add (checked to 5×10⁻¹⁵). True for any Boltzmann weight, so it is a relabeling (Box–Cox form of the
   exponential), not a vortex fact.
2. **Does the crowd's energy compose by the operation? No.** Two halves of a clumped crowd join by a plain scale factor
   (×2.30, 1.1% error), not by the operation's cross term (best single k, 7.5% error). Long-range energy is not additive.

   ![Which rule gives the joined energy](figures/3-energy-composition.png)

3. **The lens's dial at i.** The fluid lens's crowd phase Σ s_j arg(w − z_j) and Onsager's weight for a test vortex are
   the angle and size of one complex number (Laughlin's plasma analogy). A reading, not a result.

The first write-up stopped here and called it closed: a temperature knob for the fluid lens, not a lead for the operation.
The negative part still stands and is kept, because it marks a bound: **the operation does not describe how a long-range
crowd's energy combines.**

## Step 3. Brennan: keep going

Brennan didn't accept the stop: "I want it to be a good tool that actually works ... I don't think this is sufficient
to call it complete", and asked us to "properly map that onto [vortices]". The lesson of step 2 set the bar for what
came next: a tie that a definition guarantees, or that a simpler rule beats, is not evidence. A mapping is worth having
only if it makes a prediction the definitions don't decide, and the vortices could prove it wrong.

## Step 4. Mapping 1: the lift is the superfluid's wave, and a core is the wall

Take the lift to be the superfluid's wave ψ (1 far away). Composing two vortices by the operation is then multiplying their
waves, and a vortex core is where the element reaches the wall −1/k (lift 0), the operation's absorbing element (wall ∘ a =
wall for every a, checked to 10⁻¹⁵). The test: build a vortex pair by composing, run the true wave equation
(Gross–Pitaevskii, split-step), follow the cores as the wall points, and compare their speed with the point-vortex crowd
the fluid lens uses (speed 1/d).

![Mapping 1](figures/4-mapping1-cores-at-the-wall.png)

| distance d (healing lengths) | 4 | 6 | 8 | 12 |
|---|---|---|---|---|
| measured speed ÷ 1/d | 1.20 | 1.05 | 0.99 | 1.02 |

Within 5% once the cores are 6 apart; the composed start is not an exact pair, and at d = 4 the cores overlap.

## Step 5. Mapping 2: the operation as the rule for "at least one", and k from randomness to order

The operation at k = −1 is the rule for "at least one of two" independent chances (p + q − pq); other k describe chances
that move together. Take the event "vortex i is in a given half of the disk". Fit one k from pairs (a ∘ a = 2a + k·a²),
then predict "at least one of n" for n = 3 to 10 from the operation's own n-fold composition, ((1 + kp)ⁿ − 1)/k.

![Mapping 2](figures/5-mapping2-one-k-for-at-least-one.png)

- One k per setting predicts n = 3 to 10 within 3.4% at every setting but one; at the clumping point itself
  (β·N = −40) it misses by 11%, because the crowd flips between two states there.
- k runs from −1 in the random middle (independent chances) to −1.99 when clumped. At k = −1/p = −2 the element p
  sits on the wall: once one same-spin vortex is in the half, all are.
- So Onsager's temperature moves the crowd along the operation's own dial, from independence to the wall. For k < −1 the
  law's prediction is the same as a two-state mixture of independent chances (de Finetti), which is the honest
  reading of why it works.

## Step 6. Brennan's hidden rotation (mapping 3): no dice

Mapping 2 says the crowd's randomness has the operation's shape. Brennan then asked where randomness itself comes from: "what
if there was some sort of deterministic underpinnings ... a helix basically, or a small mod over a rotation ... that is
at the heart of probability", and how the operation could guide us under that assumption. A vortex crowd is a clean place to
try it, because its motion is deterministic: every vortex just circles the others.

Start crowds from samples, then let them move only by their own deterministic flow (Kirchhoff's equations from the same
energy, every vortex circling the others), and measure k from time averages along the motion.

![Mapping 3](figures/6-mapping3-deterministic-rotation.png)

| β·N | 0 | −25 | −40 | −60 |
|---|---|---|---|---|
| k from dice (sampling) | −1.00 | −1.04 | −1.14 | −1.96 |
| k from deterministic motion | −0.99 | −1.01 | −1.24 | −1.95 |

They agree except at the clumping point, where six short runs don't settle which state the crowd is in. So the crowd's
randomness can be carried by deterministic rotation. Every vortex feels every other at once: the rotation is shared,
not local, which is what Bell's theorem asks of any hidden mechanism.

## Step 7. Bell at the heart: the cosine from one shared rotation and the operation

A deterministic hidden rotation runs straight into Bell's theorem, which rules out every local one. Brennan's answer
was to lean in: "let's make sure we are obeying Bell's theorem ... and maybe put Bell's theorem at the heart of the
mechanism even". Then, offered the choice of only checking the number 2√2 or deriving the cosine curve from the shared
rotation itself: "that is what I'm talking about right there. Let's do that." So the cosine below is derived, not
looked up.

The steps (`bell.py`; the inputs are marked):

1. **Shared rotation.** The pair carries one hidden phase λ. Alice's setting a gives the lift e^(i(λ − a)/2), Bob's
   setting b gives e^(i(λ − b)/2), both at the dial i (pure phases). *Input A2, the half turn: a spin-½ setting turns
   the state by half its angle (SU(2) covering rotations).*
2. **Compose** Alice's lift with the operation-inverse of Bob's: e^(i(λ − a)/2) · e^(−i(λ − b)/2) = e^(i(b − a)/2). The shared
   phase cancels (checked to 10⁻¹⁵ over λ). That is what "shared" buys: only the angle between the settings is left.
3. **Chances.** *Input A3, the Born square: chances are the squares of the composed lift's two parts.* P(same) =
   sin²((a − b)/2), P(different) = cos²((a − b)/2). Squaring the lift is composing the element with itself:
   (1 + ix)² = 1 + i(x ∘ x).
4. **Correlation** E = P(same) − P(different) = −cos(a − b), minus the real part of the lift of (r ∘ r) (checked to 8×10⁻¹⁶).
5. **Tsirelson as a consequence.** E(a, b) = −u_a · u_b for unit vectors in the plane, so by Cauchy–Schwarz the CHSH
   sum is at most |u_b − u_b′| + |u_b + u_b′| ≤ 2√2, reached at the standard settings (2.828427; a scan of 200,000
   random settings never passes it).

![Bell at the heart](figures/7-bell-at-the-heart.png)

**What is already in this repo.** [probability-entanglement](../../3__quantum/3_3_2__probability-entanglement/README.md) (Nov 25) built the
same kind of model: its G7 is a non-local Bohm-like loop that gives the singlet's outcome table, and it found the same
missing piece, a principle that forces the square rule (|Σ phases|², here input A3). This page re-derives that result
in the operation's own terms and ties the shared rotation to a physical crowd (mapping 3); it does not close that gap.

**Where Bell's theorem bites, and how it is obeyed.** If each side turns its own lift into an outcome first and only then
compares (average first, the operation at k = −1 for chances), every outcome table gives at most 2: sampled 2.000. Composing
first, then reading off outcomes, gives 2.830 (sampled). The composed rule reads the relative element, which needs both
settings, so the mechanism is non-local, as Bell requires. It still sends no signal: Bob's rate stays at 1/2
(0.499 to 0.500) whatever Alice picks. In the operation's terms the local/non-local split is *average then compose* versus
*compose then average*, the same cross-term difference as the fluid lens's example A.

**Churn kills it.** Jitter the shared phase by σ (the fluid lens's churning dial) and the averaged lift shrinks by
e^(−σ²/2), so CHSH = 2√2·e^(−σ²/2), matched by sampling. Bell's violation is gone past σ = √(ln 2) ≈ 0.83: a measurable
number for how steady the shared rotation must be.

## Step 8. Where it stands: is it a lead?

It is open work, not settled. What is solid: three mappings that each pass a test the definitions don't fix (the cores
are wall points and move right; one k predicts unions and runs −1 to −2 with temperature; deterministic motion matches
dice), and a Bell mechanism that obeys the theorem by being non-local and non-signalling, with the cosine produced by
the operation's composition at the dial i.

The sharp open question, the same one probability-entanglement left: **can the Born square (input A3), and the half turn (A2), come out of the operation or the
deterministic rotation instead of being put in?** Mapping 3 is the natural place to try: the time average of a lift
along a shared rotation is where a square could appear. Until then the Bell part is a clean re-reading of known quantum
mechanics in the operation's terms, not a derivation of it.

*Follow-up, Nov 30:* [`../../3__quantum/3_3_1__born-from-operation/`](../../3__quantum/3_3_1__born-from-operation/README.md) takes this up. The Born square (A3) comes from the
law's composition plus plain probability, with one assumption left (chance looks only at its own amplitude, weakened to
no-signalling); the half turn (A2) comes from "opposite settings exclude", a fact about spin, not the operation.

What the journey teaches, in short: a fit that a definition forces is not a finding (step 2); a negative result still
marks a bound worth keeping (step 2); the useful question is "what could this mapping get wrong?" (steps 4 to 6); and
Bell's theorem is a design rule, not an obstacle: it told us the shared rotation has to be non-local, and the operation's
"compose first" versus "average first" is exactly that line (step 7).

Possible next steps, each small: a lens function `sample_crowd(n, beta)`; longer deterministic runs at the clumping
point; trying to get A3 from time averages of the lift.

## Assumptions

- Point vortices of equal strength, neutral crowd (10 + and 10 −), unit disk with a solid wall, soft core 0.01; N = 20
  is small, so the clumping point and the scale factor 2.30 depend on N and the core.
- Equilibrium sampling by Metropolis (2,400 sweeps, 600 burn-in, every 6th kept). At β·N = −90 and −120 the clumps
  rarely move, so those settings are less well mixed.
- Mapping 1: a Padé-type core profile; periodic box 64 healing lengths with the phase faded at the edge; speed fitted
  after t = 3.
- Mapping 2: half-disk events averaged over 36 directions and over which vortices are picked; one k fitted from n = 2.
- Mapping 3: 6 starting crowds per setting, RK4, runs with more than 1% energy drift dropped; β·N = −120 left out (its
  clumps sit inside the soft core and spin too fast for a light run). Time averages along short runs, not a proof of
  ergodicity.
- Bell: A2 (half turn) and A3 (Born square) are inputs from quantum mechanics. The sampled outcome rule is one rule that
  realizes the composed chances; Bob's rule reads the relative element, which needs Alice's setting (that is the
  non-locality).
- Every number is numerical from seeded runs; the identities in steps 2, 4 and 5 are exact algebra, checked numerically.
  Nothing here is in Lean yet.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Point-vortex temperature; negative temperature clumps same spins | Already known | L. Onsager, Nuovo Cimento 6 suppl. 2, 279 (1949); G. Joyce and D. Montgomery, J. Plasma Phys. 10, 107 (1973) |
| Clusters seen in superfluid experiments | Already known | G. Gauthier et al., Science 364, 1264 (2019); S. P. Johnstone et al., Science 364, 1267 (2019) |
| Kirchhoff–Routh energy; Kirchhoff's equations in a disk | Already known | C. C. Lin, Proc. Natl. Acad. Sci. 27, 570 (1941) |
| Long-range energy is non-additive | Already known | A. Campa, T. Dauxois and S. Ruffo, Phys. Rep. 480, 57 (2009) |
| Plasma analogy, size and angle of Π (w − z_j)^(s_j) | Already known | R. B. Laughlin, Phys. Rev. Lett. 50, 1395 (1983) |
| Product of single-vortex waves as a pair start; vortex pairs move at about 1/d in Gross–Pitaevskii | Already known | C. A. Jones and P. H. Roberts, J. Phys. A 15, 2599 (1982) |
| Cosine correlation, Bell's bound 2, Tsirelson's 2√2 | Already known | J. S. Bell, Physics 1, 195 (1964); J. F. Clauser et al., Phys. Rev. Lett. 23, 880 (1969); B. S. Cirel'son, Lett. Math. Phys. 4, 93 (1980) |
| Deterministic hidden variables must be non-local; a non-local model can reproduce the singlet without signalling | Already known | D. Bohm, Phys. Rev. 85, 166 (1952); B. F. Toner and D. Bacon, Phys. Rev. Lett. 91, 187904 (2003) |
| Tie 1: lift as Boltzmann weight gives k = −β | Already known (Box–Cox form) | this repo's [repetition dial](../1_2_3__repetition-dial/README.md) |
| Tie 2: clumped energy joins by a scale factor, not the operation (1.1% vs 7.5%, N = 20) | New here, small negative result | `checks.py` |
| Mapping 1: vortex core as the operation's wall (absorbing element); composing by the operation = multiplying waves | New here as a reading; the physics is known | `checks.py` |
| Mapping 2: one k from pairs predicts "at least one of n"; k runs −1 → −2 (the wall) with Onsager's temperature | New here (numerical, N = 20); the k < −1 case is a two-state mixture, which is known probability | `checks.py`, `mappings_output.txt` |
| Mapping 3: deterministic Kirchhoff motion gives the same k as sampling (except at the clumping point) | New here as a measurement; vortex ergodicity questions are known | `mappings_output.txt` |
| Bell steps 1–5 in the operation's terms: shared phase cancels in law-composition at dial i; E = −Re lift(r ∘ r); local vs non-local = average-then-compose vs compose-then-average | New here as a reading; the mathematics is standard quantum mechanics | `checks.py` |
| A non-local hidden loop reproduces the singlet; only the square rule stops it at 2√2 | Known, and already in this repo | [probability-entanglement](../../3__quantum/3_3_2__probability-entanglement/README.md) G2–G7; Degorre, Laplante and Roland, PRA 72, 062314 (2005) |
| Churned shared phase: CHSH = 2√2·e^(−σ²/2), Bell lost at σ = √(ln 2) | Known form (Gaussian dephasing of a singlet); new as a lens number | `bell.py` |
