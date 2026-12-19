# A dial to level 2: the operation as the pinched end of an elliptic curve

**Tree [6.1.1.30.1-S](../../../../../docs/TREE.md)** · solid · 6 Big open problems › 6.1 Riemann hypothesis

> **Names:** "level" here is the height of a formal group at a prime (page 6.1.1.30), not the height s of a rung
> law; [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**Dec 2, 2026.** After the comparison with the reported Riemann proof (6.1.1.30) showed the proof needs a level-2
addition rule and the operation is level 1, the questions here are: can the theory adopt a level-2 version, and how
could a dial to level 2 be built? This page sketches it. The aim is to see whether the theory could be improved.

Checks: `checks.py` → `checks_output.txt`, **14 of 14 pass** (9 math, 5 polish). Lean:
`lean/Lean_6_1_1_30_1__StraightLines.lean`, 3 theorems, core Lean 4, no `sorry`, standard axioms only (compiled by CI
with the other topic files). Figures: `figures.py`.

## The answer

**The bigger rule would not improve the theory. It would borrow structure and cost the theory its root.**

- **The dial exists, and it has a clean picture.** Take cubic curves y² = x²(x + c) + e. With e = 0 the curve is pinched
  into a node, and its addition rule is exactly a + b + k·ab, with **k equal to the gap between the node's two tangent
  slopes** (G1, G2). Close the angle (c = 0) and the node becomes a cusp: plain addition, k = 0 (G3). Open the pinch
  (e ≠ 0) and the curve becomes a smooth elliptic curve (figure 1).
- **Level 2 shows up only away from the pinch.** For each prime p there are exactly (p − 1)/2 smooth settings that are
  level 2 (G5), and none of them sits at the pinch or anywhere p-adically near it (G4). The whole neighbourhood of the
  node, which is the Tate curve, is level 1 throughout.
- **And level 2 depends on the prime.** One fixed curve is level 2 at some primes and level 1 at the rest: half the
  primes for y² = x³ − x, the curve with complex multiplication (G7); a handful below 3000 for ordinary curves (G8).
  The real or complex numbers can't see level at all.
- **The cost.** If every element acts as a straight line y = m·x + b and the rule is commutative, the rule must be
  a + b + k·ab (proved in Lean). So any level-2 rule bends its elements (figure 4). Adopting it means giving up
  y = m·x + b, which is where the theory starts.

**Verdict:** on the theory's own test (explain something it wasn't built for, keep its results), the bigger rule fails.
It explains nothing observed that the operation can't, since level lives only at primes and the physics runs over real
and complex numbers. It keeps the existing results only at the pinched end. What is worth keeping is the picture: the
dial k is the angle at the pinch.

### A correction to the first answer in the chat

The first answer said the pinched end is the Tate curve and that turning the knob mostly stays level 1 with level 2 at
a few settings per prime. Two parts need fixing:

- The Tate curve isn't only the end point: it is the whole family near the pinch, and every member of it is level 1.
  Its addition rule, as a formal group, is the operation's own (known: Tate's uniformisation; Silverman, *Advanced
  Topics*, ch. V). To reach level 2 you have to leave the Tate disc altogether (G4).
- "A few settings per prime" is right in count, since there are (p − 1)/2 of them out of about p settings (G5). But
  the jump can't be read off a real knob: it depends on which prime you reduce at, and any one curve jumps at some
  primes and not others (figure 3).

## The journey

### Step 1. Which family? The node and the cusp

The question is how to build a dial that reaches level 2. Level is a whole number, so no dial slides smoothly
into it; the question becomes which family of curves contains the operation and also contains level 2. Cubic curves
do. A cubic with a node (a self-crossing) has a group rule on its smooth points, and I checked that it is
multiplication: the map φ = (s − √c)/(s + √c), where s is the slope of the line from the node, multiplies along every
chord (G1, exact on 18 chords). Writing 1 + k·a = φ with k = 2√c turns that into a ∘ₖ b, and near the identity
a = t + …, the curve's standard coordinate (G2). So **k is the gap between the node's two tangent slopes, +√c and
−√c**. When c → 0 the two tangents merge, the node becomes a cusp, and the rule becomes plain addition (G3).

![Four curves: a cusp, two nodes with their tangent lines drawn in red (k = 1, k = 2), and a smoothed curve](figures/fig1-cusp-node-smooth.png)

*Figure 1. The dial k is the angle at the pinch. Left to right: the cusp (plain addition, k = 0); two nodes, with the
tangent lines in red (the operation at k = 1 and k = 2); the node smoothed open into an elliptic curve.*

This part is known math (nodal and cuspidal cubics, Silverman, *The Arithmetic of Elliptic Curves*, III.2.5). Reading k
as the tangent-slope gap is ours, and it is a geometric picture of the dial we didn't have.

### Step 2. Where level 2 lives on the knob

To see level 2 I used the Legendre family y² = x(x − 1)(x − λ), one knob λ, with nodes at λ = 0 and λ = 1. A setting is
level 2 at p exactly when Hasse's polynomial H_p(λ) = Σ C(m, i)² λⁱ (m = (p − 1)/2) vanishes mod p. Three findings:

- H_p has (p − 1)/2 distinct roots for every prime tried (G5): that many level-2 settings at each p (Igusa's theorem).
- H_p(0) = 1 and H_p(1) = C(2m, m), never 0 mod p (G4). So the node ends are never level 2, and neither is anything
  that reduces to them mod p. This is the negative finding that corrects the first answer.
- Counting points on each curve agrees setting by setting (G6), so figure 2 is checked two ways.

![Scatter of primes p (up to 109) against knob settings λ/p: orange dots mark level-2 settings, scattered, none at λ = 0](figures/fig2-level-two-settings.png)

*Figure 2. Level 2 (orange) at each prime: a handful of knob settings, scattered, never at λ = 0 or 1, the pinched
ends. Grey: level 1.*

### Step 3. One curve, many primes

The other way round: fix the knob and run over primes. y² = x³ − x (λ = −1) is level 2 at exactly the primes p ≡ 3 mod 4,
217 of the 428 primes below 3000 (G7): this is the curve family the reported proof uses, and the reason its method
works at half the primes. Ordinary settings like λ = 3 and λ = 5 are level 2 at only 7 and 6 primes below 3000 (G8),
though at infinitely many in all (Elkies 1987). The node is never level 2.

![Four strips over the primes below 3000: none for the node, dense for λ = −1, sparse for λ = 3 and λ = 5](figures/fig3-primes-per-setting.png)

*Figure 3. For one knob setting, which primes are level 2.*

### Step 4. What adopting it would cost

The operation's elements are straight lines: the element a acts as y = (1 + k·a)·x + a. I proved the converse in
Lean: if every element acts as a straight line with intercept a, and the rule is commutative, then the slope must be
1 + k·a with k = m(1) − 1, so the rule is a + b + k·ab (`straight_comm_forces_slope`, `straight_comm_is_operation`).
So a level-2 rule can't keep straight elements. The lemniscate's rule, for instance, bends (G9, figure 4).

![Left: three straight lines x ↦ a + x + k·a·x. Right: the same elements under the lemniscate's addition, curved](figures/fig4-straight-vs-bent.png)

*Figure 4. What the bigger rule costs. Left: under the operation every element is a straight line. Right: under the
lemniscate's addition, a level-2 rule at p ≡ 3 mod 4, the same elements bend.*

Other costs, from known math: the rule stops being a polynomial (6.1.1.30, G10); its logarithm becomes an elliptic
integral instead of log(1 + k·a)/k; and the 4,003 Lean theorems about a + b + k·ab would describe only the pinched
end.

### Step 5. What it would gain, and whether that helps

- **A second period.** The operation's exponential (e^(kt) − 1)/k repeats along one direction, like one clock hand.
  An elliptic curve's repeats along two, so it lives on a torus instead of a cylinder; pinching sends one period to
  infinity. Nothing in the theory's current results calls for a second period.
- **Level 2 at some primes.** That is what the reported proof uses, but only for questions about whole numbers and
  primes. The theory's physics runs over real and complex numbers, where every rule of this kind looks the same after
  taking logarithms.

Neither gain explains something the theory can't explain now, so by its own test the bigger rule doesn't earn a place.

## Assumptions

- Level (height) is defined by reduction mod p; over the real or complex numbers it doesn't exist.
- G1 and G3 are exact on sampled chords, not a general proof; the general statements are known (Silverman III.2.5).
- G4 to G8 are checked for the primes stated; the general statements (Hasse, Igusa, Deuring for complex
  multiplication, Elkies) are known theorems.
- Legendre's own node at λ = 0 has tangent slopes ±i, so there the dial k is imaginary; the real-dial picture in
  figure 1 uses y² = x²(x + c) with c > 0.
- The Lean theorems assume a commutative ring and a rule of the form a, x ↦ m(a)·x + a.

## Known vs new

| Statement | Status |
|---|---|
| A nodal cubic's group is multiplicative, a cuspidal cubic's is additive | known (Silverman, *AEC*, III.2.5) |
| The Tate curve near the pinch has the multiplicative formal group | known (Tate; Silverman, *Advanced Topics*, ch. V) |
| Supersingular Legendre settings are the roots of Hasse's polynomial; there are (p − 1)/2 | known (Deuring, Igusa) |
| y² = x³ − x is supersingular exactly at p ≡ 3 mod 4; a non-CM curve at infinitely many primes of density 0 | known (Deuring; Elkies 1987) |
| Straight-line elements plus commutativity force a + b + k·ab | elementary; proved here in Lean; likely folklore |
| k is the gap between the node's tangent slopes | ours, a reading of known math |
| A level-2 rule would cost y = m·x + b and explain nothing observed | ours, a judgment |

## Files

- `checks.py` → `checks_output.txt`, writes `data.json`; `figures.py` → `figures/fig1` to `fig4`.
- `lean/Lean_6_1_1_30_1__StraightLines.lean`.
