# Fractals through the operation: where they collapse, what they need, and the bridges to chaos and turbulence

**Tree [1.5.5-O](../../../docs/TREE.md)** · open · 1 Dials › 1.5 Size r, zoom and fractal dials · also at 1.6 (chaos), 6.2 (Navier–Stokes), 1.9 (random-to-order)

> **Names:** some words on this page (wall, lift, address) also mean something else in standard math, physics or
> computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**open (Nov 30, 2026).** Written as the journey, in the order the work happened, misses included.

Asked for by Brennan on the Nov 30 call: "I'd like to do a deep dive on fractals with this law and see if we can find
some things out, maybe the way fractals can be used to represent fluid flow in Navier–Stokes in 3D ... something we just
weren't expecting, because we haven't really done the deep dive on fractals yet. I'm hoping to sharpen the law a little
bit." Then: "the link to chaos theory, I think, would be really cool to explore as well." And: "I'm recognizing there
may be some connection between our dial from randomness to order and the amount of iteration that's been done on the
fractal."

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **33 of 33 pass** in about a second
(numpy, sympy). Helpers: [`fractals.py`](fractals.py). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/)
(matplotlib, about 7 s). No Lean in this pass; the one fact it leans on hardest, that the wall absorbs, is already in
the library (`Base.lean`, the weighted wall −1/k absorbs everything under ∘ₖ).

Plain names: the **scaling dial** k, the **wall** −1/k, the **lift** 1 + k·a. A law element a acts on x as
a ∘ₖ x = (1 + k·a)·x + a, a straight-line map y = m·x + b with **slope m = 1 + k·a** (the lift) and **intercept b = a**.

## Result first

**One law can't make a fractal: every one of its maps fixes the same wall, so any fractal built from it shrinks to that
single point. Give each map its own wall, that is its own k, and every classical fractal appears: two walls make the
Cantor set, three complex walls make Sierpinski's triangle, and the fern needs matrix slopes around point walls.** The
fractal is then made of walls: every finite address (a word of maps) is one composed map with its own wall, and those
walls fill the fractal.

Four bridges come out of the same picture, all onto known math:

1. **Chaos:** a chaotic map is the same words read forwards. Its Lyapunov exponent is the average log of the lift, its
   entropy counts distinct walls, and **dimension = entropy ÷ Lyapunov**. Shared walls give entropy 0, which is the
   collapse again.
2. **Mandelbrot:** not reached by the operation's maps (they're straight lines), but reached by the operation composed with itself:
   x ↦ (x ∘ₖ x) + shift, **started at the wall**, which is exactly the critical point of self-composition.
3. **Turbulence:** an energy cascade's multipliers are lifts, so a cascade path is a law chain. The p-model (p = 0.7)
   reproduces the measured turbulence exponents to within 0.02 of She–Leveque, a **dead eddy is the wall** (it absorbs:
   its children stay dead, the β-model), and walls at 7 of a cube's 8 corners give a 3D active set of dimension 2.81.
4. **Random to order:** in the chaos game, Gaussian noise stays exactly Gaussian, so after n steps the cloud is a Gibbs
   sum of bumps on the walls with **1/temperature growing like (1/slope)^(2n)**. The iteration count is the log of a
   real inverse temperature, but it is a different temperature from the vortex page's Onsager dial.

**Is it a lead?** As new mathematics, no: everything here is classical once said in the operation's words. As a bound on the
law it's useful and sharp: **the operation at one k is the set of maps that fix one point**, so fractals, chaos and cascade
geometry all need the dial to vary from map to map. That is the main sharpening this page proposes. The turbulence tie is
a bridge to cascade models, not anything about Navier–Stokes itself.

## How we got here, in order

1. **Looked first.** The repo already had fractal pages: [fractal dials](../1_5_4__fractal-dials/README.md) (which
   fractal dials the operation has), [zoom dial](../1_5_2__zoom-dial/README.md) (dimension at the wall, Moran's equation),
   [chaos as self-composition](../1_6_4__chaos-composition/README.md) (shared centres kill entropy), and the
   [union fractal](../1_1_5__new-ties/README.md) (law maps in different boxes). This page builds on them.
2. **The worry: one k collapses.** Checked. It does, at every level we tried.
3. **What's the least you must add?** One wall per map. Then the zoo.
4. **The address system and the k dial.** Walls are the addresses; the set moves smoothly with k, its dimension doesn't.
5. **Escape-time fractals.** Not the maps; self-composition from the wall.
6. **Chaos.** Same words, read forwards; dimension = entropy ÷ Lyapunov.
7. **Turbulence.** Cascades compose by the operation; the wall is a dead eddy.
8. **Brennan's idea: iteration as a random-to-order dial.** Real Gibbs form; not the Onsager dial.
9. **What it says about the operation, and what's open.**

## Step 1. Looking before building

Four pages already touch fractals. They count (dimension, weights, entropy) and they used maps with different centres
without asking why that was needed. Nothing asked the plain question first: what does a fractal look like if you only
use the operation's own maps at one setting of k? That is where this page starts.

## Step 2. The worry: one k collapses to the wall

Every law element fixes the wall: a ∘ₖ (−1/k) = −1/k, whatever a is (check A1; in Lean as `Base`'s weighted wall). A
fractal (Hutchinson 1981) is the one set that a handful of shrinking maps send back onto itself. If every map fixes the
same point, that point is such a set, and since the set is unique, **it is the whole fractal.**

![One wall gives a point, two give the Cantor set, three give Sierpinski](figures/1-one-wall-one-point.png)

*Figure 1. Left: three law elements at one complex k. Points thrown at random spiral into the wall (red star) and
nothing else survives. Middle and right: give each map its own wall and the classical fractals appear.*

We tried to escape it at each level the levels work opened:

| Level | What we tried | Outcome |
|---|---|---|
| real numbers | three shrinking elements at k = 1 | one point, −1 (A2) |
| complex numbers | rotation plus scale at a complex k | one point, −1/k (A3) |
| 2×2 matrices, order matters | A ∘_K X = A + X + A·K·X with a matrix dial K | one point, −K⁻¹ (A4), though the maps don't commute (A5) |

**Kept as a bound on the operation:** non-commuting values don't rescue it. What matters is not order but that one law has one
wall and every element fixes it. This is the "shared centre" rule from the chaos page, now seen as the reason a single
law has no fractal.

## Step 3. The least extra structure: one wall per map

Turn it around. Any straight-line map y = m·x + b with b ≠ 0 is a law element, at exactly one dial k = (m − 1)/b, and
its wall −1/k is the map's fixed point b/(1 − m) (B1, B2). (A pure shrink about 0 is the limit k → ∞, wall at 0; a pure
shift is k = 0, wall at infinity.) So **the operation at one k is exactly the set of maps that fix the point −1/k**, and the
whole family of laws is the whole affine group. A fractal needs maps from at least two of these laws.

- **Two walls on the line** (at 1 and 2, so k = −1 and k = −½), slope ⅓: the Cantor set, dimension log 2/log 3 (B3).
- **Complex walls** (k complex, slope a turn plus a shrink): three walls at a triangle's corners give Sierpinski
  (dimension log 3/log 2, B4); complex slopes give the Heighway dragon and the Koch curve.
- **Barnsley's fern** is the miss that teaches. Three of its four slopes are not complex numbers: they shear and
  squash (B5). Each map still has one wall, p = (I − M)⁻¹b (B6), so the fern needs **matrix slopes around point walls**.
  The operation's own matrix level doesn't give that (Step 2: one matrix dial still has one wall), so this is a real extra.

![The zoo: dragon, Koch, fern, with each map's wall](figures/4-the-zoo.png)

*Figure 4. Red stars are the maps' walls. The dragon and Koch use complex slopes; the fern needs real 2×2 slopes.*

## Step 4. The address system and the k dial

The voice assistant on the call put it well: "every point on the fractal is a long stack of composed maps, so the
composition rule is the fractal's address system." The test is what an address *is* in the operation's terms.

- **A word is one map with one wall.** Composing two maps gives a map whose wall is a weighted average of the two walls,
  with weights (1 − m₁)/(1 − m₁m₂) and m₁(1 − m₂)/(1 − m₁m₂), which add to 1 (C1).
- **The walls of all words are the fractal.** Every word's wall lies on the attractor (C2) and they fill it: at depth 9
  every point is within 3⁻⁹ of a wall (C3). (Known: the fixed points of compositions are dense in the attractor,
  Hutchinson 1981.) An infinite address is the limit of its prefixes' walls.

![Walls of longer and longer words fill the Cantor set](figures/2-walls-are-the-addresses.png)

*Figure 2. Each row is the walls of all words of one length. They pile up onto the Cantor set.*

**Turning k.** Hold one map's wall at 1 and turn the other's dial k₂ (wall −1/k₂). The fractal is one fixed Cantor set
stretched between the two walls (C4). As k₂ → k₁ the walls meet and it shrinks smoothly to one point (C5). So **the
shape is continuous in k, but the dimension is not**: log 2/log 3 for any gap, 0 at none. At any finite resolution the
jump is smeared out, which is what a measurement would see.

![Turning k stretches the set; the dimension jumps](figures/3-the-dial-and-the-jump.png)

*Figure 3. Left: the set for each value of k₂, pinching to the wall at k₂ = k₁. Right: dimension read at two fixed
resolutions against the gap between the walls. The true value is flat until the gap is 0. (A single-scale reading
overshoots at large gaps because it counts the set's overall size too.)*

**What the wall does near an attractor:** it is not near it, it is in it. Every map's wall and every word's wall lies on
the fractal.

## Step 5. Escape-time fractals (Mandelbrot)

The Mandelbrot set comes from z ↦ z² + c, which is not a straight line, so **the operation's maps can't reach it.** Said
plainly: no set of maps a ∘ₖ x builds it.

The operation reaches it another way, through self-composition. In lift units w = 1 + k·x, x ∘ₖ x is w² (the chaos page's
`quadratic_lift`). And the derivative of x ∘ₖ x is 2(1 + k·x), zero exactly at the wall (D1). So:

> **The Mandelbrot set is: iterate "compose with yourself, then shift", starting at the wall.** The wall is the critical
> point, and the critical orbit decides the set.

Check D2 runs both versions on 4,000 values of c and they agree on every one (c = k × shift). Turning k only rescales
the picture by 1/k; at k = 0 self-composition is just 2x and there is no fractal.

![The Mandelbrot set in law units, started at the wall, for two values of k](figures/5-mandelbrot-from-the-wall.png)

*Figure 5. Same set at k = 1 and k = 0.4: the dial is a zoom, nothing more.*

**Round 2 ([1.5.5.1](1_5_5_1__mandelbrot/README.md)).** The "then shift" above is a shift by plain addition, the operation at
dial 0, so this already used two dials. Giving the shift its own dial k′ makes the step exactly u ↦ u² + c with
c = (k − k′)s(1 + k′s): the set comes from the dial difference, and one dial for both moves gives nothing. Centres,
bulbs and escape all read through the operation there; the boundary does not.

## Step 6. Chaos: the same words, read forwards

Run the Cantor maps backwards and you get a chaotic map. The slope-3 tent map's two branches are law maps with walls at
0 and ¾; their inverses x/3 and 1 − x/3 are the fractal's maps. So **the fractal and the chaos are one object**: the
chaos lives on the fractal, and the fractal is the chaos run in reverse (classical; the Cantor set is the tent map's
repeller).

- **Lyapunov exponent = average log |lift|** along the orbit, since the slope of a composed map is the product of the
  slopes (E1, tent map: log 2).
- **Entropy counts distinct walls.** With two different walls, words of length n give 2ⁿ different composites (E3);
  with one shared wall, only n + 1 (E4), the chaos page's rule.
- **Dimension = entropy ÷ Lyapunov** = log 2/log 3 for the slope-3 tent's Cantor set (E2; Manning 1981, Young 1982).
  So the walls set the top (entropy), the lifts set the bottom (Lyapunov), and a shared wall gives dimension 0: the
  collapse of Step 2, from the other side.

For a curved map like the logistic family, the operation reaches it only through its local slope: the slope of
x ↦ (x ∘ₖ x) + shift at x is 2 × lift(x). Averaging log of that gives log 2 at the fully chaotic setting (E5). Where an
orbit runs through the wall, the slope is 0 and the exponent drops to −∞: those are the superstable orbits (E6).

![Tent map and its Cantor set; Lyapunov exponent of the quadratic family](figures/6-chaos-entropy-over-lyapunov.png)

*Figure 6. Left: the tent map forwards, its Cantor set below, walls as stars. Right: Lyapunov exponent of w² + c. The
spikes to −∞ are orbits that pass through the wall.*

**|slope| crossing 1.** Below 1 a map shrinks: run forwards it settles (no chaos), run backwards it is a fractal map.
Above 1 the reverse. Slope 1 is the identity (a = 0) and slope −1 is the circle inverse (a = −2/k); slope 0 is the wall.

## Step 7. Turbulence: the cascade composes by the operation

Richardson's picture (1922): big eddies break into smaller ones, handing on energy. Models of that make the dissipation
in a small eddy a **product of random multipliers**, one per step down (Kolmogorov 1962; Meneveau and Sreenivasan
1987). A multiplier W is a lift: W = 1 + k·a. So **a path down the cascade is a law chain**, and its flux is the lift of
the operation-composed element (F1). Order doesn't matter, as it shouldn't.

- **The p-model.** Each eddy splits its flux 1.4 : 0.6 (p = 0.7). Its exponents ζ_q come within 0.02 of She–Leveque's
  formula for q = 1 to 8, with ζ₃ = 1 exactly (F2), and its intermittency is μ = 0.214, inside the measured 0.2 to 0.25
  (F3). That match is Meneveau and Sreenivasan's; what the operation adds is the reading, not the fit.
- **The wall is a dead eddy.** A multiplier of 0 is a = −1/k, and it absorbs: anything composed with it stays dead (F4).
  That is the β-model (Frisch, Sulem and Nelkin 1978), where only some children of each eddy stay active.
- **3D.** Put walls at 7 of a cube's 8 corners, slope ½, one scalar law per coordinate. The active set has dimension
  log₂ 7 = 2.81 (F5), close to the β-model's usual D = 3 − μ ≈ 2.8 that the measured μ ≈ 0.2 gives (the choice of 7 is
  ours, not derived).

![p-model cascade, its exponents, and a 3D β-model](figures/7-turbulence-cascade.png)

*Figure 7. Left: dissipation after 12 splits. Middle: exponents ζ_q: Kolmogorov's straight line, She–Leveque, and the
p-model. Right: the 3D active set.*

**What this is and isn't.** The weights of a cascade need only one k (they're numbers that multiply). The geometry,
where the active eddies sit, needs many walls, as in Step 3. So a cascade is the operation twice: one k for the weights, many
walls for the shape. **It does not touch the Navier–Stokes equations themselves.** Cascade models are fitted
descriptions of turbulence, and matching one is a bridge, not a result about NS. It links to the repo's NS pages
([two flat flows](../../6__big-problems/6_2_4__ns-two-planes/README.md),
[same shape](../../6__big-problems/6_2_5__ns-same-shape/README.md)) and the
[fluid lens](../../5__fields/5_3_2__fluid-lens/README.md), whose churning dial is a cousin of the multipliers here.

**Miss:** the dial k plays no role in the cascade beyond units. Only k·a enters, so we found no cutoff or dissipation
scale set by k. The only special point is the wall, as the dead eddy.

## Step 8. Brennan's idea: iteration as a random-to-order dial

The chaos game picks maps at random, yet the points settle onto the ordered fractal. Does the number of steps n behave
like the [vortex page](../1_9__vortex-temperature/README.md)'s dial from randomness to order?

- **A real Gibbs form, exactly.** Start with Gaussian noise (width σ₀). Straight-line maps keep Gaussians Gaussian, so
  after n random steps the cloud is a sum of Gaussian bumps, one on each wall of a length-n word, all of width
  σ₀·mⁿ (G1, ratio 0.99). That is a Gibbs weight Σ e^(−β(x − p_w)²) with **β_n = β₀ / m^(2n)** (G2). So n is
  ½ log(β/β₀) ÷ log(1/m): iteration time is log inverse temperature, measured in Lyapunov units.
- **Entropy falls** at a fixed resolution, from 5.99 to 3.60 nats over 8 steps (G3): random → ordered.
- **Fractional steps.** For one map, a fractional step is easy: same wall, slope m^t, and two half-steps make one
  step (G4). For a whole fractal (several maps picked at random) there is no single fractional step; the noise width
  σ₀·m^t is continuous in t, but the set of bumps only changes at whole n. **Miss, kept.**
- **Is it the Onsager dial?** No. The vortex dial runs to order through negative temperature (same-spin clumping); here
  order is plain cooling, β → +∞. The two share the word "temperature" and the role of the wall (the bumps sit on
  walls; vortex cores sit on the wall), but the iteration count does not map onto Onsager's β. **An honest analogy for
  the dial, and an exact Gibbs form for the chaos game.**

![The cloud after n steps, and its entropy against n](figures/8-iteration-as-order-dial.png)

*Figure 8. Left: the cloud after 0, 1, 2, 3, 5 and 8 steps. Right: entropy at fixed resolution.*

## Step 9. What it says about the operation, and what's open

**Candidate sharpenings** (each is a place where the operation needed something extra to fit; none is adopted here):

1. **A field of walls.** Let k vary from map to map (a wall per map). This is the one extra every fractal, every chaotic
   map and every cascade's geometry needed. It is already implicit in the union fractal and the chaos page; this page
   says it is the minimum.
2. **Matrix slopes around point walls.** Needed for the fern and any shear. The operation's matrix level (one matrix dial)
   doesn't supply it, because it still has one wall.
3. **Self-composition as a second move.** Escape-time fractals and the logistic map use x ∘ₖ x, not the maps a ∘ₖ x.
   The operation has both moves; fractals of the second kind use the other one.
4. **Randomness.** The chaos game and cascades pick maps at random. The operation composes whatever is picked; the picking is
   outside it.

**Misses, kept:** non-commuting values alone don't help (Step 2); the k dial sets no cascade scale (Step 7); no single
fractional step for a whole fractal (Step 8); iteration isn't the Onsager dial (Step 8).

**Open:**
- **Matrix products and Oseledets.** For matrix slopes the Lyapunov exponent is the growth of a random matrix product
  (Furstenberg and Kesten 1960, Oseledets 1968), not an average of logs. Does a shared matrix wall force it down to the
  scalar answer, the way a shared scalar wall forces entropy to 0? Not tested.
- **A cascade in real 3D space with moving walls.** Could walls that move from step to step (a field of k) give a
  multifractal whose geometry, not only its weights, fits measured dissipation sets? Testable with these tools.
- **Overlaps.** When walls are close, pieces overlap and Moran's equation fails; the union-fractal rounds treat that
  exactly on the line. Turning k through the overlap here would join the two pages.

## Assumptions

- The fractal maps are strict contractions (|slope| < 1), so Hutchinson's theorem applies; the collapse in Step 2 also
  needs every map to fix the wall, which every law element does.
- Matrix checks use a matrix dial K that can be inverted and random elements whose slopes I + A·K contract.
- Dimensions are box counts at two scales (numerical); the exact values quoted are the classical ones.
- The turbulence step uses cascade models (p-model, β-model), not the Navier–Stokes equations, and She–Leveque's formula
  as the stand-in for measured exponents. The 7-of-8 choice in 3D is ours.
- Step 8 assumes a Gaussian start and straight-line maps; with curved maps the bumps are not exactly Gaussian.
- Everything except A1, B1, B2, C1 and D1 (exact, sympy) is checked numerically, not proved.

## Known vs new

| Claim | Status |
|---|---|
| A set of shrinking maps has one attractor; fixed points of compositions are dense in it | Known: Hutchinson 1981; Barnsley, *Fractals Everywhere* (1988) |
| Every law element fixes the wall, so one k gives a one-point attractor (any level tried) | Known algebra (the wall absorbs; in `Base.lean`); the fractal reading is ours |
| The operation at one k = the maps fixing one point; k = (m − 1)/b; all laws = the affine group | Known group theory; the dial reading is ours (it matches the levels and m/b work) |
| Composite wall = weighted average of walls | Known (fixed point of a composed affine map) |
| Shape continuous in k, dimension jumps at k₁ = k₂ | Known (continuity of attractors; similarity dimension) |
| Mandelbrot = self-composition from the wall; wall = critical point | Known (Douady and Hubbard 1982) in our coordinates; reading ours |
| Dimension = entropy ÷ Lyapunov | Known: Manning 1981, Young 1982 |
| Cascade multipliers compose by the operation; p-model fits ζ_q | Known: Kolmogorov 1962, Meneveau and Sreenivasan 1987, She and Leveque 1994; reading ours |
| Dead eddy = wall (β-model) | Known model (Frisch, Sulem and Nelkin 1978); the wall reading is ours |
| n-step chaos-game cloud is an exact Gibbs sum with β_n = β₀/m^(2n) | Elementary (affine maps keep Gaussians); stating it as a temperature dial is ours |

Nothing here is offered as new mathematics, so it goes neither on the README's list for mathematicians nor in the
new-facts levers. It goes in [LEADS.md](../../../docs/LEADS.md) as an open bridge page.

## Sources

Hutchinson, "Fractals and self-similarity", Indiana Univ. Math. J. 30 (1981). Barnsley, *Fractals Everywhere* (1988).
Moran (1946). Douady and Hubbard, C. R. Acad. Sci. Paris 294 (1982). Manning, Ergodic Theory Dyn. Syst. 1 (1981).
Young, Ergodic Theory Dyn. Syst. 2 (1982). Richardson, *Weather Prediction by Numerical Process* (1922). Kolmogorov,
J. Fluid Mech. 13 (1962). Frisch, Sulem and Nelkin, J. Fluid Mech. 87 (1978). Parisi and Frisch (1985). Meneveau and
Sreenivasan, Phys. Rev. Lett. 59 (1987). She and Leveque, Phys. Rev. Lett. 72 (1994). Furstenberg and Kesten, Ann. Math.
Stat. 31 (1960). Oseledets, Trans. Moscow Math. Soc. 19 (1968).
