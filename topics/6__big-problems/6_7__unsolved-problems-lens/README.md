# Unsolved problems through the mult-add lens

**Tree [6.7-S](../../../docs/TREE.md)** · solid · 6 Big open problems › 6.7 All the problems through the lens

Nov 24, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the author's earlier web page, so it can be read without access to that page. Written Nov 24, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁.

## The short version

The mult-add lens gives a clean picture of almost every famous open problem, but it only gets a real grip where the hard part is secretly a multiplication. Three leads stand out. None of them is new to the literature, but the first is a live open question shaped exactly like the operation's cube.

1. **Integrable equations (most promising, open, cube-shaped):** a family of solitons is a weighted cube. Every equation fills the square (two solitons), only integrable ones fill the 3-cube, and whether filling the 3-cube forces every bigger cube to fill has never been proved. A 2026 preprint claims a family that fills the 3-cube but not the 4-cube. Rating: exact. Known framing (Hirota 1971, Hietarinta 1987), active right now.
2. **Hilbert's 12th problem:** mult-add's finite-order points are the roots of unity shifted by one. They build every abelian number field over the rationals, and the Galois symmetries are mult-add powers. Rating: exact. Classical (Kronecker–Weber); the open part is doing the same over other number fields.
3. **Navier–Stokes:** the mult-add log move (Cole–Hopf) reaches exactly the flows with zero spin (vorticity), so it draws a sharp line around the hard part without touching it. Rating: strong analogy. Ohkitani has pushed this furthest, including a quarter-turn link between Navier–Stokes and Burgers.

Exact restatements with no new grip: the Riemann hypothesis, Birch–Swinnerton-Dyer, P vs NP (blocked by a proven barrier), Lehmer's conjecture. Loose or nothing: Collatz, twin primes, Goldbach, abc, Yang–Mills, Hodge, the Jacobian conjecture, quantum gravity.

## One idea sorts every problem

Mult-add is plain multiplication seen from −1: shift both numbers up by one, multiply, shift back.

```latex
a \oplus b = a + b + ab = (1+a)(1+b) - 1
```

So mult-add cannot, by itself, bridge addition and multiplication. Problems whose difficulty is the clash between + and × (twin primes, Goldbach, abc, Collatz) get a tidy restatement and no grip. Problems where something hard is secretly a product (soliton solutions, Cole–Hopf, roots of unity, the group law on curves) are where the lens bites.

The one move behind all three leads is the mult-add log, log(1 + x), which turns ⊕ into ordinary +. Two landmarks help with the pictures below: −1 is mult-add's absorbing point (−1 ⊕ b = −1 for every b, like 0 for ×), and 0 is its identity. The circle of radius 1 centred at −1 passes through 0, and it comes back in Lead 2.

## Lead 1: Integrable equations and the cube

In Hirota's method an N-soliton solution is the N-cube itself: one term per corner, each corner weighted by the product of the pair weights along its edges. Whether that weighted cube solves the equation is the standard test for integrability.

```latex
\tau = \sum_{S \subseteq \{1,\dots,N\}} \Big(\prod_{i<j \in S} A_{ij}\Big)\, e^{\sum_{i \in S} \eta_i}
```

For N = 2 this is the weighted square 1 + a + b + A·ab. For N = 3 it is the weighted cube with corners 1, 3, 3, 1, and the far corner's weight is A12·A13·A23.

**What I checked.** I built these cubes with exact fractions for equations of the form (DxDt + Q(Dx)) f·f = 0 and tested every corner sum.

| Dispersion Q(k) | Square (N=2) | Cube (N=3) | N=4 to 6 |
| --- | --- | --- | --- |
| k⁴ (KdV) | fills | fills | fills |
| k⁶ (Sawada–Kotera) | fills | fills | fills |
| any blend of k², k⁴, k⁶ | fills | fills | fills |
| k⁸, k¹⁰, k⁴ + k⁸ | fills | fails | fails |

The square always fills, so two solitons tell you nothing. The 3-cube is the real test. In every case I tried, filling the 3-cube was enough for every bigger cube up to 6. I have not confirmed whether the exact KdV/Sawada–Kotera blend appears in Hietarinta's tables, so treat that row as probably known.

**The open question, in the project's language.** Does filling the 3-cube force every higher cube to fill? Practitioners assume yes, and Hietarinta's 1987 classification rests on it, but it has never been proved in general. A November 2026 arXiv preprint claims the family L·(Dx³ + Λ)^(2n+1) fills the 3-cube for every n ≥ 1 and fails the 4-cube, which would settle a conjecture of Gürses and Pekcan. It is not yet peer-reviewed. So the precise frontier is: which weightings let the 3-cube's success propagate up the tower of cubes, and why some stop at 4.

**A second cube, from lattice equations.** Adler, Bobenko and Suris (2003) classified integrable equations on a grid by "consistency around the cube": put values on the corners of a square obeying the equation, extend to a cube three ways, and call the equation integrable when all three routes agree at the far corner. I checked their equation H1, (u − u12)(u1 − u2) = p − q: the three routes agree exactly. Adding a small extra term ε·u·u12 breaks the agreement.

**Geometric picture.** Integrability is a stacking property of weighted cubes: squares always close, cubes close only for special weights, and the open question is whether closed cubes always stack into closed 4-cubes, 5-cubes and beyond. This meets the rule that the answer be geometric: the object is a cube with weighted corners, not a formula that happens to be drawn.

**What it buys and what it doesn't.** It turns "is this equation integrable?" into a question about cubes, which is exactly how the experts already phrase it. It does not give a new criterion yet. The thread testing a weighted-cube ansatz on Fisher–KPP and Kuramoto–Sivashinsky is running this same test; expect those to fill a square at best, with the special Ablowitz–Zeppetella wave for Fisher–KPP as the known exception.

## Lead 2: Hilbert's 12th problem and roots of unity

Mult-add's points of finite order are exactly the roots of unity shifted down by one, and those points generate every abelian number field over the rationals.

**Seen through mult-add.** Mult-adding x to itself n times gives (1+x)ⁿ − 1. Setting that to 0 gives x = ζ − 1, where ζ is an n-th root of unity. The Galois symmetries of these fields act as mult-add powers: the symmetry that sends ζ to ζᵃ sends x to the a-fold mult-add of x with itself. I checked this for n = 7 and a = 3.

**Geometric picture.** The torsion points sit on the circle of radius 1 centred at −1, through 0. The minimal polynomial of ζ₇ − 1 is the 7th row of Pascal's triangle with its top corner removed:

```latex
x^6 + 7x^5 + 21x^4 + 35x^3 + 35x^2 + 21x + 7
```

Those are the layers of the 7-cube. Every coefficient is divisible by 7 and the last is not divisible by 49, which proves the polynomial cannot factor (Eisenstein's criterion). The textbook proof that cyclotomic polynomials are irreducible is literally done in mult-add coordinates, and the cube's layers do the work.

**Why it matters.** Kronecker and Weber showed these points give every abelian extension of the rationals. Hilbert's 12th problem asks for the same kind of explicit generators over other number fields.

- Imaginary quadratic fields: solved with elliptic curves that have extra symmetry (Kronecker's "dream of youth").
- Local fields: solved by Lubin–Tate formal groups, which are deformations of mult-add.
- Totally real fields: solved p-adically by Dasgupta and Kakde (2021).
- General number fields: open.

**What it buys and what it doesn't.** Mult-add is the exact base case of one of Hilbert's problems, with a clean picture. It does not suggest the generators for a new field, and it says nothing about non-abelian groups, which is where the inverse Galois problem stays open.

## Lead 3: Navier–Stokes, and exactly where the move stops

The mult-add log move (Cole–Hopf) turns Burgers' equation into the heat equation in any number of dimensions, but every flow it produces has zero vorticity, and the hard part of Navier–Stokes is vorticity.

**What I checked (3D, symbolic).** Write the velocity as u = −2ν·∇ log φ.

- Its vorticity (curl) is identically zero.
- The Burgers residual is exactly −2ν·∇((φ\_t − νΔφ)/φ), so it vanishes whenever φ solves the heat equation.
- Its divergence is −2ν·Δ log φ. Incompressible flow needs that to be zero, which leaves only potential flows: no spin, no vortex stretching, nothing that could blow up.

**Geometric picture.** Split any flow into a curl-free part and a spinning part. The mult-add log solves the curl-free part completely and cannot see the spinning part. The open problem lives entirely on the side the lens cannot reach.

**The quarter turn shows up here.** Ohkitani (2024) notes that rotating the velocity gradient of 2D Navier–Stokes by 90° gives a system equivalent to Burgers. He interpolates by the angle and finds the flow's good properties degrade as the angle goes from 0 to a quarter turn. In 2017 he built a Cole–Hopf analogue for Navier–Stokes; it does not linearize, and the leftover term ties to a known blow-up criterion.

**Turbulence.** Burgers turbulence is solved exactly through Cole–Hopf (reviewed by Bec and Khanin, 2007). The real turbulence closure problem gets nothing from it.

**What it buys and what it doesn't.** A precise statement of why Navier–Stokes is harder than Burgers, with a picture and a quarter-turn bridge between them. Nothing toward the regularity question itself.

## The perspective tour

Each remaining problem, restated through mult-add: what it looks like, what becomes clearer, and where the lens adds nothing.

### Riemann hypothesis

- **Seen through mult-add:** ζ(s) − 1 is the mult-add of the prime terms 1/(pˢ − 1) over all primes. I checked it numerically at s = 2.
- **Picture:** the zeros are where this infinite mult-add would land on −1, mult-add's absorbing point (reached only through analytic continuation, since the product does not converge there).
- **Clearer:** the Euler product is just the mult-add log turning primes' products into sums.
- **Adds nothing:** this is standard; the deep versions (Borger's λ-rings, Connes and Consani's "field with one element") go far beyond it.

### Birch and Swinnerton-Dyer

- **Seen through mult-add:** every elliptic curve's group law, near its zero point, starts as z1 + z2 − a1·z1z2 + …, which is mult-add to second order whenever a1 is not 0. Pinch the curve to a node and it becomes exactly the mult-add group.
- **Picture:** a donut whose loop shrinks to a point turns into the mult-add circle.
- **Clearer:** it marks the special primes where the curve reduces to mult-add ("multiplicative reduction"). There, p-adic BSD has an extra "exceptional zero" (Mazur–Tate–Teitelbaum 1986, proved by Greenberg–Stevens 1993).
- **Adds nothing:** on the rank question, which is the actual conjecture.

### P vs NP

- **Seen through mult-add:** Boolean OR is a + b − ab, which is mult-add with the signs flipped: OR(a, b) = −((−a) ⊕ (−b)). OR over n inputs expands into inclusion–exclusion over the corners of the n-cube.
- **Picture:** counting satisfying assignments is a signed sum over cube corners.
- **Clearer:** mult-add of n numbers is cheap because it factors; the permanent, the hard counting polynomial, is a sum over cube-like structures that does not factor.
- **Adds nothing:** turning logic into algebra this way is "arithmetization" (used for IP = PSPACE), and Aaronson and Wigderson (2009) proved that techniques built on it alone cannot settle P vs NP.

### Yang–Mills mass gap

- **Seen through mult-add:** mult-add is a one-dimensional group law where order does not matter; Yang–Mills is about gauge groups where order does matter.
- **Adds nothing:** no foothold.

### Hodge conjecture

- **Adds nothing:** I found no structural link.

### Collatz

- **Seen through mult-add:** the family a + b + ab/c is multiplication centred at −c. The odd step 3n + 1 is "multiply by 3 about −1/2", and the even step n/2 is "multiply by 1/2 about 0".
- **Picture:** two zooms with different centres, applied by a rule that depends on parity.
- **Clearer:** the difficulty is that the two centres do not match, which is exactly the + versus × clash.
- **Adds nothing:** the 2-adic version of this is well studied (Lagarias's surveys; Tao 2019 showed almost all orbits get almost bounded).

### Twin primes and Goldbach

- **Seen through mult-add:** call m mult-add prime when m + 1 is prime. A twin prime pair (p, p + 2) is a midpoint m = p + 1 with m − 1 prime and m mult-add prime.
- **Clearer:** it shows the question is about one number being prime in two shifted copies of multiplication at once.
- **Adds nothing:** it is a relabelling; the hard part is the + versus × interaction (the sum–product phenomenon).

### abc conjecture

- **Seen through mult-add:** the polynomial version (Mason–Stothers) is proved with the log derivative f′/f, which is the mult-add log followed by a derivative.
- **Clearer:** whole numbers have no derivative, which is exactly the missing tool. Mochizuki's disputed work tries to pull + and × apart (Scholze and Stix objected in 2018).
- **Adds nothing:** no new tool for integers.

### Jacobian conjecture

- **Seen through mult-add:** formal inverses always exist; the question is whether they are polynomials. Mult-add's own inverse, (a − b)/(1 + b), is not a polynomial.
- **Adds nothing:** no foothold.

### Inverse Galois problem

- **Seen through mult-add:** the abelian case is solved by mult-add's torsion points (Lead 2).
- **Adds nothing:** for non-abelian groups.

### Integrability classification and turbulence closure

- Covered in Lead 1 and Lead 3.

### Quantum gravity

- **Seen through mult-add:** relativistic velocities compose as mult-add of Doppler factors. Some quantum gravity proposals (doubly special relativity, "relative locality") deform exactly this kind of addition law for momenta.
- **Clearer:** it frames those proposals as "change the group law".
- **Adds nothing:** toward quantum gravity itself.

### Lehmer's conjecture (added from the links)

- **Seen through mult-add:** it lives on the multiplicative group: an algebraic number that is not a root of unity cannot have height arbitrarily close to zero. In mult-add coordinates, points off the torsion circle of Lead 2 cannot crowd toward it.
- **Adds nothing:** an exact setting, but no grip on the bound.

## All problems at a glance

| Problem | Link to mult-add | Already in the literature? | Key reference |
| --- | --- | --- | --- |
| Integrable equations (3-cube to N-cube) | Exact, open edge | Yes; frontier active in 2025–26 | Hirota 1971; Hietarinta 1987; Adler–Bobenko–Suris 2003; [2026 preprint](https://arxiv.org/abs/2611.04953) |
| Hilbert's 12th problem | Exact base case | Yes, classical | Kronecker–Weber; Lubin–Tate 1965; [Dasgupta–Kakde 2021](https://arxiv.org/abs/2103.02516) |
| Navier–Stokes regularity | Strong analogy | Yes | Ohkitani [2017](https://eprints.whiterose.ac.uk/113040/), [2024](https://arxiv.org/abs/2408.06529) |
| Turbulence closure | Exact for Burgers only | Yes | Bec and Khanin 2007 |
| Riemann hypothesis | Exact restatement | Yes | Euler product; Borger; Connes–Consani |
| Birch–Swinnerton-Dyer | Exact at special primes | Yes | Mazur–Tate–Teitelbaum 1986; Greenberg–Stevens 1993 |
| P vs NP | Exact, provably not enough | Yes | Shamir 1992; Aaronson–Wigderson 2009 |
| Lehmer's conjecture | Exact setting | Yes | Lehmer 1933 |
| Quantum gravity | Strong analogy | Yes | Amelino-Camelia et al. 2011 (relative locality) |
| Inverse Galois | Exact for abelian groups only | Yes | Kronecker–Weber |
| abc conjecture | Loose | Partly | Mason–Stothers; Scholze–Stix 2018 |
| Collatz | Loose | Yes (2-adic view) | Lagarias; Tao 2019 |
| Twin primes, Goldbach | Loose (relabelling) | n/a | Sum–product: Erdős–Szemerédi 1983 |
| Jacobian conjecture | None | n/a | Bass–Connell–Wright 1982 |
| Yang–Mills mass gap | None | n/a | Clay problem statement |
| Hodge conjecture | None | n/a | Clay problem statement |

The linked references are pages I found while checking; the rest are standard references cited from memory, so check details before quoting them. The numerical and symbolic checks (soliton cubes up to 6, the H1 cube, the 7th roots of unity, the 3D Cole–Hopf limits, ζ(2)) were run when the page was written, with exact fractions and sympy.
