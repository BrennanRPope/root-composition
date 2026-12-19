# The operation on the symplectic family Sp(2n) (Nov 30, 2026)

**Tree [0.4.5.2-O](../../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · round 2 of [0.4.5](../README.md) · also at 7.1.3, 3.4 · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Question: where is the operation missing, if we compare it with all of the known Lie algebras? Round 2 of
[0.4.5](../README.md) takes the pieces not yet touched, one page each. This page is the
symplectic family, type C_n: the matrices that keep the area form ω(v, w) = vᵀJw, the symmetry group of Hamiltonian
mechanics (positions and momenta). [0.4.5](../README.md) had checked one example (sp(4) lands in Sp(4) by Cayley); this
round goes through the family properly.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **36 of 36 pass** (about half a second in
all; numpy). Figures: [`figures.py`](figures.py).

Notation as everywhere in the repo: the operation is a ∘ₖ b = a + b + k·ab, and an element a is the line y = mx + b with slope
m = 1 + k·a and intercept b = a ([0.7](../../0_7__slope-intercept/README.md)). Here a is a matrix A in sp(2n), the
Hamiltonian matrices A = J·S with S symmetric.

## The result first

**The operation reaches the whole symplectic family, and everything it does there is known mechanics.** Three things the operation
already does turn out to be the three classic ways to step a mechanical system forward in time: the bare slope I + kA is
explicit Euler (it leaks energy, by exactly the operation's own miss k²·det A), the operation's undo is implicit Euler (it bleeds energy),
and the operation's own composite of the two, the Cayley transform, is the implicit midpoint rule, which keeps area and energy
exactly. The wall is where that integrator breaks: a step of size h = 2/λ on an unstable motion. Two smaller things fall
out: on Heisenberg matrices the dial k is the size of ħ (the commutator is k times the area), and the s dial takes sp(2)
to the Heisenberg algebra with two stops, not the three it had on rotations.

Is it a lead? **Small.** Nothing here is new mathematics. What it gives the repo is a geometric underpinning we are sure
of (area in phase space) for three things the operation already does, and a second, matrix-level route from the axioms to the
Heisenberg group that sharpens [1.6.1](../../../1__dials/1_6_1__order-dial/README.md). The symplectic box on the
Lie-family map can be coloured "reached, all known".

## The journey

### 1. Try the bare slope first: it leaves the group, by an area

The first thing to try is what the operation hands us: slope I + kA. It is not symplectic. The miss is exact and small:
(I + kA)ᵀJ(I + kA) − J = k²·AᵀJA (check 2). For n = 1, where sp(2) is just the 2×2 matrices with trace 0 and Sp(2) is the
2×2 matrices with determinant 1, the miss is one number: det(I + kA) = 1 + k²·det A (check 3). The bare slope stretches
area by k²·det A. Hold on to that number; it comes back in step 4 as an energy leak.

The operation doesn't keep sp(2n) closed either (A ∘ B leaves it, check 4), but its commutator does:
A ∘ B − B ∘ A = k[A, B], and [A, B] is back in sp(2n) (check 5). So the operation sees the Lie algebra through its commutator,
the same way it did for rotations in [0.4.4](../../0_4_4__operation-at-levels/README.md). In the group, the commutator of two
Cayley images is I + 4k²[A, B] plus terms of order k³ (check 18).

### 2. The fix is the operation's own: compose with the undo of the mirror

[0.4.5](../README.md) found that the Cayley transform (I + kA)(I − kA)⁻¹ is the slope of A ∘ₖ undo(−A). It lands in
Sp(2n) for n = 1, 2, 3 (checks 6, 7), and past rank 2 too: the split form sp(2n, R) and the compact form sp(n)
(the quaternionic unitary matrices) for every n from 3 to 8, and a law-built midpoint run of 1000 steps on a system with
three degrees of freedom keeps its energy and its symplectic form (checks 8 to 10). This is the classical fact that Cayley sends Hamiltonian matrices to symplectic ones,
so the symplectic family is one of the families where the operation's construction works (with rotations and unitary groups;
not SU(n ≥ 3) or the exceptionals).

### 3. Where the wall sits

![sp(2) drawn as a 3D space: a grey double cone of shears, a green vertical axis of turns with no wall, and red and orange hyperboloids where the wall sits for k = 1 and k = 0.6; on the right, Cayley's turn angle 2·arctan(kω) bending below a half turn while a shear's amount grows straight](figures/1-sp2-as-minkowski-space.png)

*Fig 1. Left: every element of sp(2) is a point (a, u, v) with A = [[a, u+v], [u−v, −a]], and det A = −(a² + u² − v²),
so sp(2) is a copy of 3D spacetime with det A as its interval (sl(2) ≅ so(2,1), textbook). Inside the grey cone are turns
(elliptic), on it shears (parabolic), outside it squeezes (hyperbolic). The wall for a given k is the hyperboloid
a² + u² − v² = 1/k² (check 16): only squeezes reach it. Right: what each kind does as k grows.*

- **The operation's wall and Cayley's wall are one set** on all of sp(2n): det(I + kA) = det(I − kA) for every Hamiltonian A
  (check 11), because a Hamiltonian matrix's eigenvalues come in ± pairs. A random non-Hamiltonian matrix fails. In the rest
  of the repo these are two different walls; in this family they coincide.
- **Turns never hit the wall** (check 12). Cayley turns by 2·arctan(kω), not kω (check 15): the angle bends and reaches a
  half turn only as k → ∞. This is the same arctan that breaks SU(3) in 0.4.5.
- **Squeezes hit the wall at k = ±1/λ** (check 13), the light-cone wall of [0.4.4](../../0_4_4__operation-at-levels/README.md)
  round 2 again.
- **Shears have no wall, and there Cayley is exact:** (I + kA)(I − kA)⁻¹ = I + 2kA = exp(2kA) (check 14).

![the complex plane of eigenvalues: green dots on the imaginary axis, purple squares on the real axis, four orange diamonds off both axes, and red crosses at ±1/k](figures/4-where-the-wall-sits-in-sp4.png)

*Fig 4. In sp(4) a fourth kind appears that sp(2) lacks: a quartet ±α ± iβ (a spiral in four dimensions). It never meets
the wall (check 17). Only a real eigenvalue can.*

### 4. The surprise: the operation's three moves are three integrators

To push a spring forward in time by a step h you solve x′ = Ax with A = [[0, 1], [−ω², 0]]. Lay the operation's moves next to
the textbook schemes:

| The operation's move | Integrator | Dial | Energy per step | Check |
|---|---|---|---|---|
| bare slope I + kA | explicit Euler | k = h | × (1 + h²ω²): the area miss k²·det A of step 1 | 20 |
| slope of undo(−A), = (I − kA)⁻¹ | implicit Euler | k = h | ÷ (1 + h²ω²) | 21 |
| Cayley = slope of A ∘ₖ undo(−A) | implicit midpoint | k = h/2 | exact, forever | 19, 22, 23 |

![three panels: a spiral out, a spiral in and a circle in the position-momentum plane; energy rising, falling and flat on a log scale; and det(I − (h/2)A) crossing zero at h = 2/λ for an inverted pendulum](figures/2-the-law-as-an-integrator.png)

*Fig 2. A: forty steps of a spring. The bare slope spirals out, its law-undo spirals in, and their law-composite stays on
the circle. B: the energies. C: an unstable motion (a broom balanced on a hand, eigenvalue λ = 1.5): the midpoint step's
linear solve is singular at exactly h = 2/λ, which is the operation's wall k = 1/λ (check 24).*

The midpoint step is symplectic for nonlinear motion too, checked on a swinging pendulum (check 25). The table's third row
is a known fact in another dress: numerical analysts already write the midpoint rule as an implicit Euler half step
followed by an explicit Euler half step (Hairer, Lubich and Wanner). What the operation adds is the picture: one dial, one
composition, and the energy leak is the same area miss as in step 1.

### 5. Heisenberg: the operation on nilpotent matrices, with k as ħ

The quantum side of phase space is the Heisenberg group. Try the operation on strictly upper triangular matrices
N = [[0, x, z], [0, 0, y], [0, 0, 0]]: N₁ ∘ₖ N₂ has corner z₁ + z₂ + k·x₁y₂, it groups (check 26), and I + kN is never
singular, so there is no wall (check 27; N is quasi-regular, the Jacobson radical case of [K1](../../../../docs/KNOWN-VS-NEW.md)).

![left: a parallelogram spanned by v and w with a loop of arrows round it, labelled "area ω(v,w) = 1.77" and "shift k·ω = 1.24"; right: the s dial with [E,F] = H flat and [H,E] = 2s·E a line through zero, a red line at s = 0 marked Heisenberg](figures/3-heisenberg-and-the-s-dial.png)

*Fig 3. A: going round a loop with the operation brings you back to the same (q, p), shifted along the centre by k times the
enclosed area. B: the s dial on sp(2).*

- **The commutator is k times the symplectic area:** N₁ ∘ N₂ − N₂ ∘ N₁ = k·ω(v₁, v₂) in the corner and zero elsewhere,
  checked on H(2), the four-dimensional phase space (check 28). At k = 0 it is abelian (check 29). So the dial k sets the
  size of ħ, as in [3.4.2](../../../3__quantum/3_4_2__quantum-action/README.md)'s "ħ is the price of a swap per unit area".
- In symmetric coordinates the same law is t₁ + t₂ + (k/2)·ω(v₁, v₂) (check 30), and Sp(4) acts on it by automorphisms
  while a random matrix does not (check 31): that is the Jacobi group Sp(2n) ⋉ H(n), the symmetry of the quantum harmonic
  oscillator.
- **What this sharpens.** [1.6.1](../../../1__dials/1_6_1__order-dial/README.md) found that the scalar affine group is not
  Heisenberg and that you have to act on functions to get there. At the matrix level the operation reaches Heisenberg directly,
  on nilpotent matrices, and k is the size of ħ. The i is still put in by hand (it comes with the wave-function
  representation), so this does not derive quantum mechanics.
- Classical translations: the block law [[A, b], [0, 0]] gives slope I + kA and intercept b + d + kA·d (check 32), the
  inhomogeneous group Sp(2n) ⋉ R²ⁿ (canonical transformations plus shifts), once the slope is made symplectic by Cayley.

### 6. The s dial: two stops, not three (a miss we keep)

Round 3 of 0.4.4 had a second dial s = ε² that runs the rotation algebra through three stops: rotation (s < 0), Galileo
(s = 0), Lorentz (s > 0). Try the same on sp(2) with its basis E, F, H ([E, F] = H, [H, E] = 2E; check 33): scale E and F
by ε and H by ε². The brackets become [E, F] = H, [H, E] = 2s·E, [H, F] = −2s·F, a Lie algebra for every s (check 34).

- s = 0 is the Heisenberg algebra, with H central: the ħ direction (check 36). So the dial runs symplectic mechanics into
  the quantum commutator.
- **But s < 0 is not a third kind.** Both signs give sp(2) back (Killing form of the same signature, check 35). On
  rotations the sign of s was the difference between turning and boosting; here it is only a relabelling. The s dial has
  two stops on the symplectic family. This bounds the dial: its three-way split is a property of the rotation family, not
  of the dial itself.

## What's left open

- **n > 8, and the wall past rank 2.** Cayley is run up to n = 8; the wall coincidence up to n = 3. The cited theorems
  cover all n.
- **The metaplectic double cover** (the Weil representation, Sp(2n) lifted to act on wave functions) was not tested. It is
  the symplectic version of the half turn in 0.4.4 and would be the natural round 2.
- **Higher-order integrators from the axioms.** Composing midpoint steps with chosen weights gives symplectic methods of any
  order (Yoshida 1990). Whether the operation's dial picks those weights is untried; we expect not, since the weights come from a
  separate order condition.

## Lean

None yet. The algebra in steps 1, 2, 4 and 5 is matrix identities that could be stated in core Lean over a commutative ring
for 2×2 matrices; the wall coincidence (check 11) needs eigenvalues and would need Mathlib.

## Assumptions

- Checks are numeric on random examples (seed 451, k = 0.7) and on hand-picked matrices, not proofs. The nonlinear pendulum
  check uses a finite-difference Jacobian (step 10⁻⁶).
- sp(2n) is taken in the standard form with J = [[0, I], [−I, 0]]; Sp(2n) means the real symplectic group.
- "Both signs of s give sp(2)" rests on the Killing form of a 3-dimensional real algebra being nondegenerate and indefinite,
  which classifies it as sl(2, R).
- The integrator table is for linear motion; the nonlinear statement is checked on one pendulum and is the cited theorem.

## Known vs new

- **Known:** Cayley maps Hamiltonian to symplectic matrices, and Cayley/implicit midpoint is symplectic (Feng Kang, "On
  difference schemes and symplectic geometry", 1985; Feng Kang, *J. Comput. Math.* 4 (1986) 279–289; Hairer, Lubich and
  Wanner, *Geometric Numerical Integration*, 2nd ed. 2006, which also writes midpoint as implicit Euler then explicit Euler
  half steps). Eigenvalues of Hamiltonian matrices in ± pairs and quartets (Williamson 1936; Meyer, Hall and Offin,
  *Introduction to Hamiltonian Dynamical Systems*). sl(2, R) ≅ so(2, 1) and the elliptic/parabolic/hyperbolic split
  (textbook). The Heisenberg group as unitriangular matrices (Weyl 1928) and as the circle group of a nilpotent algebra
  (Jacobson 1945). The ħ → 0 limit of Heisenberg to an abelian group (Bayen et al., deformation quantization, 1978). The
  contraction sl(2) → Heisenberg (Nesterenko and Popovych, *J. Math. Phys.* 47 (2006) 123515). The Jacobi group
  Sp(2n) ⋉ H(n) (Eichler and Zagier 1985; Berndt and Schmidt 1998). The affine symplectic group (Guillemin and Sternberg,
  *Symplectic Techniques in Physics*, 1984). Yoshida, *Phys. Lett. A* 150 (1990) 262.
- **New framing (likely folklore, not found stated this way):** the operation's bare slope, undo and composite read as explicit
  Euler, implicit Euler and midpoint on one dial, with the energy leak equal to the bare slope's area miss k²·det A; the
  law's wall and Cayley's wall coinciding on sp(2n); the operation's k as the size of ħ on Heisenberg matrices; the s dial's two
  stops on sp(2) as a bound on the dial.
- **Not claimed:** any new theorem.
