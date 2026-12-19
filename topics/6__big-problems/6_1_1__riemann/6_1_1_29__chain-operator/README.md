# The chain's own operator

**Tree [6.1.1.29-O](../../../../docs/TREE.md)** · open · 6 Big open problems › 6.1 Riemann hypothesis

> **Dec 2, 2026: the Riemann hypothesis is no longer a goal of this work.** It is taken as given without proof here (unproven) ([AXIOMS.md](../../../../docs/AXIOMS.md), section 4). The findings here stand on their own, as results about ζ's zeros and the tools around them (heat flow, Lee–Yang, Mayer's operator); where the text below speaks of a gap or a route toward the hypothesis, read it as the history of how the finding was reached, not as an open lead.

**Plain result.** Yes, there is a finite operator built from our chain's step whose determinant
vanishes at ζ's zeros, and it is already known: Mayer's transfer operator for the Gauss map
(1991). A 40×40 truncation finds the first four zeros, the first to 15 digits. The zeros enter
as resonances of the chain's cusp, not as notes of a self-adjoint operator, so the operator alone
says nothing about where they sit. The finding is that the operation's chain step, followed on
its own, lands on Mayer's operator.

## Where the operation led us

This page is a waypoint in the Riemann work, kept because the path matters:

1. The line law's step, run on fractions, is Knauf's chain, whose sums tend to ζ(β − 1)/ζ(β)
   (`knauf-field/`).
2. Finite chains put zeros near ζ's, but with a slow wobble (`length-smoothing/`).
3. The wobble came from the chain's cusp, the parabolic point of the Farey step (`cusp-tail/`,
   `cusp-size/`). The k dial smooths the cusp into q-integers but doesn't remove it (`k-dial-cusp/`,
   `k-is-q/`).
4. Asking for the operator that turns the primes into something finite led back to the chain's
   own step, written as an operator. It is Mayer's (1991), and ζ's zeros live exactly at the cusp
   we kept meeting: they are its echoes.

So the operation pointed at the right object, which mathematicians found by another road. The
operator does not by itself pin those echoes to the line.

## What the operator is

Knauf's chain steps through the Stern–Brocot tree by (u, v) → (u + v, v) or (u, u + v). Group a
run of the same move into one jump and the step becomes the continued-fraction map z → 1/z − n.
Its transfer operator is

  L_s f(z) = Σₙ₌₁^∞ (z + n)^(−2s) f(1/(z + n)),

with β = 2s in the chain's language. Mayer proved that det(1 − L_s²) is Selberg's zeta function of
the modular surface (the surface made by the tree's symmetry group PSL(2, ℤ): a closed-off cone with one long horn, the cusp). That
determinant has two kinds of zeros (picture C):

- **Drum notes**, on Re s = 1/2: the Maass eigenvalues of the surface's Laplacian. A self-adjoint
  operator puts them there, which is the positivity half.
- **ζ's zeros, halved**, at s = ρ/2: they come from how waves scatter off the surface's cusp, the
  same cusp we fitted out in `cusp-tail/`. In the chain these are the poles of Knauf's limit
  ζ(β − 1)/ζ(β), at β = ρ. RH says they sit on Re s = 1/4, but nothing in the operator makes them.

So the finite object exists, and the primes enter it through the scattering, not the spectrum.
That is the Hilbert–Pólya gap restated: we would need the ζ zeros to be drum notes.

## Test against known zeros

| zero | γ | miss at size 40 | miss at a bigger size |
|---|---|---|---|
| 1 | 14.1347 | 2·10⁻¹⁵ | 7·10⁻²¹ (size 52) |
| 2 | 21.0220 | 4·10⁻¹⁰ | |
| 3 | 25.0109 | 2·10⁻⁷ | |
| 4 | 30.4249 | 4·10⁻⁴ | 2·10⁻⁸ (size 52) |

The size needed grows with the height, so this checks the first few zeros only. Sanity checks:
det(1 − L₁) = 5·10⁻¹¹ at size 30 (L₁ keeps Gauss's measure, eigenvalue 1); det(1 + L) vanishes at
the first odd drum note, r = 9.5337, to 10⁻¹¹; a control point between zeros gives about 1.

For comparison, the chain itself at length 33 (8.6 billion states) misses by about 0.001
(`length-smoothing/`). The operator does the same job with 40×40 numbers.

## What the newer work adds

A read of the rounds since November 26 (dial audit, k-is-q, curvature and forces rounds, 120-cell,
time helix) found no operator that touches the primes. The only spectra there are Dirac and Ricci
on the 3-sphere. k-is-q says the k dial would turn this operator into its q-version, which moves
the same zeros rather than making them drum notes.

## Grades

| | worth following? | could reach a proof? |
|---|---|---|
| The chain's operator (Mayer's) | **Yes, as the right object.** It is the finite form of our chain, it hits the zeros fast, and it shows exactly where the gap is: ζ's zeros are scattering resonances of the cusp. Any further work on the chain should go through it. | No, not as it stands. Placing resonances needs something like a positivity for the scattering, which nobody has. This is the famous open problem, and nothing here gets around it. |

## Picture

- `figures/figA_chain_operator.png`: A, |det(1 ∓ L_s)| along Re s = 1/4, dipping at γₙ/2;
  B, along Re s = 1/2, dipping at the drum notes; C, the two kinds of zeros in the s-plane.

## Already known vs new here

Known: all of the mathematics. Mayer, Bull. AMS 25 (1991) (det(1 − L_s²) = Selberg zeta);
Lewis and Zagier, Annals 153 (2001); Efrat (1993); Selberg and Hejhal (zeros at ρ/2 from the
scattering determinant ξ(2s − 1)/ξ(2s)); Prellberg, Fiala, Kleban and Contucci, and Isola (Knauf's
chain and the Farey transfer operator).
Ours: the numerical check here, and reading the operator as the chain's own step, so the cusp we
kept meeting is where ζ's zeros live.

## Files

`mayer.py` (the matrix, on Taylor coefficients at z = 1, using Hurwitz ζ), `roots.py` → `roots.json`,
`root4.py` → `root4.json`, `scan.py` → `scan.json`, `figs.py`.
