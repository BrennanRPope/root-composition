# The operation on SU(3), the strong-force symmetry (Nov 30, 2026)

**Tree [0.4.5.1-O](../../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.5 The operation across the Lie families · follows [0.4.5](../README.md) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Question: where is the operation missing, if we compare it with all of the known Lie algebras? Round 2 of
[0.4.5](../README.md) takes the pieces not yet touched, one page each. This page is the SU(3) piece (the
Lie algebra A2, the symmetry of the strong force). [0.4.5](../README.md) already found that the operation's Cayley lift leaves
SU(3); this round asks *where*, *by how much*, and *what the operation does reach*.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **23 of 23 pass** (0.15 s; numpy).
Figures: [`figures.py`](figures.py) (matplotlib), reading `results.json`.

## The result first

**The operation's miss on SU(3) has an exact, geometric size: it is SU(3)'s cubic Casimir.** The operation's lift
(I + kA)(I − kA)⁻¹ always lands in U(3), one phase away from SU(3), and that phase is

  phase = −2·atan( k³·det H / (1 + k²·tr H² / 2) ),  A = iH,

a function of the two Casimirs only. det H is the d-symbol cubic, (2/3)·d_abc x_a x_b x_c. SU(2) has no cubic Casimir,
which is why the operation works there and starts failing at SU(3), at order k³. The lift stays inside SU(3) exactly on the cone
det H = 0, the elements that sit in an SU(2) direction. This answers, for the unitary family, the open question 0.4.5
left ("a geometric meaning for the k³ miss"). G2 has no cubic Casimir, so its miss has another cause; that stays open.

What the operation does reach, cleanly: its s dial runs SU(3) to all three real forms of A2, through Galilei-type algebras at
s = 0, and its "slope from a group, intercept a vector" form gives SU(3) ⋉ C³ as the s = 0 point of a dial on SU(4).
Those parts are known math (Inönü–Wigner contractions; Cartan's real forms), re-found through the operation.

## The journey

### Step 1. Put two Gell-Mann matrices through the operation's product term

The operation is a ∘ₖ b = a + b + k·ab. At matrix level the new piece is the product ab. For the eight Gell-Mann matrices
(Gell-Mann 1962) that product splits in two (check 2):

  λa λb = (2/3) δab·I + (d_abc + i f_abc) λc.

![The antisymmetric part is the f table, the symmetric part the d table; SU(2) has f only](figures/1-law-product-f-and-d.png)

The antisymmetric half is f_abc, the structure constants; the operation's slopes commute up to k²[A, B], which is the f table
(check 3). That is the "cross product" of round 1, now eight-dimensional. The symmetric half is new: d_abc is a second,
symmetric product that SU(2) does not have (for Pauli matrices the symmetric part is only the dot product times I).
**This is the first sign of where the operation will strain.** The operation's product carries both, and the group SU(3) only wants f.

### Step 2. The bare slope misses, as everywhere

The slope m = I + kA is not unitary: m†m = I − k²A² (check 4). Same as 0.4.5 found for every family. The fix 0.4.5 found
is the Cayley transform, the slope of A ∘ₖ (undo of −A).

### Step 3. Cayley lands in U(3), and the miss is the cubic Casimir

The Cayley lift is unitary but its determinant is not 1 (check 5). Writing A = iH with H Hermitian and traceless,

  det Cayley = z / z̄,  z = 1 + k²·tr H²/2 − i k³·det H,

exactly, on 300 random elements (check 6). And tr H² = 2|x|², det H = (2/3) d_abc x_a x_b x_c (check 7). So **the only
thing pushing the operation out of SU(3) is the d-symbol**, the same symmetric product step 1 showed.

![Left: the miss over the Cartan plane vanishes on three lines. Right: the formula against the computed phase](figures/2-miss-is-cubic-casimir.png)

Read the left picture. The Cartan plane holds the diagonal elements (λ3 across, λ8 up). The phase vanishes on three
lines, where one eigenvalue is zero; λ3 (eigenvalues 1, −1, 0) is on one and works, λ8 (the hypercharge) is off them
and misses (check 8). All of SU(2) works. The miss starts at k³: on a log-log plot the phase has slope 3.00, and its
size is −2k³·det H (check 9).

The same pattern runs up the family: det Cayley = exp(2i·arg Π(1 + ikθj)). For SU(2) it is always 1; from SU(3) on, the
odd elementary symmetric functions of the eigenvalues must cancel (check 10). SU(3) and SU(4) need det H = 0; SU(5) needs
k³e₃ = k⁵e₅.

### Step 4. Where the wall sits

For real k on an su(3) element iH there is **no wall**: the slope's eigenvalues are 1 + ikθ, never zero (check 11).
That matches the compact families in 0.4.5. If instead the element is taken as I + κH (k imaginary, κ = −ik), the wall
det(I + κH) = 1 − κ²·tr H²/2 + κ³·det H = 0 is a cubic surface, again written in the two Casimirs (check 11).

![The wall in the Cartan plane is a triangle around the identity, its corners on the hypercharge axes](figures/3-wall-triangle.png)

In the Cartan plane it is three lines θj = −1/κ, a triangle around the identity, and its corners are diag(−1, −1, 2) =
−√3·λ8 and its two Weyl images (check 12): the wall's corners point along the three hypercharge axes. As κ shrinks the
triangle grows, the same way the scalar wall −1/k moves out as k → 0.

### Step 5. The s dial: SU(3) to every real form of A2

Round 3 of [0.4.4](../../0_4_4__operation-at-levels/README.md) found the 1→2 dial s = ε² takes rotations (s > 0) through
Galileo (s = 0) to Lorentz (s < 0). On SU(3) the same move needs a split of the eight generators into "kept" and
"scaled by ε". SU(3) has two such splits (its two symmetric spaces), and the operation's dial runs on both (checks 13 to 20):

![Killing-form signs against s for both splits](figures/4-s-dial-real-forms.png)

| Split (kept part) | s > 0 | s = 0 (Galilei-type) | s < 0 |
|---|---|---|---|
| u(2) = isospin + hypercharge (λ1, λ2, λ3, λ8) | su(3), CP² | u(2) ⋉ C², the four movers a doublet (isospin ½) | su(2,1), complex hyperbolic plane |
| so(3) (λ2, λ5, λ7) | su(3) | so(3) ⋉ R⁵, the five movers a quadrupole (spin 2) | sl(3, R) |

Jacobi holds for every s, the Killing form flips from all compact to (4, 4) or (5, 3) through a flattened point, and s = −1
is literally su(2,1) and sl(3, R) as matrices. **So the operation's dial reaches all three real forms of A2.** The s = 0
rotor algebra so(3) ⋉ R⁵ is the one nuclear physics uses for rotating deformed nuclei, as the contraction of Elliott's
SU(3) (Ui 1970; Weaver, Biedenharn and Cusson 1973).

### Step 6. The inhomogeneous law: SU(3) ⋉ C³

Taking the slope M from SU(3) and the intercept b from C³ gives maps x ↦ Mx + b that compose as a group, with det M = 1
kept (check 21). The fixed point is x* = (I − M)⁻¹ b, and the wall moves to det(I − M) = 0, where M has eigenvalue 1:
the scalar −1/k becomes "an eigenvalue equal to 1" (check 22). Its Lie algebra is the s = 0 point of a dial on su(4)
split along u(3): su(4) for s > 0, u(3) ⋉ C³ at s = 0 (su(3) acting as the colour triplet, Casimir 4/3), su(3,1) for
s < 0 (check 23). The dial gives u(3) ⋉ C³; su(3) ⋉ C³ is the part with no extra phase.

## Misses kept

- **The plain Cayley lift does not reach SU(3).** It reaches U(3), one phase too many, with the cubic Casimir as the
  price. This bounds the operation: on a group with a symmetric product d (any SU(n ≥ 3)), the operation's lift leaks into U(1).
- **No wall for compact SU(3) with real k.** The wall exists only if k is made imaginary (κH); the operation's real dial alone
  draws no light cone on SU(3).
- **The s dial needs a chosen split.** SU(3) has two, giving different s = 0 algebras; the operation does not pick one.

## Is anything here a lead?

Yes, a small one, and a sharp question with it. Lemire, Popov and Reichstein (2006) proved SL₃ *is* a Cayley group: some
equivariant birational map from the Lie algebra to the group exists, though the classical (1 + A)(1 − A)⁻¹ is not it.
Step 3 shows exactly what the classical map gets wrong (one phase, set by det H). **Open: is their SL₃ map the operation with a
correction that cancels the cubic Casimir?** If so, the operation reaches SU(3) whole, and the obstruction moves to SU(4) and
the exceptionals. We have not read their construction; this is computable with the repo's tools. Why it is worth
following: it would turn a negative result into a precise extension of the operation to the strong-force group.

A speculation, not a claim: the leak lands in U(3) = (SU(3) × U(1))/Z₃, the colour group times a phase, which is the
shape of colour plus baryon number. Nothing here shows the phase *is* baryon number.

## Assumptions

- Checks are numeric on random examples (seed 451, k = 0.7) and exact identities checked to 10⁻¹⁰; they are not proofs.
  The phase formula in step 3 is a two-line identity (det(I + ikH) = 1 − k²e₂ − ik³e₃ for traceless H), stated here without
  a Lean proof.
- Generators are T = iλ/2; the s dial scales the "moving" generators by √s (complex for s < 0), the standard Inönü–Wigner
  scaling. The rotor check uses L = (λ2, λ5, λ7) = 2T.
- Physics readings (strong force, isospin, hypercharge, nuclear rotor) name where the algebras appear; no physical claim
  is tested here.
- "Not found stated" rests on 0.4.5's search plus memory of the standard texts; no new literature search was made.

## Known vs new

- **Known:** the Gell-Mann product, f and d tables (Gell-Mann 1962); the Cayley transform and its failure for SU(n ≥ 3)
  (Cayley 1846; Lemire–Popov–Reichstein 2006; 0.4.5); SL₃ being a Cayley group (LPR 2006); Inönü–Wigner contraction
  (1953); the unitary Cayley–Klein family su(3) → iu(2) → su(2,1) (Herranz–Santander 1999); the three real forms of A2
  (Cartan 1914); the SU(3) → rotor contraction (Ui 1970; Weaver–Biedenharn–Cusson 1973); su(4) → iu(3) → su(3,1) as a
  Cayley–Klein contraction.
- **Elementary, probably known, not found stated:** the exact phase −2·atan(k³ det H / (1 + k² tr H²/2)), and "the
  classical Cayley map lands in SU(n) exactly when the odd parts of Π(1 + ikθ) cancel" (for SU(3): det H = 0).
- **New framing:** reading that phase as the operation's bound on SU(3), with d_abc (the symmetric half of the operation's product)
  as its cause; the wall triangle's corners on the hypercharge axes; the open question whether LPR's SL₃ map is the operation
  plus a cubic-Casimir correction.
