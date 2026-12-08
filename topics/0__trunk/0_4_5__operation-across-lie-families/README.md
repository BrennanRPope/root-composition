# The operation across the Lie families: what is already known (Nov 30, 2026)

**Tree [0.4.5-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · follows [0.4.4](../0_4_4__operation-at-levels/README.md) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Brennan, Nov 30, on a call: "I need to adapt the law to all of these families, not just one." The families are the simple
Lie algebras: A, B, C, D (unitary, odd and even rotations, symplectic) and the five exceptionals G2, F4, E6, E7, E8. Then,
in the chat: "Can you look for existing work on this exact problem? Because it feels like maybe we're retreading old ground."

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **20 of 20 pass** (under a second; numpy).

## The result first

**Most of the road is already paved, and the literature has already found where it ends.** Taking the slope m from a Lie
group and the intercept b from a vector space it acts on is the classical inhomogeneous group G ⋉ V (Poincaré, Euclidean).
Turning a Lie-algebra element a into a group element with "1 + k·a" is, done properly, the **Cayley transform**, and its
reach has been mapped: it works for the rotation, unitary and symplectic groups, it already breaks for the special unitary
groups SU(n) with n ≥ 3, and it does not work for any exceptional group (Lemire, Popov and Reichstein 2006; Lu and Ye 2024).

What we found in the journey, in pictures-in-words:

1. **The bare lift leaves the family.** For a rotation generator A, the slope I + kA is not a rotation; it misses by exactly
   −k²A² (check 3). The operation's lift is the Cayley transform's first-order shadow.
2. **The Cayley transform is the operation's own construction.** (I + kA)(I − kA)⁻¹ is the slope of A ∘ₖ (the operation's undo of −A)
   (check 4). So the fix stays inside the axioms: compose a with the inverse of its mirror.
3. **Where it works:** so(n), so(1,2) with its boosts, sp(4, R) and u(3) all land in their groups (check 5). The wall is
   where I − kA is singular: never for a compact family with real k, at k = 1/λ for a boost with eigenvalue λ (check 7),
   which is round 2's light cone again.
4. **Where it breaks, and why.** A weight iθ is sent to the angle 2·arctan(kθ), and arctan doesn't add. In SU(3) the
   three weights sum to zero, but their Cayley angles don't, so the determinant drifts off 1 (check 6). G2 fails the same
   way: its seven weights obey α + β = γ, the Cayley image is still a rotation of R⁷ but no longer keeps the octonion
   product, and the miss starts at order k³, exactly where Cayley and the exponential first differ (check 8).

So "1 + k·a in every family" exists only as the exponential (or as Cayley where it works). The operation gives a clean group
in the compact classical families and stops at SU(n ≥ 3) and the exceptionals: a negative result we keep, because it
bounds the operation.

**Rounds.** [0.4.5.1](0_4_5_1__su3/README.md): SU(3), where the Cayley lift's miss is the cubic Casimir. [0.4.5.2](0_4_5_2__symplectic/README.md): the symplectic family Sp(2n) in full (the operation's three moves are three integrators; k as the size of ħ on Heisenberg matrices). [0.4.5.3](0_4_5_3__su-n/README.md): SU(5) and up, where the miss is one phase set by the odd Casimirs, zero only on the so(n) directions up to basis.

## What is known, by whom

| Piece of the plan | Known as | Sources |
|---|---|---|
| The operation a + b + k·ab, slope 1 + k·a multiplying | ring theory's circle operation; a is quasi-regular when 1 + a is a unit; the Jacobson radical is the biggest ideal of such elements | Perlis 1942; Jacobson 1945 (already on [K1](../../../docs/KNOWN-VS-NEW.md)) |
| Slope from a group G, intercept a vector b | inhomogeneous (affine) group G ⋉ V; Poincaré ISO(1,3), Euclidean ISO(n) | every Lie-groups text; Wigner 1939 for Poincaré |
| "1 + k·a" turned into a group element | the Cayley transform (1 + A)(1 − A)⁻¹ | Cayley 1846 |
| Cayley across groups | **"usually no", with a few exceptions**; for SL_n it exists only for n ≤ 3 (birational, equivariant version) | Lemire, Popov, Reichstein, "Cayley groups", J. Amer. Math. Soc. 19 (2006) 921–967 |
| Cayley as a map from any representation | the generalized Cayley map; for the spin representation of Spin(V) it is the classical one | Kostant and Michor, arXiv math/0109066 (2001) |
| Which irreducible representations take the classical Cayley transform | only the standard representations of A1, Bn, Cn (n ≥ 3), Dn (n ≥ 3), and one spin representation of D4; no exceptional group appears | Lu and Ye, "The Cayley transform on representations", arXiv 2411.02071 (2024) |
| One dial running across signatures (Galileo ↔ Einstein ↔ rotation) | contractions; Cayley–Klein (quasi-simple) algebras | Inönü and Wigner 1953; Herranz and Santander, "The three main families of CK algebras" (orthogonal, unitary, quaternionic unitary in one scheme), arXiv math-ph/9907021 |
| Contracting any Lie algebra by a grading, exceptional ones included | graded contractions | de Montigny and Patera, "Discrete and continuous graded contractions of Lie algebras and superalgebras" (1991) |
| Octonions to F4, E6, E7, E8 | Jordan algebras and the Freudenthal–Tits magic square | Freudenthal 1964; Tits 1966; Barton and Sudbery 2003; Baez, "The octonions", Bull. AMS 2002 |

## What looks open

- **A single k across all families at once.** Herranz–Santander run their parameters ω across the three classical
  families, and graded contractions reach the exceptionals, but we found no paper that runs one law-style dial with a
  wall through A to E8. The likely honest version is not Cayley (which fails there) but the exponential, or Cayley in the
  magic-square Jordan algebra rather than the group. Not found in print; a specialist search would settle it.
- **Reading the failure as the operation's bound.** The k³ miss for G2 and SU(3) is a measurable number: how far the operation's
  construction strays from the family. Whether it has a geometric meaning (a curvature of the family in its ambient
  rotation group) is open.

## Name clashes

- **Affine Lie algebra** means an affine Kac–Moody algebra (Kac, *Infinite-dimensional Lie algebras*), not "the operation's
  y = mx + b on a Lie algebra". Say "the inhomogeneous group G ⋉ V" or "the operation on family G".
- **Cayley group** (Lemire–Popov–Reichstein) means a group with an equivariant birational map to its Lie algebra, not a
  group built from the Cayley–Dickson ladder or the Cayley octonions.
- **Cayley–Klein** names the geometries and algebras of the signature dial; it is unrelated to the Cayley transform except
  by person.

## Assumptions

- Checks are numeric on random examples (seed 45, k = 0.7), not proofs. The G2 check builds the octonions from one Fano
  plane table and finds G2 as their 14-dimensional derivation algebra.
- The classification claims (which groups take Cayley) are the cited authors' theorems, read from their abstracts and
  pages; we did not re-prove them. The exceptional case is inferred from Lu and Ye's "only" list, and our G2 check agrees.
- "Not found in print" rests on one search session (arXiv, web), Nov 30, 2026.

## Known vs new

- Known: everything in the table above, and checks 1, 2, 3, 5, 6 and 7 (textbook facts).
- New framing (probably known, not found stated this way): the Cayley transform as the slope of A ∘ₖ (undo of −A), and
  reading SU(n ≥ 3) and exceptional failure as the operation's bound, with the k³ onset.
