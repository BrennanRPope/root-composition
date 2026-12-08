# Penrose's spin networks: from angles to distances (Dec 1, 2026)

**Tree [4.5.5-O](../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Bridges · follows [0.4.8, perspective maps](../../0__trunk/0_4_8__perspective-maps/README.md) and [3.3.1, the Born rule](../../3__quantum/3_3_1__born-from-operation/README.md) · neighbours: [0.4.4, levels](../../0__trunk/0_4_4__operation-at-levels/README.md) (the operation picks no signature), [0.4.5.3, SU(n)](../../0__trunk/0_4_5__operation-across-lie-families/0_4_5_3__su-n/README.md), [4.5.3, string theory](../4_5_3__string-theory/README.md) (G as an input) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

> **Names:** "spin network" is Penrose's: a graph whose edges carry spins and whose nodes say how they combine. "Unit"
> is one spin-½ strand of a network, Penrose's word. "Lift" is the operation's 1 + k·a, not anything in Penrose. "Dial" is
> the operation's k. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

Brennan, Dec 1, on a call, after hearing that over one complex number the top of the perspective ladder is the Lorentz
group, and that Penrose got three-dimensional angles out of nothing but combining quantum spins but never distances:
"all right let's pick up where he left off".

Checks: [`checks.py`](checks.py) (tools in [`spinlib.py`](spinlib.py)) → [`checks_output.txt`](checks_output.txt),
**13 of 13 pass**, about 2 seconds, each under 1 second (numpy, sympy). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). Lean (core Lean, no mathlib):
[`Lean_4_5_5__SpinNetworks.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_4_5_5__SpinNetworks.lean), 6 theorems,
the exact identities. Claims C44 to C46 in [CLAIMS.md](../../../docs/CLAIMS.md).

## The result first

**Penrose's angles come out exact, and the boosts he lacked are the operation's dial turned real, but no distance unit comes
out.** Move one spin-½ unit from one spin to another and the chance that the second spin grows is exactly the 3D
triangle chance (1 + cos θ)/2 at every size, once each spin j is given the length j + ½, which is half its number of
states 2j + 1, the operation's lift at k = 2. That same j + ½ is the edge length in Ponzano and Regge's tetrahedron, so
distances in three dimensions come out too, but only in units of one spin step: the operation supplies the ruler's marks, not
its size. On the sky, rotations are the operation at an imaginary dial and boosts the operation at a real dial, so the full Lorentz
group is one complex dial, and among all signatures in every dimension only 3 + 1 has a symmetry that is one complex
dial.

**Does it open a lead?** One, and it is a sharpened question rather than a result. The open step on
[0.4.8](../../0__trunk/0_4_8__perspective-maps/README.md) was whether "one complex number" hides the choice of 3 + 1.
Check B1 says what the choice is exactly: 3 + 1 is the only signature, in any dimension, whose rotations and boosts form
one complex algebra; 4 + 0 and 2 + 2 are two real dials each. So the operation gives 3 + 1 if its dial is single and complex.
i is forced on [3.1.8](../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md); "single" is not derived here. The
follow-up, [4.5.5.1](4_5_5_1__one-dial/README.md), narrows it to three requirements (and notes that 0.4.4's round 4 and
round 21 had already picked one time direction). That is
worth one more round, because it is a yes-or-no question about the operation and it bears on the main goal. The distances
half closes as a bound: angles are scale-free (B2), the operation's own scale, its wall, lands on spin −½ where there are no
states (B3), and every known programme (loop gravity, causal sets, 3D gravity) puts its length unit in by hand. The operation
doesn't change that.

![Penrose's experiment and the triangle behind it](figures/1-penrose-experiment.png)

*Figure 1. Left: the experiment, nothing but spins being combined. Middle: the exact chance from the 6j symbol against
the cosine of the angle, for 1600 spin triples up to spin 8. With lengths j + ½ (blue) every point sits on (1 + cos θ)/2;
with lengths j (grey) they scatter off it, most at small spin. Right: the triangle that gives the chance.*

## How we got here

1. We rebuilt Penrose's experiment exactly, from the 6j symbol, expecting agreement with the 3D picture only for large
   spins (P1, P2). It agreed exactly, once the lengths were shifted by ½.
2. We asked why the angles are three-dimensional and not two (P4), and what Penrose's successors did with it.
3. We looked for distances, found Ponzano and Regge already had them (D1), and asked what the operation adds (D2).
4. Then the half Penrose never had: the boosts. The perspective page put the Lorentz group on the sky; here we split it
   into a rotation half and a boost half on one dial (L1 to L3).
5. Then the signature (B1), and the length unit (B2, B3, D3).

## Step 1. Penrose's experiment, rebuilt

Penrose (1971) wanted space to come out of something purely combinatorial. Take a big network that is spin a in one
place (A) and spin b in another (B), the two together making spin c. Pull one spin-½ unit off A and add it to B. B
either grows to b + ½ or shrinks to b − ½, and the chance of each is fixed by recoupling alone, by the 6j symbol of
Racah (1942):

    P(B grows) = (2a + 1)(2b + 2) · {a − ½, ½, a; b, c, b + ½}².

Penrose's point was that if A and B are big, these chances are what you would get if A and B were arrows in ordinary
3D space at some angle θ, with the unit pointing along A and asked whether it points with or against B. The
angle is not put in; it is read off the chances.

**What we expected, and the miss.** We wrote the arrow picture with lengths a, b and c, so that the law of cosines gives
cos θ = (c² − a² − b²)/(2ab), and compared (1 + cos θ)/2 with the exact chance. It is off, by about 1/j (P2: slope
−0.99 on a 3-4-5 triangle scaled from 2 to 128). That is Penrose's result as he stated it, true only in the limit.

**What the numbers said instead.** The exact chances factor (P1, 240 triples, exact fractions):

    P(B grows) = (b + c − a + 1)(a + c − b) / (2a·(2b + 1)),

and that is exactly (C² − (B − A)²)/(4AB) with A = a, B = b + ½ and C = c + ½, which by the law of cosines is
(1 + cos θ)/2. So the chance is a triangle at every size. The lengths are each spin plus ½, measured with the unit in
flight: A has given it (its length is (a − ½) + ½ = a), B hasn't taken it yet (b + ½). Lean proves the algebra
(`transfer_sum`, `transfer_geometry`, `half_turn`); that the 6j symbol gives these chances is checked, not proved.

**The half turn.** (1 + cos θ)/2 = cos²(θ/2), the chance that a spin-½ pointing one way is found pointing along a
direction at angle θ (P3). The half-angle is the "half turn" the [Born page](../../3__quantum/3_3_1__born-from-operation/README.md)
had to take as given (its A2). Here it isn't an extra input: it is what a single unit does, and Penrose's whole
construction is built from units.

## Step 2. Why three dimensions

The angles Penrose gets obey 3D Euclidean geometry, not 2D or 4D. The reason is the group: combining spins is SU(2),
and SU(2) turns a sphere of directions in three dimensions. Check P4 shows the dimension is real, not just a count of
generators: four spin-½ units coupled to zero (the smallest node with a volume) have a triple product J₁·(J₂ × J₃)
with eigenvalues ±√3/4, so the node spans three directions. In a flat 2D world that triple product is zero. This is
the quantum tetrahedron of Barbieri (1998) and Baez and Barrett (1999), and the same operator is loop gravity's volume.

Penrose proved the angle theorem for two networks; Moussouris (1983) extended it to many, and Major (1999) gave the
modern form with operators for quantized directions. All of it is SU(2) and Euclidean: angles in space, no time.

## Step 3. Distances: already there, and what the operation adds

Penrose stopped at angles. Ponzano and Regge (1968), before him, had found that the 6j symbol itself is a tetrahedron:
for large spins

    {6j} ≈ cos(Σₑ (jₑ + ½)·θₑ + π/4) / √(12π·V),

where the jₑ + ½ are the six edge lengths, θₑ the exterior dihedral angles and V the volume. Roberts (1999) proved
it. So distances are already in SU(2) recoupling, in three dimensions; their model is 3D quantum gravity.

![The 6j symbol is a tetrahedron](figures/2-ponzano-regge.png)

*Figure 2. Left: the exact 6j symbol {10 10 10; 10 10 j} (dots) against Ponzano and Regge's tetrahedron with edges
spin + ½ (line). Past j = 17 there is no Euclidean tetrahedron with those edges and the symbol decays instead of
oscillating. Right: the regular tetrahedron, every edge j, from 2 to 40.*

The ½ is the same ½ as in Step 1. What the operation adds is a name for it (D2, Lean `dim_lift`, `casimir_self`,
`length_sq`):

- **the number of states is the operation's lift at k = 2.** (2a + 1)(2b + 1) = 1 + 2(a ∘₂ b): putting two spins together
  multiplies their numbers of states, which is the lift's job (C02). Clebsch and Gordan split that product into the
  lifts of the possible totals, |a − b| to a + b.
- **the length is half the lift**, j + ½ = (2j + 1)/2, and
- **the Casimir is the operation's self-composition**, j(j + 1) = (j ∘₂ j)/2, so L² = j(j + 1) + ¼.

That is a renaming, not an explanation: dimensions multiply whether or not anyone calls it the operation. We keep it because
it shows where the ruler's marks come from (the lift) and, in Step 6, why the ruler has no size.

## Step 4. The half Penrose didn't have: boosts

SU(2) turns the sky; it doesn't boost it. Penrose's own earlier result (1959) was that the Lorentz group acts on the
sky as the perspective maps of one complex number, PSL(2, C), which the [perspective page](../../0__trunk/0_4_8__perspective-maps/README.md)
found at the top of the operation's ladder. Here we split it.

**One axis, one dial (L1).** Fix an axis, so two opposite points on the sky stay put. Rotations about it compose by
adding half-angles, tan(θ/2) by (x + y)/(1 − xy); boosts along it by adding half-rapidities, tanh(η/2) by
(x + y)/(1 + xy). Through the charts of 0.4.8 both are the operation: rotations at dial 2i, boosts at dial 2, with lifts
e^{iθ} and e^{η}. A Lorentz map with an axis has lift e^{η + iθ}: one complex dial, its imaginary part turning and its
real part boosting. The two walls are the axis's two ends on the sky.

![The lift plane and the sky](figures/3-lift-plane-and-sky.png)

*Figure 3. Left: the lift of a Lorentz map with an axis. The unit circle (|lift| = 1) is SU(2), everything Penrose's
spin networks hold; the real axis is the boosts; a spiral does both. Middle and right: the sky under a rotation (every
angle kept) and under a boost (circles stay circles, angles crowd toward the direction of motion).*

**What each half keeps (L2, L3).** SU(2) keeps every angle between directions; a general Lorentz map keeps only the
cross-ratio of four directions, the perspective invariant of 0.4.8 (largest angle change in the run: 1.66 in cosine
units). Every Lorentz map is a rotation after a boost, G = U·H, three numbers each. Spin networks are the U half. The
H half is what the boosts add, and it changes exactly the thing Penrose's construction measures, the angles.

This bridge is known. Twistor theory starts from it (Penrose 1967), and Lorentzian spin foams replace SU(2) by SL(2, C)
(Barrett and Crane 2000; Engle, Pereira, Rovelli and Livine 2008). Freidel and Speziale (2010) wrote spin networks
directly in twistors. What is ours is only the reading: the boost half is the operation's dial turned from imaginary to real.

## Step 5. The signature

[0.4.4](../../0__trunk/0_4_4__operation-at-levels/README.md) found that the operation alone picks no signature (claim C23), and
0.4.8 asked whether "over one complex number" smuggles one in. Check B1 makes the question exact. It computes, for
every rotation-and-boost algebra so(p, q) with p + q from 2 to 5, its centroid: the maps that commute with the whole
algebra. An algebra is secretly one complex algebra exactly when its centroid holds an i (a J with J² = −1).

![Only 3 + 1 is one complex dial](figures/4-signature.png)

*Figure 4. Each box is a signature. Only 3 + 1 is one complex dial, sl(2, C). 4 + 0 is two imaginary dials
(su(2) + su(2)), 2 + 2 two real ones (sl(2, R) + sl(2, R)), and every other signature one real algebra.*

Only (3, 1). In three dimensions and from five up every so(p, q) is a simple real algebra whose complexification stays simple, so
none can hold an i, and the answer stays (3, 1) in every dimension (Cartan's classification; the check runs to five).
In words: *a single complex dial can only be the symmetry of 3 + 1 spacetime.* The isomorphism so(3, 1) ≅ sl(2, C) is
textbook; stating it as uniqueness is a reframing, and the operation adds one link: its dial is one number, and i is forced.
What is not derived is "one". A world with two independent dials would be 4 + 0 (two imaginary) or 2 + 2 (two real).
And Penrose's SU(2) and 2 + 1 gravity's SL(2, R) are both slices of the one complex dial: the imaginary slice and
the real slice.

## Step 6. The length unit: a bound

The last step, the one the brief asked about most: can the operation supply a length? Three tries, all negative. (Follow-up: [4.4.25](../4_4__time-study/4_4_25__cell-unit/) tries one cell of the self-writing log as the unit; it works as a unit of spacetime, but its size still needs ħ and G.)

- **Angles have no size (B2).** Scale every spin by λ and the large-spin chance doesn't move: (3, 4, 6)·λ gives
  0.73045, 0.72930, 0.72918 for λ = 10, 100, 1000, tending to 0.72917. Angles fix shape only.
- **The operation's own scale is its wall (B3).** A dial k with units has a natural scale −1/k. On spins the dial is a pure
  number, k = 2, and the wall is spin −½, the representation with no states (lift 0). So the operation marks a zero, not a
  unit. The marks are spin + ½, counted from that wall.
- **Counting gives proper time, with the density as the unit (D3).** Causal sets get distance by counting (the
  repo's down-set page, 4.4.24, is still on its branch): sprinkle N points in a 1 + 1 diamond, and the longest chain is the longest
  increasing subsequence of a random permutation, 2√N − 1.77 N^(1/6) (Baik, Deift and Johansson 1999; measured 193.8 vs
  191.8 at N = 10000). Proper time is chain length over √(density), so the unit is the density, put in by hand
  (Bombelli, Lee, Meyer and Sorkin 1987; Brightwell and Gregory 1991). Unlike Penrose's angles, this is Lorentzian:
  order gives time.

![Counting gives time-like distance](figures/5-causal-chain.png)

*Figure 5. Left: 400 points sprinkled in a 1 + 1 diamond and their longest chain (red). Right: the chain over √N
approaches 2 from below, as Baik, Deift and Johansson say.*

So everyone gets lengths in their own step, and everyone needs one outside number to say how long a step is. In loop
gravity the area of a surface crossed by spin j is 8πγ·ℓ_P²·√(j(j + 1)) (Rovelli and Smolin 1995; Ashtekar and
Lewandowski 1997). ℓ_P carries Newton's G, and the Barbero–Immirzi parameter γ is fixed only by matching black-hole
entropy (γ ≈ 0.2375 in the count of Domagala, Lewandowski and Meissner 2004). The operation reads √(j(j + 1)) as
√((j ∘₂ j)/2) and the entropy per crossing, log(2j + 1), as the log of the lift; it doesn't give γ or G. We did not try
to fit γ to law values: a number matched after the fact would prove nothing.

![Where each piece of geometry comes from](figures/6-ledger.png)

*Figure 6. The ledger. Green: in hand. Orange: in hand with a choice or a unit put in. Red: missing for everyone.*

## What came after Penrose, read so we don't claim it

- **Angles:** Penrose (1971) for two networks; Moussouris (1983) for many; Major (1999) with direction operators.
- **Distances in 3D:** Ponzano and Regge (1968); Roberts (1999) proved the asymptotics; Turaev and Viro (1992) made it
  a finite topological theory.
- **Areas and volumes in 4D:** loop gravity's spin networks are Penrose's, now states of the gravitational field
  (Rovelli and Smolin 1995); area and volume have discrete spectra (Rovelli and Smolin 1995; Ashtekar and Lewandowski
  1997); the quantum tetrahedron (Barbieri 1998; Baez and Barrett 1999).
- **Dynamics:** spin foams (Reisenberger and Rovelli 1997; Barrett and Crane 1998 Euclidean, 2000 Lorentzian; EPRL 2008,
  where SL(2, C) labels are tied to SU(2) ones by γ).
- **Causal versions:** causal spin networks (Markopoulou and Smolin 1997); causal sets (Bombelli et al. 1987).
- **Twistors:** Penrose (1967); spin networks rewritten in twistors as twisted geometries (Freidel and Speziale 2010).

None of these derives the signature or the length unit; all take G as given.

## Assumptions

- Spins are half-integers; Penrose's experiment is the recoupling ((a − ½, ½)a, b)c → (a − ½, (½, b)b′)c.
- P1 is exact (rational arithmetic) for 240 admissible spin triples with a, b up to 4 and c up to 8; the closed form is
  proved as algebra in Lean, its equality to the 6j chance only checked. P2, P3, P4, D1, D3, L2, L3, B1, B2 are numeric
  (tolerances in the script); D2 and L1 are symbolic (sympy).
- D1 checks Ponzano and Regge's formula on two families; the formula is cited, not derived (Roberts 1999 proves it).
- B1 computes the centroid for p + q ≤ 5 only; the statement for all dimensions rests on Cartan's classification (cited).
- The causal-set check is 1 + 1 dimensions, flat, uniform sprinkling, 20 trials per size.
- "One complex dial" in Step 5 is a hypothesis about the operation, not a consequence of it.

## Known vs new

| claim | status |
|---|---|
| angles from spin-network chances in the large-spin limit | known (Penrose 1971; Moussouris 1983; Major 1999) |
| the chance is exactly (1 + cos θ)/2 for sides a, b + ½, c + ½ at every spin | worked here (a one-line rewrite of the standard 6j with a ½ in it, Edmonds 1957); likely in print in some form |
| (1 + cos θ)/2 = cos²(θ/2), the spin-½ Born chance | known; tying it to 3.3.1's half turn is ours |
| four spin-½ coupled to zero have triple product ±√3/4 | known (Barbieri 1998; Baez and Barrett 1999) |
| 6j ≈ tetrahedron with edges j + ½ | known (Ponzano and Regge 1968; Roberts 1999) |
| number of states = the operation's lift at k = 2; Casimir = (j ∘₂ j)/2; length = lift/2 | reframing (elementary algebra) |
| rotations and boosts about one axis compose by the operation at dials 2i and 2; complex lift e^{η + iθ} | known in substance (complex rapidity, Penrose and Rindler 1984); the dial reading uses 0.4.8's charts |
| SU(2) keeps angles, SL(2, C) keeps cross-ratios; G = U·H | known |
| only so(3, 1) among all so(p, q) is one complex algebra | known (Cartan; the isomorphism so(3, 1) ≅ sl(2, C)); stating it as the signature of a single complex dial is ours |
| longest chain in a 1 + 1 sprinkling ≈ 2√N − 1.77 N^(1/6) | known (Vershik and Kerov 1977; Baik, Deift and Johansson 1999; Brightwell and Gregory 1991 for the causal-set reading) |
| the operation supplies no length unit to spin networks | ours, as a bound (B2, B3) |

## Open

- **Why one dial?** Taken up on [4.5.5.1](4_5_5_1__one-dial/README.md): "single and complex" is exactly one time and
  three space directions, and it comes from three requirements (one law per axis, one wall, a turn about the axis), each
  held on another page, none derived from the axioms alone. Still open there: why the motions that keep an axis compose by
  one law.
- **Penrose's experiment with boosts.** What replaces "move one unit" in SL(2, C)? The unitary representations are
  infinite-dimensional, so there is no unit to move. Lorentzian spin foams sidestep this with γ; we haven't tried.
- **Composing chances.** We didn't test whether successive transfers compose by any law; only the single chance was
  checked.

## Sources

- R. Penrose, "Angular momentum: an approach to combinatorial space-time", in *Quantum Theory and Beyond*, ed.
  T. Bastin, Cambridge (1971). R. Penrose, "The apparent shape of a relativistically moving sphere", Proc. Camb. Phil.
  Soc. 55 (1959) 137. R. Penrose, "Twistor algebra", J. Math. Phys. 8 (1967) 345. R. Penrose and W. Rindler,
  *Spinors and Space-Time*, vol. 1, Cambridge (1984).
- G. Racah, "Theory of complex spectra II", Phys. Rev. 62 (1942) 438. A. R. Edmonds, *Angular Momentum in Quantum
  Mechanics*, Princeton (1957).
- J. Moussouris, *Quantum Models of Space-Time Based on Recoupling Theory*, D.Phil. thesis, Oxford (1983).
  S. Major, "Operators for quantized directions", Class. Quantum Grav. 16 (1999) 3859.
- G. Ponzano and T. Regge, "Semiclassical limit of Racah coefficients", in *Spectroscopic and Group Theoretical Methods
  in Physics*, North-Holland (1968). J. Roberts, "Classical 6j-symbols and the tetrahedron", Geom. Topol. 3 (1999) 21.
  V. Turaev and O. Viro, Topology 31 (1992) 865.
- C. Rovelli and L. Smolin, "Discreteness of area and volume in quantum gravity", Nucl. Phys. B 442 (1995) 593.
  A. Ashtekar and J. Lewandowski, "Quantum theory of geometry I: area operators", Class. Quantum Grav. 14 (1997) A55.
  A. Barbieri, Nucl. Phys. B 518 (1998) 714. J. Baez and J. Barrett, Adv. Theor. Math. Phys. 3 (1999) 815.
- M. Reisenberger and C. Rovelli, Phys. Rev. D 56 (1997) 3490. J. Barrett and L. Crane, J. Math. Phys. 39 (1998) 3296;
  Class. Quantum Grav. 17 (2000) 3101. J. Engle, R. Pereira, C. Rovelli and E. Livine, Nucl. Phys. B 799 (2008) 136.
- M. Domagala and J. Lewandowski, Class. Quantum Grav. 21 (2004) 5233; K. Meissner, Class. Quantum Grav. 21 (2004) 5245.
- F. Markopoulou and L. Smolin, Nucl. Phys. B 508 (1997) 409. L. Freidel and S. Speziale, "From twistors to twisted
  geometries", Phys. Rev. D 82 (2010) 084041.
- L. Bombelli, J. Lee, D. Meyer and R. Sorkin, Phys. Rev. Lett. 59 (1987) 521. G. Brightwell and R. Gregory, Phys. Rev.
  Lett. 66 (1991) 260. A. Vershik and S. Kerov, Soviet Math. Dokl. 18 (1977) 527. J. Baik, P. Deift and K. Johansson,
  J. Amer. Math. Soc. 12 (1999) 1119.
- É. Cartan (1914) on real simple Lie algebras; A. Knapp, *Lie Groups Beyond an Introduction*, Birkhäuser (2002), for
  the classification and the low-dimensional isomorphisms.

## Files

- `spinlib.py`: the tools (6j chances, spin matrices, Ponzano–Regge, the sky, so(p, q) centroids, longest chains).
- `checks.py`: checks P1 to P4, D1 to D3, L1 to L3, B1 to B3 (about 2 s, each under 1 s); saved run in
  `checks_output.txt`.
- `figures.py`: writes `figures/1-penrose-experiment.png` to `figures/6-ledger.png` (about 3 s).
