# Why only one complex dial? (Dec 1, 2026)

**Tree [4.5.5.1-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Bridges › 4.5.5 Penrose's spin networks · follows [4.5.5](../README.md) · neighbours: [0.4.4, levels](../../../0__trunk/0_4_4__operation-at-levels/README.md) (round 4: what picks one time and three space), [4.2.5.17, round 21](../../4_2_5__forces-as-curvature/4_2_5_17__round21/README.md) (why Lorentzian), [3.1.8, rotations force i](../../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

> **Names:** the "sky" is the sphere of directions a moving observer sees, as on [0.4.8](../../../0__trunk/0_4_8__perspective-maps/README.md).
> An "axis" here is one direction and its opposite, two points of the sky, not 0.4.8's axis of a perspective map.
> "Dial" is the operation's k; a "number system" is where k and the values live (real, complex, split-complex with
> u² = +1, dual with ε² = 0, quaternion). "Turn" is a rotation, "boost" a change of speed. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

Question (Dec 1): only 3 + 1 spacetime has a symmetry that is one complex dial, and nothing yet explained why the dial
is single. Why would there be only one single complex dial?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **12 of 12 pass** (numpy, about 0.4 s).
Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Lean:
[`Lean_4_5_5_1__OneDial.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_5_5_1__OneDial.lean), 6 theorems,
core Lean, no `sorry`.

## The result first

**A single complex dial means exactly one time direction and three space directions. Three requirements produce it.
We already hold each of them on another page, but none follows from the axioms alone.**

1. **One law per axis (the cap: three space directions or fewer).** The motions that keep one direction fixed should
   compose by one commuting law, the way the operation's values do. They are a boost along the axis and the turns about it.
   The turns about an axis in d space directions form SO(d − 1), which commutes only when d ≤ 3. Quaternions (5 + 1)
   and octonions (9 + 1) fail.
2. **One wall (exactly one time direction).** The operation's lift 1 + k·a should fail to have an inverse at one point only,
   as it does on the real line. A split-complex dial has a whole light cone of walls, and it is really two
   independent laws (Lean). Two or more time directions also fail the arrow of time: a timelike circle turns future
   into past. This is the same condition 0.4.4 reached through convexity and round 21 through "no time loops".
3. **A turn about the axis (at least three space directions).** Spin ½ needs SU(2), with three turns that don't
   commute, and quantum mechanics needs i ([3.1.8](../../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md)).
   A real dial gives boosts only (2 + 1).

Only the complex numbers pass all three, and they give 3 + 1 (figure 5).

**Does it open a lead?** Yes, a modest one. The question "why one dial?" turns into one sharp question: why should the
motions that keep a direction compose by one law? That requirement is the closest of the three to the operation itself. It is
the operation's own commuting, applied to geometry. It is also the only one of the three that caps space at three
directions, and it caps it without any appeal to quantum readouts. The 0.4.4 route needed "two systems are read from
their parts" (local tomography) to get three; this route gets the cap from the shape of the motions around an axis.
Requirement 2 is not new. It is the third time the repo has found "one time direction", now tied to the arrow of time
and to the operation's single wall. Requirement 3 is a lower bound that Penrose's spin networks bring with them. The honest
summary: "single" is not derived, but it is now three plain requirements, each with a geometric picture, instead of one
unexplained fact.

A correction to 4.5.5: that page said "single" was not derived and did not say that
[0.4.4's round 4](../../../0__trunk/0_4_4__operation-at-levels/README.md) and
[round 21](../../4_2_5__forces-as-curvature/4_2_5_17__round21/README.md) had already picked one time direction (by
convexity and by no time loops) and three space directions (0.4.4, by local tomography, inside a fixed four
dimensions in round 21). This page adds a second route to three space directions and ties both to the single dial.

## How we got here

4.5.5's centroid test asked which rotation-and-boost algebras so(p, q) are secretly one complex algebra; only so(3, 1)
is. That test takes the signature as given. To ask *why*, turn it round: start from the dial and ask which number
system it lives in. Every number system gives a sky (the line over it, closed up with a point at infinity), a
spacetime (2×2 Hermitian values, whose determinant is the distance), and a Lorentz group (2×2 matrices acting on the
sky by y = (αx + β)/(γx + δ)). Then look at one axis.

## Step 1. Look at one axis

Fix one direction and its opposite: the points 0 and ∞ of the sky. The motions that keep both fixed are
z ↦ p·z·q⁻¹. Over the complex numbers that is z ↦ m·z, multiplication by one number m = e^(η + iθ). Its size
|m| = e^η is the boost along the axis, and its angle θ is the turn about it. Composing two such motions multiplies
the m's, and multiplying lifts *is* the operation: (1 + k·a)(1 + k·b) = 1 + k·(a ∘ₖ b) (check A2). So on the complex sky,
the symmetries of one axis are exactly the operation at one complex dial, which is what 4.5.5 saw from the other side.

![The motions that keep one axis, on each number system](figures/1-axis-motions.png)

*Figure 1. The motions that keep the points 0 and ∞, drawn on each number system's sky chart. Real: boosts only,
points slide along the line. Complex: every orbit is a spiral, one complex number doing both boost and turn.
Split-complex: the two light-cone coordinates u = x + y and v = x − y scale independently, so it is two dials, and the
red cross is the wall. Dual: a scaling plus a slide along a null line. Quaternions: seven generators, six of them turns,
and the heat map shows which pairs fail to commute (white is zero).*

Check A1 makes the table exact. A3 adds the spacetime each number system gives, from the determinant
t² − z² − |w|² of a 2×2 Hermitian value:

| Number system | Motions keeping an axis | Commute? | Elliptic turns (rotations) among them | Spacetime |
|---|---|---|---|---|
| real | 1 | yes | 0 | 2 + 1 |
| **complex** | **2** | **yes** | **1** | **3 + 1** |
| split-complex | 2 | yes | 0 (two Lorentz boosts, hyperbolic turns) | 2 + 2 |
| dual | 2 | yes | 0 (a Galilean boost, a parabolic turn, and a slide) | degenerate (a null direction) |
| quaternion | 7 | no | 6 | 5 + 1 |
| octonion | no group | no | | 9 + 1 (Kugo and Townsend) |

Only one row is "one dial, and it turns": complex.

## Step 2. First try: does the operation's grouping decide it? Only half

The operation groups: (a ∘ b) ∘ c = a ∘ (b ∘ c). With quaternion values and a quaternion dial, it doesn't. The difference
is exactly k(ka − ak)bc (check R1b, 200 random quaternions, to 5·10⁻¹⁴). It vanishes only when the dial commutes with
everything, and the only quaternions that do are the real ones. Lean has a concrete witness: k = i, a = j and
b = c = 1 give two answers that differ by −2j (`quat_law_not_grouped`).

That looked like the answer, but it is only half of one. Grouping rules out a *quaternion dial*, but quaternion
*values* with a real dial group perfectly well, and their spacetime is still 5 + 1. A miss, kept: the operation's grouping
does not cap the dimension. What caps it is the next step.

## Step 3. Requirement 1: one law per axis

The operation is commutative: a ∘ b = b ∘ a. If the motions that keep an axis are to compose by one law, they have to
commute. Those motions are a boost along the axis times the turns about it, and the turns about one axis in d space
directions are the rotations of the d − 1 directions across it, SO(d − 1). Rotations of a plane (d − 1 = 2) commute:
angles add. Rotations of anything bigger don't (check R1a: the largest |AB − BA| is about 10⁻¹⁶ for SO(2), 1.8 for
SO(3) and 2.0 for SO(4)). The turn counts in step 1 are exactly these: 0 for real, 1 for complex, 6 = dim SO(4) for
quaternions.

![Turns about an axis commute only in three space directions](figures/2-turns-commute.png)

*Figure 2. Left: in three space directions the turns about an axis are the turns of the plane across it, and two of
them give the same result in either order, so one dial covers them. Middle and right: with four or more space
directions, the turns about an axis include the turns of a three-dimensional space across it, and a quarter turn A then
B differs from B then A.*

So "each axis is one law" allows at most three space directions. It rules out 5 + 1 and 9 + 1, which the operation's
grouping (step 2) did not.

## Step 4. Requirement 2: one wall, so time has an arrow

On the real line the operation's lift 1 + k·a loses its inverse at one point, the wall −1/k. Carry that over: the dial's
number system should have no other place where multiplying can't be undone (no zero divisors). The complex numbers and
quaternions pass. The split-complex numbers fail: (1 + u)(1 − u) = 0, so the wall is a pair of crossing lines (check
R2b). A split dial is then not one dial at all. In the coordinates u = x + y and v = x − y it is two plain laws running
side by side (Lean: `split_law_u`, `split_law_v`; check R2a). The dual numbers fail too, with a wall that is a whole
line.

![One wall or many](figures/3-split-is-two.png)

*Figure 3. Left: where the lift has no inverse, for a dial k = 1. Complex: the single point −1. Split-complex: two
lines, a light cone, through −1. Dual: one line. Right: compose twelve split-complex values in turn. Their u and v
coordinates (dots) are exactly what the plain law gives on u alone and on v alone (lines): two independent dials.*

The same condition reads in spacetime as "exactly one time direction". With one time direction the set of timelike
directions has two pieces, future and past, and nothing timelike joins them. With two or more, a circle in the time
plane stays timelike all the way round and carries the future into the past (check R2c, for every split of four
directions). An arrow of time, which the repo's time pages ask for (C25's append-only log has one before and one
after for every write), needs the two pieces kept apart. So one wall, one time, and an arrow are one requirement.

![Past and future kept apart only with one time](figures/4-one-time.png)

*Figure 4. Left: one time and two space directions. The light cone has two halves, future (orange) and past (blue),
and they meet only at the tip. Right: two times and one space. Timelike directions are everything outside the grey
cone, all in one piece, and the red circle stays timelike while it turns "future" into "past".*

This is not new in the repo. [0.4.4 round 4](../../../0__trunk/0_4_4__operation-at-levels/README.md) reached it as
convexity ("mixing two values on the identity's side never lands on the wall") and
[round 21](../../4_2_5__forces-as-curvature/4_2_5_17__round21/README.md) as "no closed time loops". All three are the
same theorem about cones (Koecher, Vinberg). What this page adds is the operation-side picture: the split dial is literally
two laws, and its wall is a cone instead of a point.

Euclidean 4 + 0, the other two-dial world from 4.5.5, fails here too. It has no time direction at all: no boost along
any axis, and nothing for an arrow to point along.

## Step 5. Requirement 3: a turn about the axis

Requirements 1 and 2 leave two rows, real (2 + 1) and complex (3 + 1). The real dial has no turn about an axis; its
axis motions are boosts only (check R3). Penrose's spin networks begin with spin ½, which needs SU(2): three turns that
don't commute ([J_x, J_y] = iJ_z). The turns of a plane, all that 2 + 1 has, are one generator, too few. Quantum
mechanics needs the same thing from another side: [3.1.8](../../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md)
shows that energy as a turning rate forces one quarter turn J with J² = −1, shared by the whole world. That shared i is
the turn in the dial. So requirement 3 is the lower bound that spin and quantum bring.

## Step 6. The sieve

![The sieve](figures/5-sieve.png)

*Figure 5. Each number system against the three requirements. Only the complex numbers pass all three, and their
spacetime is 3 + 1. The footnote says where each requirement comes from and that each is a requirement we hold, not
a theorem of the operation.*

Check S1 runs the sieve from the computed properties: only complex survives. Check S2 reruns 0.4.4's other route,
"two systems are read from their parts" (9, 16, 36 parameters from the parts against 10, 16, 28 for the whole), and it
also picks complex. Two different routes land on the same number system.

## What didn't force it (kept as bounds)

- **The operation by itself.** Every number system above runs the operation, and the operation allows every signature (C23). The operation
  doesn't choose. The three requirements do.
- **The operation's grouping.** It rules out a quaternion dial but not quaternion values with a real dial (step 2). It
  doesn't cap the dimension.
- **The k = 2 lift and the half step.** The lift 2j + 1 and the half-integer spins exist wherever SU(2) acts, in three
  space directions or more. They give requirement 3's lower bound and nothing above it.
- **Associativity, inverses and the half turn.** 0.4.4 already found that these pick nothing (the Euclidean
  quaternions have all three).

## Assumptions

- The page works with the standard models: the sky as the projective line over a number system, spacetime as 2×2
  Hermitian values with the determinant as distance, the Lorentz group as 2×2 matrices acting by Möbius maps. Octonions
  enter only through the known determinant formula; no octonion matrices are built.
- The three requirements are positions, not theorems: (1) the motions that keep an axis compose by one commuting law;
  (2) the dial's number system has no zero divisors, read in spacetime as one time direction; (3) there is a turn about
  the axis. The checks show what each requirement does, not that it holds.
- Check A1 identifies the axis motions as z ↦ x·z − z·y (their generators) and counts turns by the sign of the trace
  form. That is standard but is a numerical rank and sign count, not a proof.
- R1a samples random rotations (50 pairs per dimension); R1b samples 200 random quaternions; R2c samples 20,000 vectors
  for one time direction and uses one explicit circle for the others.
- Lean proves only the split-law identities, the complex size identity and the integer quaternion witnesses. The
  classification, the commuting test, the general grouping identity and the time-orientation statement are checked
  numerically or are standard.

## Known vs new

| Claim | Status |
|---|---|
| The motions fixing two points of the sky over C are z ↦ m·z, m ∈ C×: boost times turn (a Cartan subgroup of SL(2, C)) | Known (standard Lie theory; the little group of a null direction pair) |
| 2×2 Hermitian values over R, C, H, O give 2 + 1, 3 + 1, 5 + 1, 9 + 1; over split-complex numbers 2 + 2 | Known: Kugo and Townsend 1983, Sudbery 1984, Baez and Huerta 2010; split case in Yaglom 1979 |
| SO(m) is commutative only for m ≤ 2 | Known (elementary) |
| The split-complex numbers are R ⊕ R, so a split dial is two independent laws; their zero divisors make a light-cone wall | Known as algebra (Clifford 1873, Yaglom); the operation reading is in 0.4.4; the Lean identities are new here as a statement about the operation |
| The operation with a quaternion dial groups only if the dial is real: (a∘b)∘c − a∘(b∘c) = k(ka − ak)bc | The identity is a one-line computation; stated for the operation, new here |
| Only one time direction lets past and future be kept apart (time orientation; convex positive cone) | Known: Koecher 1957, Vinberg 1963; Tegmark 1997 argues for one time from predictability; already in 0.4.4 and round 21 |
| "Single complex dial" = one law per axis + one wall + a turn, and only C passes all three | New here (a reading). Each part is known math; tying them to the operation's dial and to the repo's time and spin pages is ours |
| Requirement 1 caps space at three directions without quantum readouts | New here as a route; it rests on a requirement we hold, not on a theorem |

## Open

- **Why one law per axis?** This is the lead. If the operation is how motions compose, the motions that keep a direction
  fixed should be one law. Can that be said from inside the axioms, for example from the self-writing log on a line
  (C28, C30), where one direction's log is the one-dimensional law? A test: write the log on a grid with more than
  one space direction and see whether the motions that keep a row's direction act on it by the operation only in three.
- **One wall from the log.** The append-only log (C25, a hypothesis) has one before and one after for every write.
  Does that, stated carefully, rule out a split dial directly, without going through spacetime cones?
- **The turn from the log.** Requirement 3 comes from spin and quantum. Is there a reason in the time pages that an
  axis must carry a turn?

## Sources

- T. Kugo and P. Townsend, "Supersymmetry and the division algebras", Nuclear Physics B 221 (1983) 357–380.
- A. Sudbery, "Division algebras, (pseudo)orthogonal groups and spinors", J. Phys. A 17 (1984) 939.
- J. Baez and J. Huerta, "Division algebras and supersymmetry I", Proc. Symp. Pure Math. 81 (2010).
- I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer 1979 (the three planar number systems).
- W. K. Clifford, "Preliminary sketch of biquaternions", Proc. London Math. Soc. 4 (1873).
- M. Koecher, "Positivitätsbereiche im Rⁿ", Amer. J. Math. 79 (1957); E. B. Vinberg, "The theory of convex homogeneous
  cones", Trans. Moscow Math. Soc. 12 (1963).
- M. Tegmark, "On the dimensionality of spacetime", Class. Quantum Grav. 14 (1997) L69.
- R. Penrose, "Angular momentum: an approach to combinatorial space-time" (1971), for spin ½ as the starting point.
- In the repo: [0.4.4](../../../0__trunk/0_4_4__operation-at-levels/README.md) round 4,
  [4.2.5.17](../../4_2_5__forces-as-curvature/4_2_5_17__round21/README.md),
  [3.1.8](../../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md), [4.5.5](../README.md).

## Files

- [`onedial.py`](onedial.py): number systems as multiplication tables, the axis motions, turn counts, walls.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): 12 checks, about 0.4 s.
- [`figures.py`](figures.py) → [`figures/`](figures/): five figures.
- [`Lean_4_5_5_1__OneDial.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_5_5_1__OneDial.lean): `split_law_u`,
  `split_law_v`, `split_zero_divisor`, `complex_size`, `quat_ij_ne_ji`, `quat_law_not_grouped`.
