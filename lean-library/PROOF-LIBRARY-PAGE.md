# Fused Hyperoperation Algebra: proof library

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from Brennan's page on claude.ai, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. Its counts are from that day; [ASSUMPTIONS.md](../ASSUMPTIONS.md) and [THEOREMS.md](THEOREMS.md) have the current ones.

Every Lean proof in the project now compiles as one library built on a shared mult-add base: 2,735 theorems, none left as sorry, using core Lean only.

## Status

- **Modules:** 109, all compiling with core Lean 4.37 (no mathlib).
- **Theorems:** 2,735. None uses sorry, and every one rests only on Lean's three standard axioms. A check runs on every build and fails if that ever changes.
- **Merged:** the 19 original files held 449 compiling theorems. About 100 were the same base laws proved again in each file; each now exists once.
- **Newly compiling:** Rulecraft and Fractional rungs compile for the first time. Consensus needed one step updated for the newer Lean. Infinities, information theory and fractional rungs are in from their finished versions, and the new landscape, rung shape and elliptic proofs compiled on the first try.

## The common base (89 theorems)

Every topic imports this, so a new proof starts here.

- **The lift:** mult-add a ⊞ b = a + b + ab is multiplication seen through 1 + x, so 1 + (a ⊞ b) = (1 + a)(1 + b). Proved once for Nat, Int and fractions together.
- **Core laws:** commutative, associative, identity 0, and the wall at −1, which absorbs everything.
- **Undoing it:** the inverse −u/(1 + u) exists everywhere except the wall, and mult-add subtraction is (a − b)/(1 + b).
- **The weighted family:** a + b + k·ab keeps every law, scales back to plain mult-add, and at k = −1 is "at least one of two independent events".
- **Powers:** the mult-add power is (1 + a)ⁿ − 1, and powers add.
- **Long sums:** order never matters, and 1 + the total expands over every corner of the cube.
- **The fused ladder:** each rung is the rung below iterated. The rung-3 laws (tower, sum, distributivity) all hold, and all three fail at rung 4.
- **Cube layers:** Pascal's triangle, absorption, factorials.

## Known laws proved, by topic

- **Number theory and topology (70):** Fermat's little theorem, Lucas's theorem, Kummer's theorem, Wilson's theorem and Wilson's primality test, the AKS identity, the binomial theorem, inclusion–exclusion counting n!, and Hopf invariant one (only n = 1, 2, 4).
- **Information theory (52):** the union rule and inclusion–exclusion, Shannon, Rényi and Hartley additivity, Tsallis pseudo-additivity, Kraft's inequality for joined codes, Hamming codes are perfect, erasure and symmetric channel cascades with the data processing inequality for both, Matsui's piling-up lemma, and relativistic velocity addition.
- **The number e (37):** Bernoulli's inequality, (1 + 1/n)ⁿ always climbs and never reaches 3, and each cube layer is at most 1/k!.
- **Consensus (27):** the BFT safe and unsafe thresholds, coin age lets a 20% attacker outweigh 80%, plain stake keeps the honest majority, waiting more blocks buys nothing at 50%, and m watchers catch a double vote with chance 1 − (1 − d)ᵐ.
- **Toric geometry (32):** the charts cover P¹, P¹ × P¹ and P², each chart change is a mult-add inverse then a mult-add, and the point count is (q + 1)².
- **Fused constants and closing rate (27):** 2 ∘ 2 = 4 on every rung, fused 1 ∘ 1 = 3 on every rung, the base-2 tower climbs without bound, plus the ladder and growth bounds.
- **Quantum noise (21):** stacked bit flips give 1 − 2P = (1 − 2p)ⁿ, depolarizing and amplitude damping compose, the p + q − pq rule is right for damping and off by exactly pq for bit flips, and the repetition code's miss rate computed two ways.
- **Dark sector (17):** flat ΛCDM as a weighted cube, the deep-MOND square, the MOND interpolation as the mult-add inverse, and the extra pull is at most a quarter.
- **Data centers (16):** TUE = PUE × ITUE, the order of stages never matters, one lost watt costs 1 + c at the meter, a spare fan always helps, and the exact point to add a unit.
- **Finance (16):** Fisher's rule, the Gordon growth model, AM–HM, Chebyshev's sum inequality, volatility drag, and the lowest rate wins.
- **Infinities (12):** Cantor's theorem, and no half-exponential rung can be polynomial.
- **Rulecraft (10):** an uneven split loses exactly d², losing 90% needs +900% to recover, and the quadratic voice price.
- **Fractional rungs (8):** k = −1 is inclusion–exclusion, three-way layers weigh 1, k, k², and Hirota's KdV weight.
- **The landscape map (27):** every law (a + b + p·ab)/(1 − q·ab) is commutative and associative with identity 0 and an inverse; its growth law is y′ = 1 + py + qy²; a lens turns it into plain multiplication, with mult-add and relativistic velocity addition as two points; rescaling moves along parabolas; Hirzebruch's χ\_y line; and symmetric noise can never pass the parity wall.
- **Rung shape (17):** the twist of rung 1 is exactly the corner rectangle h·k, mult-add's graph is a doubly ruled saddle, each slice is a hyperbola through (c, 0) and (0, c), near-identity rung heights add, rung 1 counts the 2ᵈ corners of the d-cube, and for any lens a point is on the rung sheet exactly when its lens image is on a straight line.
- **Elliptic curves (22):** the landscape plane is exactly the cubics with a double point, whose two branches are the walls; Tate's curve at q = 0 is mult-add; the invariant differential's weights; Ochanine's elliptic genus in the nodal case; the Frey curve's discriminant and c₄, showing its bad reduction is always a node; Euler factors as wall polynomials, with Hasse's bound placing them in the turning region; and the fitted curve copies only rungs 0 and 1 past layer 6.
- **Why the 3-sphere (17):** every law on the map is mult-add's lift in 2×2 matrices, with Cayley–Hamilton; the turning region has no rational wall; at bad primes Frobenius either fixes the lift or sends it to its mult-add inverse; Lefschetz point counts are the wall polynomial at 1; unit quaternions have determinant w² + x² + y² + z²; and the circle's moments are the middle Pascal layer (2, 6, 20, 70) while the 3-sphere's are the Catalan numbers (1, 2, 5, 14).
- **Thermodynamics (68):** partition functions multiply so free energies add; the third law's unattainable zero is the wall at −1; Pauling's ice entropy and Landauer's bit as mult-add powers; fermions as the cube's corners and bosons as the mult-add inverse; Carnot engines and refrigerators cascade by the k = −1 rule; Curzon–Ahlborn efficiency; Tsallis and Rényi composition; Ising decimation; Stokes' reflection law; and Jarzynski and Hess's law.
- **Early laws, number planes and geometry (67):** every landscape point is mult-add in its own number system, with circles, Galilean and Lorentz geometry as the three cases of its norm; Euclid's gnomon and Elements II.4; Galileo's odd-number fall law; Pythagoras and Euclid's triples; the angle, tangent, double and triple angle formulas; the law of cosines; relative errors combining exactly by mult-add; Boyle's law; Kepler's third law; inverse squares; Newton's cooling; thin lenses; parallel resistors; and the Fibonacci ladder.
- **Fermat's Last Theorem (172):** exponent 4 by Fermat's descent and exponent 3 by Euler's descent in the Eisenstein integers, both fully proved; every exponent reduces to 4 or an odd prime; any solution shrinks to a coprime one in the Frey shape; the Frey curve is semistable with discriminant a p-th power; and FLT for every n ≥ 3 follows from one stated hypothesis, that no such Frey curve exists (the Wiles–Ribet step, kept as an explicit assumption, never an axiom).
- **Foundations (123):** mult-add taken as the primitive. Every mult-add ring is a commutative ring and back again, each of its four axioms is independent, and Peano arithmetic with rungs 1 and 2 as primitives pins down the natural numbers completely, with + and × definable from them.
- **Pi (45):** Gaussian mult-add; the lens turning slope addition into mult-add puts every slope on the circle around the wall; that circle meets the real line only at 0 and −2; and Machin's formula with the other three Størmer identities as exact mult-add identities.
- **Calculus (29):** the fundamental theorem as mult-adding steps, constant slopes as exponentials, the product rule as the sum rule with Leibniz's corner kept, step size as corner weight (time-scale calculus), Newton's forward formula through the cube's layers, and Jackson's q-derivative.
- **Abstract algebra (62):** mult-add is a commutative monoid, isomorphic to multiplication by the shift 1 + x; its units are the quasi-regular elements (only 0 and −2 on the integers); the weighted family is isomorphic to plain mult-add; nilpotent weights give inverses (the Jacobson radical fact) with small finite groups as examples, including a Klein four-group; the fused rung pair forms a ring isomorphic to (+, ×); mult-add powers are a module action; Tate's gluing is a congruence; and slope addition has walls mod 5 and 13 but not mod 3, 7 or 11.
- **Statistics (98):** indicators combine as AND, OR and XOR; inclusion–exclusion holds; the union of dependent events is a lift-weight mult-add, giving Kolmogorov additivity at k = 0 and independence at k = −1. Generating functions are the k-dial, moments follow Pascal rows, cumulants add, shape numbers fall as 1/n, Bayes odds mult-add, and the Ali–Mikhail–Haq dependence line obeys the lens laws.
- **Navier–Stokes dimension continuum (18):** the new cells of a doubled box are a mult-add power of 1, graded by the cube's layers; scaling thresholds are rays from one pivot, so sliding dimension and sliding dissipation are one dial, and 3D Navier–Stokes sits a quarter power off the critical ray; the dyadic model's energy only moves upward and telescopes to the top flux; planar flow has no vortex stretching. These cover the exact statements only, not real Navier–Stokes solutions.
- **Jet fields (46):** units of the jet ring multiply by weighted mult-add, with the corner weight as the gap between two sample points; the volume change of a fluid step is the mult-add cube of the velocity gradient (the P, Q, R invariants), Q and R split into rotation against strain and vortex stretching, restricted Euler conserves 27R² + 4Q³ and is frozen in 2D, and grid minors sum to zero.
- **Osgood inverse (53):** the Riccati climb's clock falls by exactly one step size per step, so it hits the wall while the rung-1 climb never does; the trapezoid scheme for x′ = 2√x has a whole fan of solutions out of zero while x′ = x has one; Cauchy condensation (the harmonic series grows, inverse squares stay below 2); rotation and radial fields of equal speed behave oppositely.
- **Linear algebra (51):** 2×2 and 3×3 matrix identities through mult-add, including the Cayley transform of a skew matrix as a rational rotation.
- **Turning the dial (28):** every nonzero weight is one law in other units; det(I + kA) is the reversed characteristic polynomial, so a matrix meets the wall exactly when −1/k is an eigenvalue; a 2×2 matrix on the dial carries the landscape lens law, whose countries are the sign of the squared eigenvalue gap; pure units give rotations, shears and boosts (walls at the speed of light); Sylvester's det(I + AK) = det(I + KA), and a rank-one weight leaves no corner terms.
- **Entropy and quantum noise (41):** certainty absorbs only at weight k = −1, so Tsallis entropy meets the union rule only at q = 2; escorts of escorts multiply their orders; on the Pauli tetrahedron the collision sum is (1 + |λ|²)/4, so the midsphere, octahedron and cube nest and composing with any channel stays inside each; stacked channels are purer than their fault patterns; the 3-bit code's syndromes are the cube's body diagonals; and the Nishimori line and Kramers–Wannier lens. Six of its theorems repeated library laws word for word, so the library keeps one copy.
- **One q across fields (61):** q-integers are the weighted mult-add with weight q − 1, and going round the Tate torus n times is one mult-add step; the Kauffman bracket sums over the same cube of corners, giving the trefoil's chirality, the figure-eight's mirror symmetry and the Reidemeister moves, with the knot q equal to the counting q; Gaussian binomials at q = 1 are the cube's layers for every n and k, and the Ising transfer matrix's trace is 2 + u^(⊞n) + (−u)^(⊞n). Partitions, Euler's pentagonal theorem, Ramanujan's congruences and Jacobi's four squares are checked to q³⁰ and p(50), not proved in general.
- **Solitons on the rungs (26):** the two-soliton tau function is 1 plus a weighted mult-add; three solitons weight every pair, so their triple corner is k³ where weighted mult-add has k², and the two agree only at rungs 0 and 1; the theta series at q = 0 is the mult-add cube; gluing by q is a rung-1 move; KdV pair weights lie in \[0, 1).
- **Special relativity (30):** velocity addition is mult-add in disguise through the squared Doppler factor; light is the wall and speeds below light stay below it; n equal kicks give the mult-add power; boosts multiply as velocities add and squeeze the light-cone axes while keeping the hyperbola; the rungs form a parabola from velocity addition to mult-add. Four of its theorems repeated library laws word for word, so the library keeps one copy.
- **Lee–Yang zeros (39):** one edge of a lattice gas is the lift of weighted mult-add; on a ring the transfer matrix's trace is 1 + kz, so every odd ring vanishes on the wall z = −1/k for every k, and even rings there equal 2(z(1−k))^m; the Potts ring is the weighted lift of tⁿ, and colour counts vanish at q = 0 and 1, at q = 2 only for odd rings, and never at q = −1.
- **Twisted boosts (36):** two boosts in different directions multiply with their corner split into a dot part and a cross part; the cross part is twice the area of the velocity triangle and produces a twist, a rational point on the unit circle that is trivial only for collinear boosts or the Galilean dial; order matters only through the twist; the light wall holds in every direction, and at q = +1 (rotations) there is no wall.
- **Lee–Yang cluster test (10):** the Beraha numbers at 5, 7, 8, 9, 10 and 12 are not integers, a common scale factor passes through the weighted add (units), and leverage is compounding in mult-add form.
- **Gravity Probe B (16):** a gyroscope's space twist and velocity twist combine by mult-add into the exact geodetic precession; the twist bookkeeping lands within GP-B's measured error, and either part alone is ruled out.
- **Lee–Yang fill then spill (10):** the repeated-step map's discriminant x²(k² − 4q), the wall as a perfect square plus a gap, the border orbit landing at nx/(1 − (n−1)ux), and tangent addition with step 1 returning in four steps.
- **Chemistry, quantum (8):** independent fragments' correlation mult-adds, truncated CI (CISD) drops exactly the corner terms, CISD is not size-extensive, and spin multiplicities multiply.
- **Chemistry, conservation (10):** Lavoisier's mass conservation as the c = 1 end of a cosine law, binding makes the bound pair lighter, and fugacity excesses mult-add as charges add.
- **Chemistry, periodic table (12):** shell capacities 2(m + 1)² from gnomons, the diagonal rule, the period lengths 2, 8, 8, 18, 18, 32, 32 and the noble gas numbers up to 118.
- **Common patterns (32):** every landscape law's n-fold sum is a Lucas sequence; Lucas addition is associativity, Cassini's identity is the determinant and a wall is a zero determinant; Fibonacci is the operation at (k, q) = (−1, −1); the smallest irrational wall discriminant is 5, no whole-number turn has period 5, and mult-add Fibonacci gives 1 + x(n+1) = (1 + x0)^F(n)·(1 + x1)^F(n+1).
- **Shape directions (36):** the weight is a choice of units, the q-count is the weight, a projective change of ruler keeps p² − 4q, the rung ladder forces its next jets and its discriminant is the height, gluing a ↦ a✳(q − 1) commutes and descends, and the p-series of a + b + kab at p = 2, 3, 5.
- **Binary pulsar (10):** three twists sum to the standard spin-orbit coefficient, the test-gyroscope limit, and the double pulsar numbers.
- **Fourteen branches of mathematics (501 after removing 12 statements the library already had):** logic and sets (35), category theory (38), combinatorics (35), groups and Lie theory (50), graph theory (34), measure and probability (36), complex analysis (39), functional analysis (35), differential geometry (31), knot theory (44), dynamical systems (30), information theory (29), numerical analysis (32) and game theory (35). Each module's own header and THEOREMS.md list the laws.
- **Chemistry, subjects 4 to 13 (113):** bonding (23), stoichiometry (15), gas laws (12), Gibbs free energy (11), equilibrium (11), reaction rates (8), electrochemistry (9), acids and bases (7), organic (9) and biochemistry (8).
- **Elliptic counting (19):** Lucas sequences satisfy the elliptic divisibility recurrence up to a factor Q^(n−1); the order-5 Tate curve's discriminant b⁵(b² − 11b − 1) pinches at golden points; the counting sequence of y² + y = x³ − x obeys Somos-4 and strong divisibility; and y² + y = x³ − x² has a rational point of order 5.
- **Diamond lattice (48) and dial point processes (40):** two more modules from the branch pass; their headers and THEOREMS.md list the laws.
- **Several waves (23):** four-wave tau functions, Hirota's two-wave condition forcing the cross-ratio pair weight in KP, the cross ratio invariant under affine maps and inversion, the excess count (g−2)(g−3)/2, and the four-wave rule checked on concrete configurations.
- **Rule breakers (14):** paths, stars and triangles obey the four-wave rule while a 4-cycle gives the product of (w − 1)²; with one weight k on every pair the rule is −k³(k − 1)⁸(k + 2), so four waves carry only k = −2, realized by the regular tetrahedron's axes.
- **Biology (128):** molecular biology (28), metabolism (17), cells (11), genetics (13), development (5), physiology (6), neuroscience (14), evolution (14), populations (5), ecology (7) and behaviour (8). Highlights: the exact lens law for two synapses on any passive network, linear global epistasis being order-consistent only on the dial, two Beverton–Holt seasons composing into one, and the wall at recombination fraction ½.
- **Fractional power sets (11):** no monotone f on the naturals has f(f(n)) = 2ⁿ; a strictly increasing square root of "jump d" exists only for even d; and on a well-ordered scale of sizes a dyadic dial between X and P(X) is impossible.
- **Fermat counterexample map (24):** the Frey curve's discriminant and j-invariant identities, why congruences and auxiliary primes like Sophie Germain's 11 can never rule a counterexample out, and Fermat's Last Theorem derived from Wiles, Ribet, Mazur and one genus fact, which enter as four named hypotheses, not proofs.
- **P vs NP (20):** mult-add circuits map gate for gate onto ordinary ones, so no lower bound can appear or vanish by switching, and the dial folded over witnesses gives the NP, #P and ⊕P counting questions. Nothing here settles P ≠ NP.
- **General relativity (28):** the algebra of the elementary routes: boosts closing on a rotation, the PPN light-bending and perihelion fractions, Schwarzschild's time and space deficits as mult-add inverses, and the b = −a/2 step behind Einstein's tensor.
- **Navier–Stokes (6):** the shell model conserves energy and helicity for every sign corner, and the Burgers corner defect.

## Results that exist only as Python checks

These were checked numerically or with sympy, but never written in Lean.

- Actuarial, primes, photosynthesis twists.
- Navier–Stokes simulations and toric point counts.
- Fractional rungs symbolic identities (42, of which about 10 are also proved in Lean).
- The loose photosynthesis, chain and anomaly check scripts.

## What's left

- **Tesseract coordinates (14 theorems):** these need mathlib, which this setup can't download, so they've never compiled. Porting them means replacing mathlib's sums and products.
- **Proof gallery:** still being written. Add it to the library once it's finished.
- **Proof-engine sketch:** it imports the library by design, so it stays outside it.
- **Python-only results:** each one above could move into Lean on the shared base.

## Files

All in the lean-library folder under math-theory:

- **README.md:** status, how to build, the layout, and how to add a new proof.
- **THEOREMS.md:** every one of the 2,735 theorems with its one-line meaning.
- **theorems.tsv:** the same list as data.
- **build.sh:** rebuilds what changed and runs the checks.
