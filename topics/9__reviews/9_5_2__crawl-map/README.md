# Mult-add across math and physics: the crawl map

**Tree [9.5.2-S](../../../docs/TREE.md)** · solid · 9 Tools, maps, reviews › 9.5 Maps of the work

Nov 24, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the page on claude.ai, so it can be read without access to that page. Written Nov 24, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (1) aren't copied; a line in brackets marks where each one was.

**Mult-add reaches 52 branches across math, physics, computing and chemistry, and in 23 of them it is literally the structure, not an analogy.** Every link the crawl found is already known somewhere, and four existing theories (formal group laws, Lie theory, the Boolean cube of subsets, tropical geometry) cover most of it. The open room is one geometric cube-and-helix picture that runs across all four, and three frontiers look most likely to repay that picture: calculus as cube geometry, edge-cube expansions (statistical mechanics, knots, materials), and the tropical limit of solitons.

## How the crawl worked

The crawl started at mult-add and went outward like a search engine: open a branch, list the branches it links to, follow each link, and stop when the links went loose. It ran three rings deep across four families: math, physics, computing and chemistry.

```latex
a \oplus b = a + b + ab = (1+a)(1+b) - 1
```

Every edge got one of three ratings:

- **Exact:** mult-add literally is the structure there, with at most a sign flip (x to −x) or the shift x to 1 + x that the operation is built on.
- **Strong analogy:** the same shape after a change of variables, a truncation (dropping the top corners of the cube), a weighting of corners, or a limit.
- **Loose:** a shared word or a general family resemblance, with no formula carrying across. The crawl stopped at loose edges.

Each node below has its main edge, the rating, a one-line reason and a source. Most sources were opened and checked; a few textbook facts rest on lecture notes or search summaries, and those are marked in Sources. Two earlier write-ups are nodes here and are linked, not redone: [Common PDEs in Fused Mult-Add Algebra](../../5__fields/5_4_2__common-pdes/README.md) and [Physical laws in Fused Mult-Add Algebra](../../5__fields/5_5_1__physical-laws/README.md). The topological chain (SSH) is being worked separately and appears here as one node.

## The map

&#91;embedded content: crawl map · 52 nodes in 5 clusters, colored by family, bordered by rating\]

Color shows the family and the border shows how the node links to mult-add: solid is exact, dashed is a strong analogy, dotted is loose. The edge cube on the left is the largest cluster and the one that crosses all four families; the cross-links table below names the edges that tie clusters together.

## Nodes: math (22)

Eleven math branches contain mult-add exactly; the rest reach it by truncation, weighting or a limit. Ring 1 links straight to mult-add; ring 2 and 3 link through the node named.

| # | Node | Ring, linked from | Rating | Why, in one line | Source |
| --- | --- | --- | --- | --- | --- |
| M1 | [Circle operation, Jacobson radical](https://en.wikipedia.org/wiki/Quasiregular_element) | 1, mult-add | Exact | Ring theory already names a + b + ab the circle operation; x is quasiregular when 1 + x is invertible, and the Jacobson radical is where it forms a group. | [Wikipedia](https://en.wikipedia.org/wiki/Quasiregular_element), [Rump](https://arxiv.org/pdf/2106.05149) |
| M2 | Multiplicative group and the log map | 1, mult-add | Exact | x to 1 + x turns mult-add into multiplication, and log(1 + x) turns it into addition: three views of one group. | [Rump](https://arxiv.org/pdf/2106.05149) |
| M3 | [Formal group laws](https://www.mit.edu/~NivenT/assets/pdf/KanSem_Forms_of_K_Theory.pdf) | 1, mult-add | Exact | x + y + xy is the textbook "multiplicative formal group law"; formal group laws are exactly the study of other ways to add. | [MIT notes](https://www.mit.edu/~NivenT/assets/pdf/KanSem_Forms_of_K_Theory.pdf) |
| M4 | Boolean cube, Pascal, elementary symmetric polynomials | 1, mult-add | Exact | Mult-adding n numbers gives e1 + e2 + ... + en, one term per corner of the n-cube, layered 1, n, n(n−1)/2 ... | [nLab](https://ncatlab.org/nlab/show/elementary+symmetric+function) |
| M5 | Exponential as a limit | 1, mult-add | Exact | Mult-adding z/n with itself n times tends to e^z − 1 (the Euler proof doc). | [Euler doc](../../0__trunk/0_3_4__euler-identity/README.md) |
| M6 | Jets, dual numbers | 1, mult-add | Strong | (1 + aε)(1 + bε) = 1 + (a + b)ε: mult-add with the top corner cut off by ε² = 0. | [Baydin et al.](https://arxiv.org/pdf/1502.05767) |
| M7 | [Tropical (max-plus) algebra](https://arxiv.org/pdf/1001.4247) | 1, mult-add | Strong | In exponential coordinates, h·log of mult-add tends to max(0, a, b, a + b) as h goes to 0: the cube survives as a max over its corners. | [Litvinov](https://arxiv.org/pdf/1001.4247) |
| M8 | [Clifford / geometric algebra](<https://en.wikipedia.org/wiki/Rotor_(mathematics)>) | 1, mult-add | Strong | Rotors e^(Bθ/2) are mult-add limits with B² = −1 (the helix); j² = +1 gives boosts. | [Wikipedia rotor](<https://en.wikipedia.org/wiki/Rotor_(mathematics)>), [arXiv 1205.5935](https://arxiv.org/pdf/1205.5935) |
| M9 | [Lie groups, Baker–Campbell–Hausdorff](https://en.wikipedia.org/wiki/Baker%E2%80%93Campbell%E2%80%93Hausdorff_formula) | 2, M3 and M5 | Strong | (1 + A)(1 + B) − 1 for matrices is non-commuting mult-add; BCH is its law in log coordinates, the formal group law of the Lie group. | [Wikipedia](https://en.wikipedia.org/wiki/Baker%E2%80%93Campbell%E2%80%93Hausdorff_formula), [Garner](https://maths.usyd.edu.au/s/scnitm/kevinc-AlgebraSeminar-Garner-The) |
| M10 | Finite differences, umbral calculus | 2, M5 and M6 | Exact | Shift = 1 + Δ, and shifts by h and k compose, so Δ(h+k) = Δh + Δk + ΔhΔk: mult-add of operators. Newton's series is its Taylor. | [Rota](https://ar5iv.labs.arxiv.org/html/math/9502210) |
| M11 | [Product integrals, multiplicative calculus](https://en.wikipedia.org/wiki/Product_integral) | 2, M5 | Exact | Volterra's product integral multiplies (1 + f dx) over an interval: a continuous n-fold mult-add. Grossman and Katz built calculi on it. | [Wikipedia](https://en.wikipedia.org/wiki/Product_integral), [Grossman](https://sites.google.com/site/nonnewtoniancalculus/-multiplicative-calculus) |
| M12 | Inclusion–exclusion, Möbius inversion on subsets | 2, M4 | Exact | The minus-one in mult-add is the empty corner; inclusion–exclusion is the signed version of the same corner sum. | [Cameron](https://webspace.maths.qmul.ac.uk/p.j.cameron/ec/l6.pdf) |
| M13 | [Witt vectors, lambda-rings](https://arxiv.org/pdf/0804.3888) | 2, M3 and M4 | Strong | Witt addition is multiplication of power series 1 + a1 t + a2 t² ...: mult-add one level up. | [Hazewinkel](https://arxiv.org/pdf/0804.3888) |
| M14 | [q-analogs](https://en.wikipedia.org/wiki/Gaussian_binomial_coefficient) | 2, M4 | Strong | The q-Pascal triangle weights each path through the cube by powers of q. | [Wikipedia](https://en.wikipedia.org/wiki/Gaussian_binomial_coefficient) |
| M15 | Symmetric functions, Sato Grassmannian | 2, M4 and P5 | Strong | A soliton tau function expands in Schur functions, and its coefficients are Plücker coordinates. | [Balogh et al.](https://arxiv.org/pdf/1403.5835) |
| M16 | [Total positivity, cluster algebras](https://arxiv.org/abs/1106.0023) | 3, M15 | Strong | A KP soliton is regular for all time exactly when its point lies in the non-negative Grassmannian. | [Kodama, Williams](https://arxiv.org/abs/1106.0023) |
| M17 | [Tropical geometry, ultradiscrete tau](https://arxiv.org/pdf/1212.2774) | 2, M7 and P5 | Exact | The ultradiscrete tau function is a min over n in {0,1}^g: literally the tropical cube, and it drives the box-ball system. | [arXiv 1212.2774](https://arxiv.org/pdf/1212.2774) |
| M18 | K-theory, complex cobordism, Todd genus | 2, M3 | Exact | Complex K-theory's formal group law is x + y ± xy, and the Lazard ring that classifies all such laws is the cobordism ring. | [MIT notes](https://www.mit.edu/~NivenT/assets/pdf/KanSem_Forms_of_K_Theory.pdf), [Rognes](https://mn.uio.no/math/personer/vit/rognes/papers/tmf-I.2017.pdf) |
| M19 | [Tutte polynomial](https://arxiv.org/pdf/math/0503607) | 2, M4 and P3 | Exact | Multiplying (1 + v) over every edge and expanding gives a sum over edge subsets, which is the multivariate Tutte polynomial. | [Sokal](https://arxiv.org/pdf/math/0503607) |
| M20 | Knots: Kauffman bracket, Jones, Khovanov | 3, M19 and M4 | Strong | The bracket sums over the 2^n corners of a cube of smoothings; Khovanov homology builds on that same cube; for alternating knots Jones is a Tutte specialization. | [Kauffman](https://ar5iv.labs.arxiv.org/html/1107.1524), [Thistlethwaite](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/thistlewaitejones.pdf) |
| M21 | Category theory | 3, M3 and M9 | Loose | It names the shape (a monoid, a group object) but adds no cube or formula. The crawl stopped here. | none needed |
| M22 | Langlands program | 3, M18 | Loose | No formula path from mult-add was found. Stopped. | none |

## Nodes: physics (11)

Physics meets mult-add in two ways: products over pairs of particles or edges (statistical mechanics), and composition of motions (relativity, quantum time steps).

| # | Node | Ring, linked from | Rating | Why, in one line | Source |
| --- | --- | --- | --- | --- | --- |
| P1 | Special relativity | 1, mult-add | Exact | Doppler factors k multiply when velocities compose, so (k − 1) mult-adds and rapidity log k adds. | [Wikipedia](https://en.wikipedia.org/wiki/Bondi_k-calculus), [Physics doc](../../5__fields/5_5_1__physical-laws/README.md) |
| P2 | Mayer cluster expansion (gases, liquids) | 1, M4 | Exact | With f = e^(−βu) − 1, the partition function multiplies (1 + f) over every pair and expands into a sum over graphs. | [arXiv math/0401001](https://arxiv.org/pdf/math/0401001) |
| P3 | Ising, Potts, random-cluster model | 1, M4 and P2 | Exact | Each bond is cosh K (1 + tanh K σσ'); the product over bonds expands over edge subsets and only closed loops survive. | [arXiv cond-mat/9901001](https://arxiv.org/pdf/cond-mat/9901001), [Wikipedia](https://en.wikipedia.org/wiki/Random_cluster_model) |
| P4 | Percolation | 2, P3 | Strong | The random-cluster model at q = 1: each edge independently open or shut, the cube of edge subsets with no extra weight. | [Wikipedia](https://en.wikipedia.org/wiki/Random_cluster_model) |
| P5 | Solitons: KdV, KP, Hirota | 1, mult-add and M4 | Strong | Two solitons: τ = 1 + e1 + e2 + A·e1e2, the mult-add cube with a weighted top corner; A = 1 is plain mult-add. | [Physics doc](../../5__fields/5_5_1__physical-laws/README.md), [Balogh et al.](https://arxiv.org/pdf/1403.5835) |
| P6 | Fluids, acoustics (Burgers, Cole–Hopf) | 2, P5 and M2 | Strong | The Cole–Hopf log map turns the nonlinear equation into the heat equation, the same move as log(1 + x). | [PDE doc](../../5__fields/5_4_2__common-pdes/README.md) |
| P7 | Quantum dynamics (Dyson series, Trotter) | 2, M11 and M9 | Strong | The time-ordered propagator is the limit of products of short-step exponentials: a product integral of non-commuting steps. | [arXiv 2511.18377](https://arxiv.org/pdf/2511.18377) |
| P8 | Electromagnetism, light as a helix | 2, M8 | Strong | Circularly polarized light traces the helix; the field equations fit the i-turn picture. | [Physics doc](../../5__fields/5_5_1__physical-laws/README.md) |
| P9 | Spin, Dirac equation | 2, M8 | Strong | Dirac's gamma matrices are Clifford generators; the spinor turns by half the angle. | [Physics doc](../../5__fields/5_5_1__physical-laws/README.md), [arXiv quant-ph/0606123](https://arxiv.org/pdf/quant-ph/0606123) |
| P10 | Optics: absorbing layers | 1, mult-add | Exact | Transmittances multiply through layers, so absorbed fractions combine as 1 − (1 − a)(1 − b), mult-add with a sign flip. | [Wikipedia](https://en.wikipedia.org/wiki/Beer%E2%80%93Lambert_law) |
| P11 | Topological matter (SSH chain) | 3, M8 | Loose | No mult-add formula, but the winding number counts how many times a helix-like loop wraps the origin (Berry phase = π times winding). Worked in its own task. | [SSH review, arXiv 1906.08435](https://arxiv.org/pdf/1906.08435) |

## Nodes: computing (14)

Computing is the richest family: eight exact appearances, mostly where independent chances combine.

| # | Node | Ring, linked from | Rating | Why, in one line | Source |
| --- | --- | --- | --- | --- | --- |
| C1 | Independent "at least one" | 1, mult-add | Exact | P(A or B) = a + b − ab = 1 − (1 − a)(1 − b): mult-add after x to −x. | [UW slide](https://courses.cs.washington.edu/courses/csep573/98sp/lectures/lecture10/tsld025.htm) |
| C2 | Boolean OR, fuzzy probabilistic OR | 2, C1 | Exact | On bits a + b − ab is OR; fuzzy logic names it the probabilistic-sum t-conorm, generated by −log(1 − x). | [MATLAB probor](https://www.coe.ufrj.br/~borre/pub/Matlab_6.5/CD2/help/toolbox/fuzzy/probor.html), [arXiv 2401.10819](https://arxiv.org/pdf/2401.10819) |
| C3 | Probabilistic databases | 2, C1 | Exact | In tuple-independent databases a result backed by several independent tuples has chance 1 − ∏(1 − p): n-fold mult-add. | [Dalvi, Suciu](https://homes.cs.washington.edu/~suciu/corr-0612102.pdf) |
| C4 | Noisy-OR networks, reliability | 2, C1 | Exact | Each cause fires independently, so the effect's chance is 1 − ∏(1 − p); used for network reliability. | [Srinivas](https://arxiv.org/pdf/1303.1479) |
| C5 | Bloom filters | 2, C1 | Exact | A bit is set after kn hashes with chance 1 − (1 − 1/m)^(kn): mult-add of kn copies of 1/m. | [Christensen et al.](https://www.nist.gov/publications/new-analysis-false-positive-rate-bloom-filter) |
| C6 | log1p and expm1 in floating point | 2, M2 | Exact | log1p is exactly the map that turns mult-add into addition, kept in every math library because log(1 + x) loses digits for small x. | [Boost](https://www.boost.org/latest/libs/math/doc/html/math_toolkit/powers/log1p.html), [JAX](https://docs.jax.dev/en/latest/_autosummary/jax.numpy.log1p.html) |
| C7 | Fused multiply-add instruction | 1, mult-add | Loose | Shared name only: FMA computes a×b + c with one rounding. It can compute mult-add as fma(a, b, a + b), but it is a different idea. | [Wikiwand FMAC](https://www.wikiwand.com/en/articles/FMAC) |
| C8 | Information theory, entropy | 2, M2 | Strong | Independent chances multiply and information adds, H(X,Y) = H(X) + H(Y): the same log move. | [Edinburgh notes](https://homepages.inf.ed.ac.uk/rbf/CVonline/LOCAL_COPIES/GILLES1/entropy.html) |
| C9 | Forward-mode automatic differentiation | 2, M6 | Strong | Running code on dual numbers returns the value and the derivative together, the truncated cube at work. | [Baydin et al.](https://arxiv.org/pdf/1502.05767) |
| C10 | ResNets, neural ODEs | 2, M5 | Strong | A residual layer x + f(x) is an Euler step; stacking many small ones tends to an ODE, the same limit as e^z. | [Chen et al.](https://arxiv.org/pdf/1806.07366v4) |
| C11 | Log-sum-exp, softmax, softplus | 2, M7 | Strong | Machine learning's log-sum-exp is Maslov's deformation, and it tends to max: the tropical limit inside neural nets. | [arXiv 2601.09775](https://arxiv.org/pdf/2601.09775) |
| C12 | Fourier analysis on the Boolean cube | 2, M4 | Strong | Any function on the n-cube expands over subsets of coordinates (Walsh basis), the same corner index as mult-add. | [O'Donnell](https://arxiv.org/pdf/2105.10386) |
| C13 | Compound returns, budgeting | 1, mult-add | Exact | Linking period returns is (1 + r1)(1 + r2) − 1, and the cross term r1·r2 is the compounding. | [Sharpe](https://web.stanford.edu/~wfsharpe/mia/rr/mia_rr3.htm) |
| C14 | Complexity of probability queries | 3, C3 | Loose | Exact chances of joined queries are either easy or #P-hard (Dalvi–Suciu). It touches mult-add only through C3. | [Dalvi, Suciu](https://homes.cs.washington.edu/~suciu/corr-0612102.pdf) |

## Nodes: chemistry and materials (5)

Chemistry mostly meets mult-add through the log map, with one exact case in reactor design and two bridges into materials.

| # | Node | Ring, linked from | Rating | Why, in one line | Source |
| --- | --- | --- | --- | --- | --- |
| K1 | Equilibrium constants and free energy | 2, M2 | Strong | Coupled reactions multiply their K values and add their ΔG°, linked by ΔG° = −RT ln K. Multiplicative, but K is not naturally 1 + small. | [LibreTexts](https://chem.libretexts.org/Courses/University_of_Arkansas_Little_Rock/Chem_1403:_General_Chemistry_2/Text/15:_Equilibria/15.05:_Equilibrium_Constants_and_Coupled_Reactions) |
| K2 | Reactors in series | 2, C1 | Exact | Unreacted fractions multiply, so overall conversion is 1 − (1 − X1)(1 − X2), mult-add with a sign flip. | [Fogler lecture](https://websites.umich.edu/~elements/7e/powerpoints/2022lectures/Lecture%207-Isothermal%20reactors%20in%20series.pdf) |
| K3 | Partition functions, Boltzmann factors | 2, P2 and M2 | Strong | q = q\_trans q\_rot q\_vib q\_el when modes are uncoupled, and free energies add; Mayer's f is a Boltzmann factor minus one. | [Washington lecture](https://faculty.washington.edu/gdrobny/Lecture453_18-14-molecular-partition.pdf) |
| K4 | Hückel chains, polyacetylene | 3, P11 | Loose | The SSH chain was built for polyacetylene, the alternating-bond Hückel chain; mult-add reaches it only through the helix. | [Wikipedia SSH](https://wikipedia.com/wiki/Su%E2%80%93Schrieffer%E2%80%93Heeger_model) |
| K5 | Alloy cluster expansion (materials) | 2, M4 and C12 | Strong | Alloy energy is expanded over clusters of lattice sites, a subset-indexed basis like the cube's corners, fitted from first-principles data. | [CLEASE](https://arxiv.org/pdf/1810.12816) |

## Cross-links between families

The tree edges are in the node tables; these are the extra edges that tie families together, and they are where the map turns from a star into a web.

| From | To | Rating | Why, in one line |
| --- | --- | --- | --- |
| P2 Mayer expansion | P3 Ising, Potts | Exact | Both multiply (1 + weight) over pairs and expand over edge subsets; only the weight differs. |
| P3 Potts, random-cluster | M19 Tutte polynomial | Exact | The Fortuin–Kasteleyn expansion is the multivariate Tutte polynomial ([Sokal](https://arxiv.org/pdf/math/0503607)). |
| M19 Tutte polynomial | M20 Jones polynomial | Exact | For alternating knots, Jones is Tutte at (−t, −t⁻¹) up to sign and a power of t ([Thistlethwaite](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/thistlewaitejones.pdf)). |
| M20 Khovanov cube | C12 Boolean-cube Fourier | Strong | Both index everything by corners of {0,1}^n and move along cube edges. |
| K5 Alloy cluster expansion | P3 Ising models | Strong | Alloy cluster expansions are lattice models with Ising-like site variables ([CLEASE](https://arxiv.org/pdf/1810.12816)). |
| P5 Solitons | M17 Box-ball automaton | Exact | The ultradiscrete limit of KdV is the box-ball system, and its tau is a min over the cube ([Tokihiro et al., via arXiv 1212.2774](https://arxiv.org/pdf/1212.2774)). |
| M7 Tropical limit | C11 Log-sum-exp | Exact | The same formula, h·log(e^(a/h) + e^(b/h)), read by a mathematician and by a machine-learning engineer. |
| M6 Dual numbers | C9 Autodiff | Exact | Forward-mode autodiff is arithmetic on dual numbers. |
| M10 Finite differences | M6 Jets, Taylor | Strong | Shift = 1 + Δ discretely and e^(hD) continuously; Newton's series is the discrete Taylor series. |
| M11 Product integral | P7 Quantum propagator | Strong | The Dyson time-ordered exponential is a product integral of non-commuting steps. |
| M3 Formal group laws | M9 BCH | Strong | BCH is the formal group law of a Lie group, the non-commuting cousin of x + y + xy. |
| M8 Clifford algebra | P1, P9 Relativity, Dirac | Strong | i-type units give rotations and the helix, j-type units give boosts; both written in the Physics doc. |
| C1 Independent chances | K2, P10, C3, C4, C5 | Exact | One formula, 1 − ∏(1 − p), in reactors, light absorption, databases, Bayesian nets and Bloom filters. |
| M2 Log map | C8, K1, K3 | Strong | Entropy, free energy and log partition functions all use log to turn products into sums. |
| C13 Compound returns | M5 Exponential limit | Exact | Compounding n times a period at rate r/n tends to e^r, the same limit as Euler's. |
| P11 SSH winding | P8 Light as helix | Loose | Both are counted by how often a loop turns; no shared formula yet. |

## Clusters, and where the cube and helix hold

The 52 nodes fall into five clusters. The cube picture holds exactly in two of them, holds with a truncation or a limit in two more, and the helix carries the fifth.

| Cluster | Nodes | What mult-add is there | Cube or helix? |
| --- | --- | --- | --- |
| Edge cube (subsets) | M4, M12, M14, M19, M20, P2, P3, P4, P10, C1–C5, C12, K2, K5 | Multiply (1 + weight) over items or edges, expand over subsets | Cube holds exactly: each corner is a subset, its value the product of what it picked |
| Calculus by tiny steps | M5, M6, M10, M11, C9, C10, C13, P7 | Many small mult-adds, or one with the top corners cut off | Cube holds with a limit (many small cubes) or a truncation (jets keep only the bottom two layers) |
| Tropical | M7, M15, M16, M17, C11, P5 | The cube seen from far away, where sums become a max or min over corners | Cube holds as a polytope: its corners survive, the sums do not |
| Log and group algebra | M1, M2, M3, M9, M13, M18, C6, C8, K1, K3, P1, P6 | One law of composition, viewed through x to 1 + x and log | Neither adds much: formal group laws already say everything here |
| Rotation (helix) | M8, P8, P9, P11, and P1 through j | Mult-add limits with a unit that squares to −1 (or +1) | Helix holds; the cube adds little |

The edge-cube cluster is the surprise of the crawl. Gas physics, magnets, percolation, graph theory, knot theory, alloy design, databases, reliability and Bloom filters all run on the same move: multiply (1 + w) over a set and sum over its subsets.

## Frontiers

Three frontiers look most likely to gain from one geometric view; a fourth is a practical software build. A fifth, rotation and Lie theory, is already so well covered that it is left off.

1. **Calculus as cube geometry (M5, M6, M10, M11, C9, C10).** Finite differences are literally mult-add of operators, jets are the truncated cube, and the product integral is the continuous mult-add. One picture where Δ, d and ∏(1 + f dx) are the same cube at different resolutions would serve the goal that calculus falls out of the operation directly. Already covered: Rota's umbral calculus for the algebra, Grossman and Katz's multiplicative calculus, discrete exterior calculus for geometry. What could be new is the single cube picture tying them, with derivative rules read off corners.
2. **Edge-cube expansions (P2, P3, P4, M19, M20, K5).** Knots and materials meet here: Jones polynomials, Potts magnets, percolation and alloy cluster expansions are all the same edge cube with different weights. Already covered: the multivariate Tutte polynomial ([Sokal](https://arxiv.org/pdf/math/0503607)) unifies the physics and graph side, and Khovanov homology lifts the knot side. What could be new is a visual cube language that carries over to materials, where cluster expansions are fitted by brute linear algebra today.
3. **Tropical solitons (P5, M17, M15, M16).** This extends the weighted-cube soliton lead. Far from the origin the tau cube becomes a min over corners, and that limit is the box-ball automaton, a computing object. Already covered: Kodama and Williams classify KP soliton patterns through the non-negative Grassmannian ([Kodama, Williams](https://arxiv.org/abs/1106.0023)), and the ultradiscrete literature is mature. This is active research, so a new picture has a real audience, and it is the closest of the three to what the project already has.
4. **A mult-add number type (C1–C6, C13).** In software, chances and returns are combined by 1 − ∏(1 − p) and ∏(1 + r) − 1, and log1p exists because the naive way loses digits. A small library that stores numbers in log(1 + x) form would make that safe by design. Already covered in pieces by log-domain arithmetic and log1p; the novelty is low but the use is real, and it is a software build, not a research question.

## Honest verdict

No link in this map is new mathematics. Every edge rated exact is already written down somewhere, and four existing theories cover most of the ground: formal group laws (all the ways to add, with x + y + xy as the named multiplicative case), Lie theory (the non-commuting version), the combinatorics of the Boolean cube (subsets, Tutte, Khovanov), and tropical geometry (the far-away limit).

What no one has, as far as this crawl found, is one geometric picture that runs through all four and across math, physics, computing and chemistry. That is a real gap, but it is mostly a gap in presentation, the kind Hestenes filled for rotations with geometric algebra. The best test is a concrete one: pick frontier 1 or 3, draw the cube picture, and see whether it predicts or simplifies one known result faster than the standard route. Under the rule that an outcome must be geometric, it should only count once the geometric underpinning is sure.

## Sources

Pages opened and checked: [Quasiregular element](https://en.wikipedia.org/wiki/Quasiregular_element), [Forms of K-theory notes](https://www.mit.edu/~NivenT/assets/pdf/KanSem_Forms_of_K_Theory.pdf), [Random cluster model](https://en.wikipedia.org/wiki/Random_cluster_model), [Kodama and Williams](https://arxiv.org/abs/1106.0023), [Bondi k-calculus](https://en.wikipedia.org/wiki/Bondi_k-calculus), [Mayer expansion paper](https://arxiv.org/pdf/math/0401001), [Ultradiscrete soliton systems](https://arxiv.org/pdf/1212.2774). The other sources in the tables were checked through search summaries of those pages and match standard textbook statements; open them before quoting a formula exactly, since sign conventions differ (several texts write the circle operation as a + b − ab).
