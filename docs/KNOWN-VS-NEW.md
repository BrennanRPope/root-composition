# DRAFT · Already known vs new here: a running tally for Root Composition Theory

*DRAFT, started Nov 28 2026 as a running tally. Built from the Nov 27
prior-art audit (`prior-art-audit/`, 73 claims, about 110 searches) plus the newer write-ups' own "already known vs new here"
sections and a short search today on the hyperoperation ladder. Not a claim of priority: "New here" means nothing was found
after searching, never that nobody has it.*

## The answer first

- **84 known, 33 new here, 39 unsure** (156 items so far; the time study's five rows were lit-checked Nov 28, see below).
- The core operation, the two-dial law and most physics rounds are known math or physics. **20 of the known items are new
  framings of known results**, which is real work but not a new result.
- What's new here is mostly **links between fields** and **formal (Lean) work**, plus a few results: the fused hyperoperation
  ladder with its uniqueness proof, the Lee–Yang rule on the roundness dial, and the three-slit cap on the dial.
- **One correction:** the extended law's "new dial c" from the helix round is the repo's existing d dial (the same
  two-dial family, Coleman–McGuinness 1991). The helix reading on it is still open (U1).

![Counts per group](../topics/9__reviews/9_3_1__known-vs-new/fig1-tally.png)

*Figure 1. Items per group. Blue came from the Nov 27 audit, orange was added Nov 28.*

## How to add to it

Append one row to the right table: a new id (K, Y or U plus the next number), one short line, the folder, the date.
Move a row between tables when a literature check settles it, and say in its line what settled it. Rows from the audit
keep its ids (A1, B2, M108 and so on); their sources are in `prior-art-audit/README.md`.

Rules for sorting:
- **Already known:** a source states it. If the project adds a reading of known pieces, the line starts "new framing".
- **New here:** a real search found nothing, or the audit found the pieces but not the link. Say exactly what's new.
- **Unsure:** the search was thin or not done. These are the next literature checks.

## Known (84)

| # | Item | What's known, or exactly what's new here | Where | Added |
|---|---|---|---|---|
| A1 | One law makes S3, boosts, dS | new framing; Nesterov-Sabinin 2000-04 | `prior-art-audit` | 2026-11-27 |
| A7 | 3D law = kappa-addition | Bachmann-Becigneul-Ganea 2020 | `prior-art-audit` | 2026-11-27 |
| A2a | q<0 sandwich = Einstein | Kim 2020 | `prior-art-audit` | 2026-11-27 |
| A3 | Twist = Thomas-Wigner, excess | Ungar; Nesterov-Sabinin | `prior-art-audit` | 2026-11-27 |
| A4 | Lorentzian law = de Sitter | Nesterov-Sabinin PRD 2000 | `prior-art-audit` | 2026-11-27 |
| A5 | Time as the fused shift | new framing; de Sitter 1917 (cosh restated) | `prior-art-audit` | 2026-11-27 |
| A6 | Why one time direction | Tegmark 1997; Dorling 1970 | `prior-art-audit` | 2026-11-27 |
| B1 | Twist = f=1 meron | Cork et al. 2021; Gibbons-Steif | `prior-art-audit` | 2026-11-27 |
| B2 | Tide = 3/2(qbar-q) | Sussman 2013 | `prior-art-audit` | 2026-11-27 |
| B3 | Twist -> q -> tide | Bartnik-McKinnon 1988 | `prior-art-audit` | 2026-11-27 |
| B4 | Hopf photon, charge 1/2 | Ranada 1989 | `prior-art-audit` | 2026-11-27 |
| B5a | n=3 wave swings, freezes | Abbassi et al. 2013 | `prior-art-audit` | 2026-11-27 |
| B6 | Dust ball, SdS | Markovic-Shapiro 2000 | `prior-art-audit` | 2026-11-27 |
| B7 | Lambda = 3q, sign | any GR text | `prior-art-audit` | 2026-11-27 |
| B8 | Loop identity, frame drag | circle-group commutator; Pereira et al. 2001 | `prior-art-audit` | 2026-11-27 |
| B9a | 1-6M/r split; (N-4v2)/B | new framing; standard ISCO; a rewrite | `prior-art-audit` | 2026-11-27 |
| B12 | C_A = 3 from curvature | QCD | `prior-art-audit` | 2026-11-27 |
| B14 | Ricci vs Weyl diagnosis | new framing; textbook diagnosis | `prior-art-audit` | 2026-11-27 |
| C2 | Closed slices (chosen) | new framing; chosen, not forced (rounds 27-28) | `prior-art-audit` | 2026-11-27 |
| B10 | Dimension flows as Mobius | new framing; Calcagni 2012; Adler 2011 | `prior-art-audit` | 2026-11-27 |
| P153 | Shor threshold box | Rahn-Doherty-Mabuchi 2002 | `prior-art-audit` | 2026-11-27 |
| M106 | Half power set, choice | new framing; Merimovich (one line) | `prior-art-audit` | 2026-11-27 |
| M25 | Set model of the dial | Spivak 2022 (Garner) | `prior-art-audit` | 2026-11-27 |
| S50 | No series for B_s | new framing; folklore level | `prior-art-audit` | 2026-11-27 |
| M188 | Branching residue | new framing; classical 1-b/a^2 | `prior-art-audit` | 2026-11-27 |
| M224 | Poisson GW not embeddable | Karlin-McGregor 1968 | `prior-art-audit` | 2026-11-27 |
| M153 | fma rounding fact | new framing; folklore level | `prior-art-audit` | 2026-11-27 |
| M09 | Lucas corner weights | new framing; folklore level | `prior-art-audit` | 2026-11-27 |
| M212 | Path-credit polytope | new framing; folklore level | `prior-art-audit` | 2026-11-27 |
| S44 | Plane law = Todd genus | Buchstaber-Panov (Todd genus) | `prior-art-audit` | 2026-11-27 |
| WS | Wall-shapes depth law | new framing; folklore level | `prior-art-audit` | 2026-11-27 |
| NF8 | Bell numbers at height s | OEIS A008826; Comtet 1974 | `prior-art-audit` | 2026-11-27 |
| A76 | Discounting family | Cajueiro 2006 | `prior-art-audit` | 2026-11-27 |
| P180 | Dyadic model at 1/3 | Cheskidov 2008 | `prior-art-audit` | 2026-11-27 |
| K1 | Core law a+b+kab | Perlis 1942, Jacobson 1945; Mathlib PreQuasiregular. The dial k is new framing | `mathlib-map` | 2026-11-28 |
| K2 | Every k != 0 gives the same monoid | one-line rescaling | `mathlib-map` | 2026-11-28 |
| K3 | Two-dial law (a+b+kab)/(1-d ab) | Coleman-McGuinness 1991 rational formal group laws; Todd genus | `why-i/cayley-klein` | 2026-11-28 |
| K4 | Extended law with c (helix round) | same family as K3: c is the repo's existing d dial, not a new dial | `bridges-study/helix-from-operation` | 2026-11-28 |
| K5 | Every (k,d) law is the tangent law, kappa = -Delta/4 | new framing; C-M classify by k^2-4d | `why-i/cayley-klein` | 2026-11-28 |
| K6 | Kerr helix in imaginary time | Gibbons-Hawking 1977 | `bridges-study/c2-one-body` | 2026-11-28 |
| K7 | Kerr T and S = A/4 | Bekenstein 1973, Hawking 1975 | `bridges-study` | 2026-11-28 |
| K8 | Page curve | Page 1993 | `bridges-study` | 2026-11-28 |
| K9 | Renyi of a black hole (closed: area exponent = p dial) | Renyi 1961 | `bridges-study` | 2026-11-28 |
| K10 | Local tomography = law at k = +1 | new framing (a restatement); Masanes-Muller 2011, Hardy 2001 | `spin-i-tie/mm-map` | 2026-11-28 |
| K11 | Smooth turns need complex steps; k = -2 pin | new framing; Hardy 2001, Rabi formula | `spin-i-tie/smooth-turns` | 2026-11-28 |
| K12 | Anticommuting flips give 3D spin, third axis needs i | new framing; Pauli 1927 | `spin-i-tie/spin-3d` | 2026-11-28 |
| K13 | Max uncertainty iff anticommuting | new framing; Maassen-Uffink 1988, Wootters-Fields 1989 | `spin-i-tie/uncertainty-sign` | 2026-11-28 |
| K14 | Coin rule forces k = 0, then Shannon | new framing and Lean packaging; Faddeev 1956 | `spin-i-tie/lean-proof` | 2026-11-28 |
| K15 | Info causality needs more than the coin rule | page's own verdict: nothing new | `spin-i-tie/ic-from-coin` | 2026-11-28 |
| K16 | Only the exact disk passes the polygon test | Barnum et al. 2009 | `spin-i-tie/polygon-entropy` | 2026-11-28 |
| K17 | Fixed cell volume: vacuum energy doesn't gravitate | new framing (as why-i's A4); Unruh 1989, Henneaux-Teitelboim 1989 | `why-i/unimodular` | 2026-11-28 |
| K18 | Unimodular leak fit (BIC prefers plain) | models Josset-Perez-Sudarsky 2017; the fit is our computation | `why-i/unimodular-fit` | 2026-11-28 |
| K19 | Torsion is derived, not a dial | Cartan-Schouten 1926 | `forces rounds` | 2026-11-28 |
| K20 | Chain dial k equals q = 1 + k (q-integers) | q-analogs; Knauf's chain | `riemann` | 2026-11-28 |
| K21 | Field energy as its own source | Kraichnan 1955, Deser 1970 | `gravity-from-theory/spinning-river` | 2026-11-28 |
| K22 | Hyperoperation sequence | Goodstein 1947; Ackermann 1928; Knuth 1976 | `hyperoperation-ladder` | 2026-11-28 |
| K23 | Commutative ladder of operations | Bennett 1915; Jaramillo 2020 (arXiv 2012.04093) | `hyperoperation-ladder` | 2026-11-28 |
| K24 | Rung n+1 fails to distribute over rung n | as a fact (Venkatesh, AMS column 2022) | `hyperoperation-ladder` | 2026-11-28 |
| K25 | One shared time axis with a tick rate per place (lapse); a passing wave needs the rate to change in time or space to stretch, by choice of slicing | ADM 1959; synchronous gauge (Landau-Lifshitz); Geroch 1970 time function | `time-study` | 2026-11-28 |
| K26 | Detector-frame tick rate N^2 = 1 - 1/2 hdd_ij x^i x^j gives the wave's tidal pull; good to (wL)^2/6 | Manasse-Misner 1963 (Fermi coordinates); LIGO/LISA arm response | `time-study` | 2026-11-28 |
| K27 | A rate alone can't tilt time; a wave's twist is its winding pattern times i; perpendicular tilts leave a turn | linearised GR; Newman-Penrose 1962; Thomas 1926, Wigner 1939 | `time-study/tilt` | 2026-11-28 |
| K28 | Velocity addition as the operation in disguise, c as a fixed point; light cones in neighbour chains | Einstein 1905; Coleman-McGuinness 1991; Lieb-Robinson 1972 | `time-study/tilt` | 2026-11-28 |
| K29 | Bianchi identity gives dB/dt = curl E for any metric; plane wave B = n x E | Bianchi 1902; Maartens-Bassett 1998; MTW 1973 | `time-study/twist` | 2026-11-28 |
| K30 | Wave moving at c has 6 curvature pieces (spin 2 + null matter); vacuum = balanced for every observer | Pirani 1957; Baez-Bunn 2005 | `time-study/shape` | 2026-11-28 |
| K31 | Composed short steps give e^{-iEt}; Cayley steps exactly unitary; GW phase shift on quantum clocks | Feynman 1948; Crank-Nicolson 1947; Dimopoulos et al. 2008 | `time-study/quantum` | 2026-11-28 |
| K32 | Conservation automatic (contracted Bianchi); energy conditions bound but don't remove matter; massless plane waves are null dust T ∝ kk; GW and light travel together | Bianchi 1902; Hawking-Ellis 1973; Synge/Bonnor null dust; GW170817 (2017) | `time-study/probability` | 2026-11-28 |
| K33 | Einstein's equation from δQ = TδS on local horizons; Unruh T = a/2π from a smooth Euclidean horizon; entanglement first law; area law for gapped chains with a cutoff-dependent coefficient; Mβ = 2S | Jacobson 1995; Unruh 1976; Bisognano-Wichmann 1976; Blanco et al. 2013; Srednicki 1993; Hastings 2007; Smarr 1973 | `time-study/einstein` | 2026-11-28 |
| K34 | Induced gravity 1/G ∝ N/cutoff²; entanglement entropy = A/4G_induced (ratio 1); species bound ℓ ∝ ℓ_P√N; GRB 090510 light-delay bound; vacuum energy ~10¹²² too big | Sakharov 1967; Susskind-Uglum 1994; Jacobson 1994; Dvali 2007; Abdo et al. 2009; Weinberg 1989 | `time-study/g-dial` | 2026-11-28 |
| K35 | Black-hole area in equal steps gives lines at ωM = n·α/32π; high-overtone ringing tends to ln 3/8π (Schwarzschild only); crystallographic restriction 1, 2, 3, 4, 6 | Bekenstein-Mukhanov 1995; Hod 2000; Motl 2003; Laghi et al. 2021 | `time-study/states` | 2026-11-28 |
| K36 | Kerr area-step lines at ω = n T ln D + m Ω_H (first law); spacing vanishes at full spin; Kerr main-tone fit; ln 3 fails for spinning holes | Bardeen-Carter-Hawking 1973; Bekenstein-Mukhanov 1995; Berti-Cardoso-Will 2006; Keshet-Neitzke 2008 | `time-study/kerr-lines` | 2026-11-28 |
| K37 | LIGO-Virgo ringdown test of area steps: α = 15.6 (+20.5, −13.3), log odds 0.1 ± 0.6 vs GR (events to Oct 2019) | Laghi-Carullo-Veitch-Del Pozzo 2021 | `time-study/ligo-check` | 2026-11-28 |
| K38 | Area step 4 ln 2 (two states per step) and its line spacing; a massless field carries 2 states (helicity ±s); global phases are not distinct quantum states (rays) | Bekenstein-Mukhanov 1995; Wigner 1939; standard quantum mechanics | `time-study/four-or-two` | 2026-11-28 |
| K39 | Massless states are labeled by the null line's stabilizer E(2); finite states see only the twist h, and parity pairs ±h (2 states, or 1 for h = 0) | Wigner 1939; standard | `time-study/forced-two` | 2026-11-28 |
| K40 | 4D Euclidean rotations split into two hands, SO(4) = SU(2)xSU(2); gauge-free massless fields are (|h|,0)+(0,|h|); Euclidean horizon closes at 2 pi; gauge-field edge modes at horizons | Weinberg 1964; Gibbons-Hawking 1977; Kabat 1995; Donnelly-Wall 2015 | `time-study/winding-twist` | 2026-11-28 |
| K41 | Gauge-field edge modes at an entangling surface (electric flux labels) carry entropy and supply Kabat's contact term; Z_N edge labels give ln N per boundary link (toric code area law); gravity has edge modes too | Kabat 1995; Hamma-Ionicioiu-Zanardi 2005; Donnelly 2012; Casini-Huerta-Rosabal 2014; Donnelly-Wall 2015, 2016; Donnelly-Freidel 2016 | `time-study/edge-pieces` | 2026-11-29 |
| U13 | Wave read as the helix's winding rate swinging in a four-leaf pattern, law per place with the fastest clock as reference | new framing; lit check Nov 28: clock rates that differ place to place in a passing wave are in print (Manasse-Misner 1963; arXiv 2309.05599, 2023). The helix wording is new here | `time-study` | 2026-11-28 |
| U15 | Wave's twist = i x rate pattern from the chain's consistency plus its speed limit, no field equations | new framing; lit check Nov 28: close to known. It is the gravity version of the textbook EM step (Faraday's law plus a wave at c fixes B = n x E/c), and the four-leaf input is itself the vacuum condition; Maartens-Bassett 1998; Przanowski et al. 2023 (arXiv 2310.09429) | `time-study/twist` | 2026-11-28 |
| U16 | 'Balanced' as the rest state of the neighbour chain; speed limit does the main cut to the four-leaf | new framing; lit check Nov 28: the cut and 'balanced for every observer' are in print (Pirani 1957; Bondi-Pirani-Robinson 1959; Baez-Bunn 2005); the neighbour-average reading is new here | `time-study/shape` | 2026-11-28 |
| U17 | One rung-1 chain carries both the wave's twist and quantum phase through the same i | new framing; lit check Nov 28: close to known. Clocks in a wave picking up a phase gap: Kolkowitz et al. 2016 (PRD 94, 124043); the wave's E + iB as one complex field: Przanowski et al. 2023. Seeing both in one chain is a reading, not a derivation | `time-study/quantum` | 2026-11-28 |
| K42 | Unitary evolution keeps information and black holes return it scrambled; erasure costs at least kT ln 2 per bit (measured); coarse-grained entropy grows while fine-grained is fixed under reversible steps; spin echo reverses the spread; the arrow needs a low-entropy start; simplest Diósi–Penrose collapse ruled out underground | Landauer 1961; Bennett 1973; Bérut et al. 2012; Hahn 1950; Gibbs 1902; Albert 2000; Page 1993; Hayden-Preskill 2007; Hawking 2005; Penrose 1996; Diósi 1989; Donadi et al. 2021 | `time-study/append-only-log` | 2026-11-30 |
| K43 | Chaotic maps cost their Kolmogorov-Sinai entropy per step to predict (= sum of positive Lyapunov exponents; = a trajectory's information growth rate); the cat map is an invertible chaotic torus map with entropy ln phi^2; logical depth and computational irreducibility as definitions | Kolmogorov 1958; Sinai 1959; Pesin 1977; Brudno 1983; Arnold-Avez 1968; Bennett 1988; Wolfram 2002 | `time-study/append-only-log` | 2026-11-30 |
| K44 | Closed subsemigroups of a compact group are groups (no one-way road on a circle of turns); invariant cones and causal orders on Lie groups; c invariant under velocity composition, its value a unit choice; local update rules give light cones; reversible second-order automata; the leapfrog wave equation is exact at Courant number 1; causal sets grow by adding elements to the future, a regular lattice breaks Lorentz invariance and sprinkling keeps it; causal order fixes geometry up to scale | Hilgert-Hofmann-Lawson 1989; Einstein 1905; Lieb-Robinson 1972; Toffoli-Margolus 1987; Courant-Friedrichs-Lewy 1928; Bombelli et al. 1987; Rideout-Sorkin 2000; Dowker-Henson-Sorkin 2004; Hawking-King-McCarthy 1976; Malament 1977 | `time-study/grown-helix` | 2026-11-30 |
| K45 | A linear recurrence run backward has the reciprocal polynomial, and is conjugate to its reverse only if its spectrum is closed under inversion (invertible is not reversible); the number of expanding directions is a conjugacy invariant; Narayana's cows grow by the supergolden (Pisot) ratio; causal sets: order + number = geometry, sequential growth with label invariance and Bell causality, Λ ~ 1/√V, sprinkling keeps Lorentz invariance, Kleitman–Rothschild dominance, no quantum dynamics yet | Lamb-Roberts 1998; Devaney 1976; Katok-Hasselblatt 1995; OEIS A000930; Bombelli et al. 1987; Rideout-Sorkin 2000; Sorkin 1991; Ahmed et al. 2004; Dowker-Henson-Sorkin 2004; Kleitman-Rothschild 1975; Surya 2019 | `time-study/written-edge` | 2026-11-30 |
| K46 | Newton's forward differences and falling factorials; dual numbers with ε² = kε and the time-scale product rule; Taylor-mode automatic differentiation; forward Euler's stability disc and backward Euler; symmetric (adjoint) one-step methods and Crank–Nicolson; the explicit heat-step limit; Kovalevskaya's divergent heat series; leapfrog and upwind exact at Courant 1; related rates; Gaussian integral by polar coordinates. New is only the reading: the time step is the operation, backward Euler's slope is the operation's inverse, the stability disc is centred on the wall | Boole 1860; Jordan 1939; Hilger 1988; Moore 1966; Dahlquist 1963; Hairer-Lubich-Wanner 2006; Crank-Nicolson 1947; Courant-Friedrichs-Lewy 1928; Kovalevskaya 1875; Stewart, Calculus | `7_2_9__jet-solver` | 2026-12-01 |
| K47 | The twist cost of a smooth field is the squared commutator of its currents (Skyrme 1961), on a 2-sphere the Faddeev–Niemi term (1997); with it Hopf knots are stable at a size set by the two strengths (Battye–Sutcliffe 1998), without it Derrick's scaling (1964) shrinks them; pressure scales as volume and only squeezes; decay rate = assault frequency × Gamow factor (1928) | new framing: the stretch cost as sync and the twist cost as the operation's order gap, so the clock net's collapses and the Skyrme term are one fact; decay read as soup hits | `4_4_29_37__smooth-soup-knots` | 2026-12-03 |
| K48 | An associative product with a fixed element between, a·k·b, is associative (a homotope), so a + b + a·k·b groups for every k; semiconjugation carries along a product; a cyclic rotation conjugates a product and a trace doesn't see it; a connection on a circle is fixed up to gauge by its holonomy's conjugacy class | Jacobson 1968 (homotopes); Mathlib `SemiconjBy`, `List.Perm.prod_eq'`; Wilson 1974 (lattice gauge fields, loops) | `topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_2__where-order-matters` | 2027-01-01 |
| NT | Explicit shared-centre dims | link: explicit families and plane version (line formula Barany-Verma 2025); known, moved from New here on Dec 16, 2026 (FOR-MATHEMATICIANS corrected Dec 15) | `prior-art-audit` | 2026-11-27 |

## New here (33)

| # | Item | What's known, or exactly what's new here | Where | Added |
|---|---|---|---|---|
| A2b | q>0 sandwich on S3 | link: q>0 sandwich on S3 not found stated | `prior-art-audit` | 2026-11-27 |
| A8 | Regge slabs on law corners | link: sizing 600-cell Regge universes by the operation | `prior-art-audit` | 2026-11-27 |
| B9b | Sommerfeld = Thomas turn | link: equality not found (implied by Biedenharn 1983) | `prior-art-audit` | 2026-11-27 |
| B11 | AdS3 Poisson clock | link: probability reading not found | `prior-art-audit` | 2026-11-27 |
| S85 | Channels on one line | link: the one-line picture | `prior-art-audit` | 2026-11-27 |
| L1 | Corner sum: k >= sqrt6-3 | link: the number sqrt6-3 not found printed | `prior-art-audit` | 2026-11-27 |
| M108 | No non-decreasing f with f(f(n)) = 2^n on N | nothing found after a real search | `prior-art-audit` | 2026-11-27 |
| M189 | (log n)/n^2 constant | link: the constant not found (Zolotarev 1957 unread) | `prior-art-audit` | 2026-11-27 |
| M67 | TL tangles and parabola | nothing found after a real search | `prior-art-audit` | 2026-11-27 |
| A03 | Size consistency k=1 | link: cross-link | `prior-art-audit` | 2026-11-27 |
| A10 | Madelung exceptions | link: cross-link | `prior-art-audit` | 2026-11-27 |
| G1 | One law: kinetics, synapse, AMH | link: cross-link | `prior-art-audit` | 2026-11-27 |
| A124 | AMH/Hamacher line | link: cross-link | `prior-art-audit` | 2026-11-27 |
| G2 | Map functions as copulas | link: copula link (line is Felsenstein 1979) | `prior-art-audit` | 2026-11-27 |
| G3 | Haldane = piling-up | link: cross-link | `prior-art-audit` | 2026-11-27 |
| G4 | Huckel = TL/Beraha | link: cross-link | `prior-art-audit` | 2026-11-27 |
| G5 | Lee-Yang binding test | link: Lee-Yang radius test (zeros: Briggs 1985) | `prior-art-audit` | 2026-11-27 |
| A63 | Two-synapse lens law | link: cross-link | `prior-art-audit` | 2026-11-27 |
| A67 | Global epistasis on dial | link: cross-link | `prior-art-audit` | 2026-11-27 |
| A71 | Predator interference dial | link: cross-link | `prior-art-audit` | 2026-11-27 |
| A83 | Claim-count line | link: cross-link | `prior-art-audit` | 2026-11-27 |
| N11 | Shapley = actuarial UDD | link: the identity (Owen 1972; actuarial UDD) | `prior-art-audit` | 2026-11-27 |
| P137 | Diamond-lattice Potts | link: cross-link | `prior-art-audit` | 2026-11-27 |
| P26 | Three-body run-price law | link: per-run prices (Suvakov-Dmitrasinovic 2015) | `prior-art-audit` | 2026-11-27 |
| Y1 | Fused whole rung n = Goodstein's H_n through x -> x+1, unique | the tie plus its uniqueness theorem; the shift itself is one line. Backs the name 'Fused Hyperoperation Algebra' for whole rungs | `hyperoperation-ladder` | 2026-11-28 |
| Y2 | Two ladders meet at exactly one step, a+b+ab | not found in a search today (thin) | `hyperoperation-ladder` | 2026-11-28 |
| Y3 | Law board for every rung, 80 Lean theorems, mod-7 proof on giant rungs | formal work; the mod-7 trick is standard, its use here is new | `hyperoperation-ladder` | 2026-11-28 |
| Y4 | Lean library, 3,954 theorems | formal work | `lean-library` | 2026-11-28 |
| Y5 | Lee-Yang holds iff a <= p on the roundness dial; p = 3 and near zone to p = 8 argued with computer checks (conditional in Lean: the analytic steps are inputs) | page's search: not found in print; Kuttner/Golubov neighbour; a specialist should read | `shape-dial-survey` | 2026-11-28 |
| Y6 | Three-slit cap on the dial, |k| < 0.07 | our bound from Kauten 2017 data | `spin-i-tie/three-slit-cap` | 2026-11-28 |
| Y7 | First-order q -> 1 slope of Bradley's q-MZVs at every depth: zeta_q(s) = zeta(s) + (q-1)D(s) + o(1-q), D a finite sum of MZVs; proved for every word (words starting 2,1 via Bradley's generalized q-duality, Ohno's relation); that D equals the one-line rule is proved except for words starting 2,1, where it is checked to 25 digits up to weight 9 | nothing found after a real search Nov 29: Zudilin 2015 (q-zeta brackets) gives leading order only, plus a one-term expansion for a different model; Kaneko-Kurokawa-Wakayama 2003 and Kawagoe-Wakayama-Yamasaki 2004 give the limit only; Bradley 2005, Ohno 1999 give the identities used. Depth 1 is a short Euler-Maclaurin step and may be folklore. Gives no new MZV relations | `q-deformation-dial` | 2026-11-29 |
| U14 | Time as a rung-1 composition chain; arrow and light speed are the same absorbing point -1/k (limit vs landing) | the join; lit check Nov 28: each piece is known (velocity addition as multiplication of Doppler factors, Wilson 2006 and Bondi's k-calculus; one-place-per-step light cones, Wolfram 2002; arrow from information loss, Landauer 1961), but no source found that ties the arrow and the speed limit to one point of one law | `time-study/tilt` | 2026-11-28 |
| N1 | Number jobs: the moves pick the system; the built four-part join holds split, complex, dual, quaternions and Grassmann; octonions have no grouped home | known: discriminant sorting of 2D algebras (Kantor–Solodovnikov), Cl(3,1) ≅ M4(R) (Lounesto), octonions non-associative (Cayley, Graves); new: the workflow reading and the built join as the one home | `0_4_4_1__number-jobs` | 2026-12-04 |

## Unsure (39)

| # | Item | What's known, or exactly what's new here | Where | Added |
|---|---|---|---|---|
| B5b | Couplings (3, -6) | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| S145 | CHSH on lp = 2 J(lp) | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M230 | Soft min cut obeys MMI | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M166 | No functor sqrt of P | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M49 | Horn coefficient a1 | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M264 | Kiss constants climb | folklore level | `prior-art-audit` | 2026-11-27 |
| M278 | Rung sheet area gauge | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M261 | e at height s | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| M62 | 3-body vs 4-body minors | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| S48 | k2-4d = s at height s | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| A29 | Order-n law on the plane | cross-link, thin search | `prior-art-audit` | 2026-11-27 |
| P173 | Helical toy blow-up | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| P174 | Homochiral NS question | thin search | `prior-art-audit` | 2026-11-27 |
| P24 | Figure-eight on Fock arc | nothing found, but the search was thin | `prior-art-audit` | 2026-11-27 |
| U1 | Helix = rim speed composed with itself at d = +-1 | reading not lit-checked | `bridges-study/helix-from-operation` | 2026-11-28 |
| U2 | Unrelated coin scales leftover by 1 + kS (mixing forces k = 0) | page: may be written somewhere | `spin-i-tie/linear-mixing` | 2026-11-28 |
| U3 | Law at k != 0 interferes at every Sorkin order | page: as far as found | `spin-i-tie/interference-law` | 2026-11-28 |
| U4 | Reflection positivity on the real dial; RP gives the energy-zero step | page: link not found, short step | `why-i/reflection-positivity` | 2026-11-28 |
| U5 | Only the backwards-reading sum has no preferred hand; eta(0) closed form | no lit check recorded | `forces round 32` | 2026-11-28 |
| U6 | Extra flex on the Freudenthal gluing; graviton cone = lattice wave | page: not found by us | `forces round 34` | 2026-11-28 |
| U7 | SO(10) route: law on the 10-sphere, one hand = one generation | group textbook (Georgi 1975); the route not lit-checked | `physics-bridges` | 2026-11-28 |
| U8 | Light-speed lag cancels pi^2; 41/16 must come from field energy | short search only | `gravity-from-theory/spinning-river` | 2026-11-28 |
| U9 | k dial on Knauf's chain gives sum phi(m)[m]_q^-beta | quick search only | `riemann/k-dial-cusp` | 2026-11-28 |
| U10 | Correction to Gupta's 2PN Lagrangian | check Eq. (7.1) before it counts | `hypersphere/orbits` | 2026-11-28 |
| U11 | 6 three-body loop types not in Li-Liao's list | newer catalogs not checked | `three-body` | 2026-11-28 |
| U12 | Decaying flow on a Klein bottle ends as one vortex | numerical, no lit check | `klein-flow` | 2026-11-28 |
| U18 | 'Probability stays 1' read through the chain as the balance input; tested: it isn't, light rides along unitarily | reading, not lit-checked; tested Nov 28 and it isn't the input: light rides along keeping probability 1 (known pieces in K32) | `time-study/probability` | 2026-11-28 |
| U19 | The chain supplies Jacobson's temperature (the 2π as the turn chain closing), heat law and additivity; it doesn't fix η = 1/4G, and phase per loop = 2S is circular as an input | reading, not lit-checked | `time-study/einstein` | 2026-11-28 |
| U20 | A step-length dial for the chain fixes G only by fitting; ties the species scale; light delay untestable (~10⁻¹⁸ s), vacuum energy 10¹²² off. None of the seven dials can fix η (no length) | reading, not lit-checked; tested Nov 28: doesn't earn its place yet | `time-study/g-dial` | 2026-11-28 |
| U21 | The operation doesn't fix the states per step D (counting works for any D; turn chain on a lattice gives a menu 2, 3, 4, 6); a fixed D sets the step in Planck units, not G, and would show as black-hole lines ωM = n ln D/8π | reading, not lit-checked | `time-study/states` | 2026-11-28 |
| U22 | The chain's count D sets one ladder of lines for every black hole; for GW150914 they'd be 11 to 17 Hz apart around the 251 Hz tone; no fixed D sits on the main tone across spins | reading, not lit-checked | `time-study/kerr-lines` | 2026-11-28 |
| U23 | The chain's counts 2, 3, 4, 6 (α = 4 ln D) all sit inside the published α range; data can't pick one | reading, not lit-checked | `time-study/ligo-check` | 2026-11-28 |
| U24 | Nothing in the theory forces the states per step: -1/k gives none, k = 0 and the circle allow any, a lattice gives a menu, i gives 4 and the d-flip gives 2 (they disagree); a step-symmetry rule would be a new postulate | reading, not lit-checked | `time-study/fix-count` | 2026-11-28 |
| U25 | The author's reason for 2: counted as states, i's 4 is one ray; the helix's two hands (twist ±i), the d-flip and the 2 patterns of what moves at the chain's speed limit all give 2, so α = 4 ln 2 = 2.77. The rule 'states per step = states of what moves at c' is still a postulate | reading, not lit-checked | `time-study/four-or-two` | 2026-11-28 |
| U26 | Horizon steps ride the chain's speed-limit fixed point, so the operation allows only 1 or 2 states per step; 1 gives no area step, so a stepped (winding) horizon carries 2. Leftover assumption: horizon steps wind | reading, not lit-checked | `time-study/forced-two` | 2026-11-28 |
| U27 | At a horizon the time helix's winding is locked to the twist for gauge-free steps (h = +-w), so the helix's own winding forces 2 states; leftover assumption: horizon steps are gauge-free | reading, not lit-checked | `time-study/winding-twist` | 2026-11-28 |
| U28 | On the time helix's grid the edge labels sit at winding 0, twist 0, so the 2 winding states per step stay 2; but if edge labels count the area step forks: 2.77 (don't count), 5.55 (one 2-valued label), 7.17 (3-valued) | reading, not lit-checked | `time-study/edge-pieces` | 2026-11-29 |
| U29 | Open hypothesis (the author's framing): reality keeps an append-only log of law steps; the log scatters across carriers so a coarse view sees disorder (entropy is the scattering itself), and time's arrow is the gap between cheap writing and hard reading; a view is the index that reads a slice back. Round 2: entropy as the cost of rerunning many event streams (KS entropy for chaotic ones) and logical depth as the arrow; depth swaps a clumped start for a simple one but still grows both ways. A reading of known pieces | reading, not lit-checked | `time-study/append-only-log` | 2026-11-30 |
| U30 | The grown time helix read in the axioms: in the polar view about the wall a law step is a turn (arg m) plus a climb (ln\|m\|); an arrow can live only on the climb and the operation keeps both directions, so the minimal extra input is one bit (the same as the light cone's future half), and given it the reversible part is exactly the turning. Light as the log's write speed: the operation's reversible self-writing log is the 1+1 wave equation, light at the write speed; the cone opens both ways and the grid picks a frame. Readings of known pieces | reading, not lit-checked | `time-study/grown-helix` | 2026-11-30 |
| U31 | Arrow from uneven memory: a law write rule whose next entry composes earlier entries unevenly (next = last ∘ the one three back) undoes exactly yet leaves a readable direction in its record; even memory leaves none; 144 of 162 invertible three-entry rules are uneven; the wall picks a side only by erasing; a commutative law field on a causal set is independent of birth order (CST's label invariance), a non-commuting one is not; written by links on a branching causal set, any memory shows its direction (even/uneven is a chain effect). Readings of known pieces | reading, not lit-checked | `time-study/written-edge` | 2026-11-30 |

## Lit check: the time study (Nov 28)

*DRAFT. A check made before the time study was shared. About a dozen web searches on Nov 28; a short check,
not a full survey. "Appears new" means nothing was found, never that nobody has it.*

| Claim | Verdict | Top source | What stays new here |
|---|---|---|---|
| Time as a chain of per-point steps; arrow and c at the one point −1/k (U14) | **pieces known, join appears new** | Wilson 2006, arXiv physics/0611192 (velocity addition is multiplying velocity factors; c goes to the end point); Bondi's k-calculus | the claim that the speed limit and the arrow are one point of one law, limit vs landing |
| Shared time axis, rate swinging in a four-leaf (U13) | **known** | Manasse–Misner 1963; arXiv 2309.05599 (2023) | the helix picture of it |
| Twist B = i·E from Bianchi plus c, no field equations (U15) | **close to known** | the EM textbook step (Faraday's law fixes B from E for a wave at c), carried to gravity by Maartens–Bassett 1998 and Przanowski et al. 2023, arXiv 2310.09429; also the four-leaf input is the vacuum condition | reading the identity as the chain closing up |
| c cuts curvature 20 → 6; "balanced for every observer" leaves the four-leaf (U16) | **known** | Pirani 1957; Bondi–Pirani–Robinson 1959; Baez–Bunn 2005 | "balanced" as the neighbour chain's rest state |
| One chain, one i, for the wave and quantum phase (U17) | **close to known** | Kolkowitz et al. 2016, PRD 94, 124043 (clocks in a wave); Przanowski et al. 2023 (wave as E + iB) | seeing both in one chain |
| The operation a + b + kab as a model of time | **appears new** | the operation is the Tsallis q-sum (see `affine-names/`); Biró 2008, arXiv 0809.4675, studies (x+y+axy)/(1+xy/c²) with Einstein addition, but time there is only bookkeeping | using the operation itself as time's step |

![Lit check](../topics/4__gravity/4_4__time-study/4_4_6__lit-check/lc1_verdicts.png)

*Lit check picture: each claim, its verdict, and the part that stays new here.*

Links: https://arxiv.org/abs/physics/0611192 · https://en.wikipedia.org/wiki/Bondi_k-calculus · https://arxiv.org/abs/2309.05599 ·
https://arxiv.org/abs/2310.09429 · https://arxiv.org/abs/1606.01859 · https://arxiv.org/abs/0809.4675 ·
https://www.wolframscience.com/nks/p518/

## Not yet sorted

The 145 write-ups were not read one by one. Rows come from the audit and from pages that have their own "already known vs new here" section. Pages without one (for example the chemistry, biology and NS planes pages) are not in the tally yet.

## Sources for today's search

- Hyperoperation background: https://en.wikipedia.org/wiki/Hyperoperation ; Mathlib `Mathlib.Data.Nat.Hyperoperation`.
- Distributivity of hyperoperations: Venkatesh, AMS Feature Column, https://mathvoices.ams.org/featurecolumn/?p=1510
- Bennett's commutative ladder: Jaramillo, https://www.arxiv.org/pdf/2012.04093
