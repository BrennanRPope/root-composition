"""Writes lie_map.tsv, the chart's data: one row per Lie algebra, its status and the evidence for it.
Kept as a script so the rows read as code review. Run: python3 build_tsv.py"""
import csv
P45 = "topics/0__trunk/0_4_5__operation-across-lie-families/checks_output.txt"
P451 = "topics/0__trunk/0_4_5__operation-across-lie-families/0_4_5_2__symplectic/checks_output.txt"
P45R = "topics/0__trunk/0_4_5__operation-across-lie-families/README.md"
R36 = "topics/4__gravity/4_2_5__forces-as-curvature/4_2_5_32__round36/checks_output.txt"
P44 = "topics/0__trunk/0_4_4__operation-at-levels/README.md"
TB = "lean-library-mathlib/FusedAlgebra/Topics/TwistedBoosts.lean"
ES3 = "lean-library-mathlib/FusedAlgebra/Topics/EllipticS3.lean"
PB = "topics/4__gravity/4_5_2__physics-bridges/README.md"
ES = "topics/2__shapes/2_1_6__exceptional-shapes/README.md"
GL = "lean-library/FusedAlgebra/Topics/Lean_7_1_3__GroupsLie.lean"
SI = "lean-library/FusedAlgebra/Foundations/Lean_0_7__SlopeIntercept.lean"
QA = "lean-causal-composition/CausalComposition/Topics/Lean_3_4_2__QuantumAction.lean"
CK = "topics/3__quantum/3_1__why-i/3_1_1__cayley-klein/checks_output.txt"
CKR = "topics/3__quantum/3_1__why-i/3_1_1__cayley-klein/README.md"
DM = "topics/3__quantum/3_1__why-i/3_1_4__dial-map/checks_output.txt"
KP = "topics/3__quantum/3_1__why-i/3_1_6__kappa-poincare/README.md"
DA = "topics/1__dials/1_1_3__dial-audit/README.md"
WI = "topics/3__quantum/3_1__why-i/README.md"
FM = "topics/4__gravity/4_4__time-study/4_4_1__g-weakness/4_4_1_2__forces-meet/README.md"
ST = "topics/4__gravity/4_5_3__string-theory/README.md"
DEP = "topics/9__reviews/9_5_1__dependency-map/README.md"
SU3 = "topics/0__trunk/0_4_5__operation-across-lie-families/0_4_5_1__su3/checks_output.txt"
EX = "topics/0__trunk/0_4_7__operation-on-exceptionals/checks_output.txt"
SUN = "topics/0__trunk/0_4_5__operation-across-lie-families/0_4_5_3__su-n/checks_output.txt"
EX8 = "topics/0__trunk/0_4_7__operation-on-exceptionals/checks_e8_output.txt"

SPHERE = (R36, "all of SO(n-1) on the sphere S^(n-1)")
CAYLEY_OK = (P45R, "it works for the rotation, unitary and symplectic groups")
SU_FAIL = (P45R, "breaks for the special unitary groups SU(n) with n ≥ 3")
EXC_FAIL = (P45R, "does not work for any exceptional group")
F4P = r"\bF4\b[^\n]{0,60}(Lie|exceptional|Jordan|Albert)|(Lie|exceptional|Jordan|Albert)[^\n]{0,60}\bF4\b|F₄"
E6P = r"\bE6\b[^\n]{0,60}(Lie|exceptional|GUT|Jordan)|(Lie|exceptional|GUT|Jordan)[^\n]{0,60}\bE6\b"
E7P = r"\bE7\b[^\n]{0,60}(Lie|exceptional|Jordan|supergravity)|(Lie|exceptional|Jordan|supergravity)[^\n]{0,60}\bE7\b|E₇"

rows = []
def r(id, part, fam, rank, name, status, ev=(), absent="", note=""):
    rows.append(dict(id=id, part=part, family=fam, rank=rank, name=name, status=status,
                     evidence=" ;; ".join(f"{p}::{t}" for p, t in ev), absent=absent, note=note))

# compact simple algebras, by Cartan family and rank
r("A1", "compact", "A", 1, "su(2)", "T", [(P45, "su(2): det Cayley = 1"), (P44, "it takes 4π to come home"),
  (R36, "S^3: 3 (SO(3) has 3)"), (TB, "for `q = 1` it is `SU(2)`"), (ES3, "unit quaternions as `2 × 2` matrices")],
  note="= so(3) = sp(1); the half turn (4π) falls out of the law on 2x2 values")
r("A2", "compact", "A", 2, "su(3)", "N", [(P45, "su(3): det Cayley != 1"), (SU3, "the miss is the d-symbol (cubic Casimir)"),
  (R36, "colour is the rotation of 6 of them")],
  note="the law's Cayley lands in U(3), one phase off SU(3), and the phase is the cubic Casimir (0.4.5.1)")
r("A3", "compact", "A", 3, "su(4)", "T", [(SU3, "dial on su(4): s>0 su(4) (0,15,0)"), SPHERE, (PB, "45 + 15 + 60 + 64 + 64")],
  note="= so(6); the law's s dial runs su(4) to u(3) ⋉ C³ and su(3,1) (0.4.5.1); its 4-dim Cayley still fails as for su(3)")
r("A4", "compact", "A", 4, "su(5)", "N", [(SUN, "a function of the Casimirs tr H^m alone"), (SUN, "k^5 when the cubic Casimir is 0 (SU(5))"),
  (FM, "Minimal supersymmetric SU(5) antiscreens")],
  note="the law's Cayley lands in U(5), off SU(5) by a phase set by the odd Casimirs (cubic, quintic) (0.4.5.3)")
for n in range(5, 9):
    r(f"A{n}", "compact", "A", n, f"su({n+1})", "N", [(SUN, "n = 2..9: the lift's phase is 2 arg sum_m (ik)^m e_m"), (SUN, "+- pairs, every odd e_m is 0")],
      note="off SU(n) by one phase, a function of the odd Casimirs; lands only on +- spectra, the so(n) directions up to basis (0.4.5.3)")
r("B1", "compact", "B", 1, "so(3)", "T", [(R36, "S^3: 3 (SO(3) has 3)")], note="= su(2)")
r("B2", "compact", "B", 2, "so(5)", "T", [(P45, "so(5) -> SO(5)"), (R36, "S^5: 10 (SO(5) has 10)")], note="= sp(2)")
r("B3", "compact", "B", 3, "so(7)", "T", [(R36, "S^7: 21 (SO(7) has 21)")], note="the law on the octonions' 7-sphere sees SO(7), not G2")
for n in range(4, 9):
    r(f"B{n}", "compact", "B", n, f"so({2*n+1})", "Tp", [SPHERE], note="sphere result, not run at this size")
r("C1", "compact", "C", 1, "sp(1)", "T", [(P45, "su(2): det Cayley = 1")], note="= su(2)")
r("C2", "compact", "C", 2, "sp(2)", "T", [(P45, "so(5) -> SO(5)"), (P45, "sp(4,R) -> Sp(4,R)")], note="= so(5); its split form sp(4,R) checked too")
for n in range(3, 9):
    r(f"C{n}", "compact", "C", n, f"sp({n})", "T", [(P451, "compact sp(n), n = 3..8: Cayley lands in Sp(n)")],
      note="Cayley run at this size in 0.4.5.2")
r("D2", "compact", "D", 2, "so(4)", "T", [(R36, "S^4: 6 (SO(4) has 6)"), (P44, "(4,0), (3,1), (2,2), (1,3), (0,4)")], note="= su(2)+su(2)")
r("D3", "compact", "D", 3, "so(6)", "Tp", [SPHERE], note="= su(4)")
r("D4", "compact", "D", 4, "so(8)", "Tp", [SPHERE], absent=r"triality", note="covered by the sphere result; triality never touched")
r("D5", "compact", "D", 5, "so(10)", "T", [(R36, "S^10: 45 (SO(10) has 45)"), (R36, "One hand of its spinor is exactly one generation")],
  note="the law on a 10-sphere: SO(10) with one Standard Model generation")
for n in range(6, 9):
    r(f"D{n}", "compact", "D", n, f"so({2*n})", "Tp", [SPHERE], note="sphere result, not run at this size")
r("G2", "compact", "G", 2, "G2", "T", [(P45, "but not an automorphism (outside G2)"), (P45, "G2 miss grows like k^3"),
  (R36, "octonion product's own symmetries: 14 (G2)"), (EX8, "dims 14, 52, 78, 133, 248 = G2, F4, E6, E7, E8")],
  note="the law on the octonions misses G2 at order k^3 (a bound kept); stacked twice (law on a line acting on binary cubics, plus the law on a line) it gives G2(2) (0.4.7 round 2)")
r("F4", "compact", "F", 4, "F4", "T", [(EX, "dims 3, 8, 21, 52 = so3, su3, sp3, F4"), (EX, "an F4 move applied to b")],
  note="the law's automorphisms on the Albert algebra; where the law stops grouping its miss is an F4 turn (0.4.7)")
r("E6", "compact", "E", 6, "E6", "T", [(EX, "dims 8, 16, 35, 78 = sl3(R), sl3(C), su*(6), E6"), (EX, "su*(6), E6(-26)")],
  note="the symmetries of the law's wall N(1 + ka) = 0 on the Albert algebra, real form E6(-26) (0.4.7)")
r("E7", "compact", "E", 7, "E7", "T", [(EX, "close into dims 21, 35, 66, 133")],
  note="shift + multiply + the law's undo generate the conformal algebra E7(-25) of the Albert algebra (0.4.7)")
r("E8", "compact", "E", 8, "E8", "T", [(ES, "exact E8 root system"), (PB, "45 + 15 + 60 + 64 + 64"), EXC_FAIL,
  (EX8, "dims 14, 52, 78, 133, 248 = G2, F4, E6, E7, E8"), (EX8, "112 noncompact, 136 compact")],
  note="the law stacked twice: E7 (the law's moves on the Albert algebra) on the wall's 56 cubic polynomials, plus the law on a line, joined by Jacobi: E8(-24) (0.4.7 round 2)")

# real forms that matter for physics
r("sl2R", "forms", "A1 split", 1, "sl(2,R) = so(2,1) = sp(2,R)", "T", [(GL, "theorem br_jacobi"), (P45, "so(1,2) -> SO(1,2) (boosts included)"),
  (CK, "turns kappa-tangent addition into a o_k b exactly")], note="Lean: the 3-dim bracket and its Killing form")
r("so13", "forms", "D2 Lorentz", 2, "so(1,3) = sl(2,C)", "T", [(P44, "are exactly the Lorentz group")], note="the dial K = diag(1,-1,-1,-1) gives Lorentz symmetry; boosts are the law moving its identity")
r("so22", "forms", "D2 split", 2, "so(2,2)", "T", [(P44, "(4,0), (3,1), (2,2), (1,3), (0,4)")], note="every signature gives a good law; none is picked")
r("so14", "forms", "B2 de Sitter", 2, "so(1,4) de Sitter", "T", [(DM, "de Sitter and anti-de Sitter are rigid (H^2 = 0)")], note="reproduced as Cayley-Klein matrices; k is one Cayley-Klein label (3.1.1)")
r("so23", "forms", "B2 anti-de Sitter", 2, "so(2,3) anti-de Sitter", "T", [(DM, "de Sitter and anti-de Sitter are rigid (H^2 = 0)")], note="as de Sitter")
r("so15", "forms", "D3 Lorentz", 3, "so(1,5) = sl(2,H)", "T", [(P44, "2, 3, 5 or 9 space directions")], note="quaternion entries give 1+5")
r("so19", "forms", "D5 Lorentz", 5, "so(1,9) = sl(2,O)", "T", [(P44, "The octonion line here is the determinant formula only"), (EX, "Lorentz [3, 6, 15, 45]")], note="the wall keepers of 2x2 octonion values, built (0.4.7); the law itself loses its grouping there")
r("sp4R", "forms", "C2 split", 2, "sp(4,R)", "T", [(P45, "sp(4,R) -> Sp(4,R)")], note="the law's Cayley lands in Sp(4,R)")
r("sp2nR", "forms", "Cn split", 3, "sp(2n,R), n ≥ 3", "T", [(P451, "split sp(2n,R), n = 3..8: Cayley keeps the symplectic form"),
  (P451, "3 degrees of freedom: 1000 law-built midpoint steps keep the energy and the form")],
  note="Cayley = implicit midpoint; run to n = 8 and on 3 degrees of freedom in 0.4.5.2")
r("so24", "forms", "D3 conformal", 3, "so(2,4) = su(2,2) conformal", "T", [(EX, "so(4,2) = su(2,2)")],
  note="shift + multiply + the law's undo on 2x2 complex values (0.4.7)")
r("su21", "forms", "A non-compact", 2, "su(2,1), su(3,1)", "T", [(SU3, "s = -1 on the CP2 dial is su(2,1)"), (SU3, "s<0 su(3,1) (6,9,0)")],
  note="the s dial on su(3) and su(4) at s < 0 (0.4.5.1)")
r("supq", "forms", "A non-compact", 4, "su(p,q), p+q ≥ 5", "U", [],
  absent=r"SU\(p, ?q\)|su\(p, ?q\)|SU\((4, ?1|3, ?2|2, ?3|1, ?4)\)|su\((4, ?1|3, ?2|2, ?3|1, ?4)\)", note="nothing in the repo")
r("sl3R", "forms", "A split", 2, "sl(3,R)", "T", [(SU3, "s = -1 on the rotor dial is sl(3,R)")], note="the s dial on su(3) around so(3) (0.4.5.1)")
r("slnR", "forms", "A split", 3, "sl(n,R), n ≥ 4", "U", [], absent=r"SL\((4|5|n), ?R\)|sl\((4|5|n), ?R\)", note="the law reaches GL(n) but det = 1 is asked only at n = 3")
r("gln", "forms", "reductive", 0, "gl(n)", "T", [(P44, "has an eigenvalue −1/k")], note="the matrix law itself: I + kA is any invertible matrix, wall det(I + kA) = 0")
r("un", "forms", "reductive", 0, "u(n)", "T", [(P45, "u(3) -> U(3)")], note="Cayley keeps U(n)")

# inhomogeneous, solvable and nilpotent algebras
r("aff1", "inhom", "solvable", 2, "aff(1), the ax+b group", "T", [(SI, "theorem lawMap_comp_circK"), (GL, "theorem T_comp")], note="the law's own group: y = mx + b with m = 1 + k·a, b = a")
r("an3", "inhom", "solvable", 4, "an(3), κ-Poincaré momenta", "T", [(KP, "whole κ-Poincaré momentum group")], note="the full stretch-and-shift chain")
r("heis", "inhom", "nilpotent", 3, "Heisenberg h(3)", "T", [(QA, "Phase-space moves (the Heisenberg group over the rationals)"), (WI, "levy_three"),
  (DM, "can be deformed into [x, p] = hbar (Heisenberg)")], note="Lean: phase-space moves; path records as signed area")
r("gal", "inhom", "kinematical", 10, "Galilei", "T", [(QA, "theorem galilean_compose"), (DM, "Galilei can be deformed")], note="the s = 0 end of the 1→2 dial")
r("barg", "inhom", "kinematical", 11, "Bargmann", "T", [(DM, "1+1 Bargmann (Galilei with mass")], note="reproduced, still deformable")
r("poin", "inhom", "kinematical", 10, "Poincaré iso(1,3)", "T", [(DM, "are 10-dimensional Lie algebras (Jacobi holds)"), (KP, "whole κ-Poincaré momentum group")], note="built as Cayley-Klein matrices; deforms toward de Sitter")
r("iso2", "inhom", "Euclidean", 3, "iso(2)", "T", [(DA, "generators of SO(3), the Euclidean group and SO(2,1)"), (CKR, "sphere, Euclidean and hyperbolic planes")], note="one of the nine plane geometries")
r("iso3", "inhom", "Euclidean", 6, "iso(3)", "Tp", [(DM, "are 10-dimensional Lie algebras (Jacobi holds)")], note="sits inside the 3+1 algebras; never run on its own")
r("nh", "inhom", "kinematical", 10, "Newton–Hooke", "B", [(CKR, "oscillating Newton–Hooke, Galilean and expanding Newton–Hooke")], note="named on the nine-geometry map; no check of its own")
r("carr", "inhom", "kinematical", 10, "Carroll", "B", [(DEP, "Carroll, Jacobson and teleparallel")], note="a candidate on a checklist only")
r("kac", "inhom", "infinite", 0, "Kac–Moody, Virasoro", "B", [(ST, "the Virasoro algebra")], note="named in the string page; nothing built")

with open("lie_map.tsv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
    w.writeheader(); w.writerows(rows)
print(len(rows), "rows")
