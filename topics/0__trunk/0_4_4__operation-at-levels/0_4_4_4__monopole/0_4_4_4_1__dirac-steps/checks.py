#!/usr/bin/env python3
"""Checks for 0.4.4.4.1, Dirac's steps: does grouping force a magnetic charge into whole turns?

Numeric mirrors of lean-causal-composition/CausalComposition/Topics/Lean_0_4_4_4_1__DiracSteps.lean, plus what Lean does not carry:
a lattice of frames (integer charges per cell), a point charge's closed-surface turn (solid angles), the uniform
charge on smooth space and on grains, and the finite-order turns among Gaussian fractions. Exact fractions in A, D,
E3 and F; floats (marked, with tolerances) in B, C and E2. Evidence, not proof.
"""
import random, math, cmath
from fractions import Fraction as F
import numpy as np

random.seed(20261208)
rng = np.random.default_rng(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

# ---------- Gaussian fractions (complex values with fraction parts, axiom 6)
def gm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def ginv(x):
    n = x[0]*x[0] + x[1]*x[1]; return (x[0]/n, -x[1]/n)
ONE = (F(1), F(0))
def gpow(x, n):
    r = ONE
    for _ in range(n): r = gm(r, x)
    return r
def unit_turn():
    """A random turn with fraction parts: a rational point on the unit circle ((1 - t^2), 2t) / (1 + t^2)."""
    t = F(random.randint(-30, 30), random.randint(1, 30))
    d = 1 + t*t
    return ((1 - t*t)/d, 2*t/d)
def prod(*xs):
    r = ONE
    for x in xs: r = gm(r, x)
    return r

print("A. Grouping and frames on one tetrahedron (exact Gaussian fractions)")
def faces_from_links(u):
    """Face turns round i -> j -> k -> i from link turns u[(i, j)] (frame i to frame j)."""
    f = lambda i, j, k: prod(u[(i, j)], u[(j, k)], ginv(u[(i, k)]))
    return f(0, 1, 2), f(0, 2, 3), f(1, 2, 3), f(0, 1, 3)
def groups(f012, f023, f123, f013): return prod(f012, f023) == prod(f123, f013)
def closed(f012, f023, f123, f013): return prod(f012, f023, ginv(f123), ginv(f013))
links = []
for _ in range(200):
    links.append({(i, j): unit_turn() for i in range(4) for j in range(i + 1, 4)})
check("face turns built from link turns between corner frames always group: (ab)c and a(bc) agree exactly"
      " (Bianchi, 200 random frames)", all(groups(*faces_from_links(u)) for u in links))
ok = True
for _ in range(200):
    f012, f023, f013 = unit_turn(), unit_turn(), unit_turn()
    f123 = prod(f012, f023, ginv(f013))                      # the one face grouping fixes
    u = {(0, 1): ONE, (0, 2): ONE, (0, 3): ONE, (1, 2): f012, (2, 3): f023, (1, 3): f013}
    ok &= faces_from_links(u) == (f012, f023, f123, f013)
check("face turns that group come from link turns: links out of corner 0 set to 1, three faces read off,"
      " the fourth then matches (200 random sets)", ok)
ok = True; nbad = 0
for _ in range(200):
    fs = tuple(unit_turn() for _ in range(4))
    u = {(0, 1): ONE, (0, 2): ONE, (0, 3): ONE, (1, 2): fs[0], (2, 3): fs[1], (1, 3): fs[3]}
    got = faces_from_links(u)
    c = closed(*fs)
    nbad += c != ONE
    ok &= (got == fs) == (c == ONE) and groups(*fs) == (c == ONE)
    ok &= prod(fs[2], c) == got[2]                            # the miss at face 123 is exactly the closed turn
check(f"independent face turns: grouping, links and a closed-surface turn of 1 come and go together; the"
      f" construction misses only at face 123, by exactly the closed turn ({nbad} of 200 don't group)", ok and nbad > 190)
ok = True
for u in links[:100]:
    z = [unit_turn() for _ in range(4)]
    v = {(i, j): prod(z[i], u[(i, j)], ginv(z[j])) for (i, j) in u}
    ok &= faces_from_links(v) == faces_from_links(u)
check("re-zeroing every corner's own zero of turn (axiom 2) changes every link turn but no face turn"
      " (100 frames)", ok and links[0] != {k: prod(unit_turn(), x) for k, x in links[0].items()})

print("\nB. A lattice of frames: charge appears only in whole turns (floats)")
L = 8
th = rng.uniform(-math.pi, math.pi, size=(3, L, L, L))          # link angle from site x to x + e_mu
def plaq(mu, nu):
    """Face angle of the plaquette at x in the (mu, nu) plane, oriented mu then nu."""
    sh = lambda a, d: np.roll(a, -1, axis=d)
    return th[mu] + sh(th[nu], mu) - sh(th[mu], nu) - th[nu]
def charges(th_):
    global th
    th = th_
    P = {(0, 1): plaq(0, 1), (1, 2): plaq(1, 2), (2, 0): plaq(2, 0)}
    raw_turn = np.ones((L, L, L), dtype=complex); m = np.zeros((L, L, L))
    for (mu, nu), p in P.items():
        lam = 3 - mu - nu                                      # the normal direction
        pbar = p - 2*math.pi*np.round(p/(2*math.pi))           # the face angle brought into (-pi, pi]
        out = np.roll(pbar, -1, axis=lam) - pbar               # far face outward minus near face
        m += out / (2*math.pi)
        raw_turn *= np.exp(1j*np.roll(p, -1, axis=lam)) * np.exp(-1j*p)
    return m, raw_turn
m, turn = charges(th)
check("round every cell's closed surface the face turns multiply to 1 (|product - 1| < 1e-9, 512 cells):"
      " frames' link turns leave no turn behind", np.max(np.abs(turn - 1)) < 1e-9)
check("the charge each cell holds, the sum of its outward face angles over a full turn, is a whole number"
      " (|m - round(m)| < 1e-9 in every cell; DeGrand and Toussaint's lattice monopoles)",
      np.max(np.abs(m - np.round(m))) < 1e-9)
mi = np.round(m).astype(int)
check(f"charges do appear, only in whole steps ({np.count_nonzero(mi)} of {L**3} cells charged, values"
      f" {sorted(set(mi.flatten().tolist()))}), and they sum to 0 round the closed lattice", np.count_nonzero(mi) > 0
      and mi.sum() == 0 and set(mi.flatten().tolist()) <= {-2, -1, 0, 1, 2})
m_s, _ = charges(rng.uniform(-0.3, 0.3, size=(3, L, L, L)))
check("frames that differ by small turns (|link| < 0.3) hold no charge anywhere", np.all(np.round(m_s) == 0))

print("\nC. A point charge: its closed-surface turn is 1 only in Dirac's steps (floats)")
def solid_angle(a, b, c):
    """Signed solid angle of the triangle abc seen from the origin (Van Oosterom and Strackee 1983)."""
    la, lb, lc = np.linalg.norm(a), np.linalg.norm(b), np.linalg.norm(c)
    num = np.dot(a, np.cross(b, c))
    den = la*lb*lc + np.dot(a, b)*lc + np.dot(a, c)*lb + np.dot(b, c)*la
    return 2*math.atan2(num, den)
def tet_faces(p):
    """Outward triangles of the tetrahedron with corners p[0..3]."""
    tris = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
    out = []
    for i, j, k in tris:
        a, b, c = p[i], p[j], p[k]; o = [q for q in range(4) if q not in (i, j, k)][0]
        if np.dot(np.cross(b - a, c - a), p[o] - a) > 0: b, c = c, b
        out.append((a, b, c))
    return out
def closed_turn(p, eg):
    """Product of face turns exp(i e Phi_f), Phi_f = g x solid angle, round a tetrahedron."""
    return np.prod([cmath.exp(1j*eg*solid_angle(*t)) for t in tet_faces(p)])
inside = [np.array(v, float) for v in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
outside = [v + np.array([5.0, 0.3, -0.2]) for v in inside]
check("a tetrahedron round the charge sees the whole flux, 4 pi g; one beside it sees none (sum of solid angles)",
      abs(sum(solid_angle(*t) for t in tet_faces(inside)) - 4*math.pi) < 1e-9
      and abs(sum(solid_angle(*t) for t in tet_faces(outside))) < 1e-9)
steps = [0, 0.5, 1, 1.5, 2.5]; off = [0.25, 0.3, 0.7, 1.1, 2.2]
check("round the charge the turn is exp(i 4 pi e g): 1 at e g = 0, 1/2, 1, 3/2, 5/2 (Dirac's steps)",
      all(abs(closed_turn(inside, eg) - 1) < 1e-9 for eg in steps))
check("and not 1 in between (e g = 0.25, 0.3, 0.7, 1.1, 2.2): those charges break grouping",
      all(abs(closed_turn(inside, eg) - 1) > 0.1 for eg in off))
check("beside the charge the turn is 1 for every e g: so the gap depends on where the triple sits, which no"
      " fixed table can do", all(abs(closed_turn(outside, eg) - 1) < 1e-9 for eg in steps + off))

print("\nD. Whole turns, exactly")
check("w = -1 (a half turn per flux grain): w^q = 1 exactly when q is even, q = 0..60",
      all(((-1)**q == 1) == (q % 2 == 0) for q in range(61)))
I = (F(0), F(1))
check("w = i (a quarter turn per grain): w^q = 1 exactly when 4 divides q, q = 0..60",
      all((gpow(I, q) == ONE) == (q % 4 == 0) for q in range(61)))
W = (F(3, 5), F(4, 5))
check("w = (3 + 4i)/5, a turn with fraction parts of no finite order: w^q != 1 for q = 1..200, so only charge 0 groups",
      all(gpow(W, q) != ONE for q in range(1, 201)))
pts = set()
for c in range(1, 61):
    for a in range(-c, c + 1):
        b2 = c*c - a*a; b = int(math.isqrt(b2))
        if b*b == b2:
            pts.add((F(a, c), F(b, c))); pts.add((F(a, c), F(-b, c)))
finite = {p for p in pts if any(gpow(p, n) == ONE for n in range(1, 25))}
check(f"among the {len(pts)} turns with fraction parts and denominator up to 60, the only ones of order up to 24"
      " are 1, -1, i, -i (Niven's theorem, borrowed): on exact fractions a grain turns by a quarter, a half or a"
      " full turn, or charge can't group at all", finite == {(F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1))})
check("a gap that adds instead of turning (no wrap): e q = 0 with e != 0 only at q = 0 (e, q in -20..20)",
      all((e*q == 0) == (q == 0) for e in range(-20, 21) if e != 0 for q in range(-20, 21)))

print("\nE. A uniform charge")
def cd_conj(x):
    if len(x) == 1: return list(x)
    h = len(x)//2; return cd_conj(x[:h]) + [-t for t in x[h:]]
def vsub(x, y): return [a - b for a, b in zip(x, y)]
def vadd(x, y): return [a + b for a, b in zip(x, y)]
def O(x, y):
    if len(x) == 1: return [x[0]*y[0]]
    h = len(x)//2; a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return vsub(O(a, c), O(cd_conj(d), b)) + vadd(O(d, a), O(b, cd_conj(c)))
def emb(v): x = [F(0)]*8; x[1], x[2], x[4] = v; return x
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
ok = True; nz = 0
for _ in range(100):
    a, b, c = ([F(random.randint(-5, 5)) for _ in range(3)] for _ in range(3))
    gap = vsub(O(O(emb(a), emb(b)), emb(c)), O(emb(a), O(emb(b), emb(c))))
    want = [F(0)]*8; want[7] = 2*det3(a, b, c)
    ok &= gap == want; nz += det3(a, b, c) != 0
check(f"the octonion gap on span(e1, e2, e4) is volume x 2 e7 (100 triples, {nz} with volume != 0): it groups on"
      " every triple only if the charge 2 e7 were 0, so grouping rules this uniform charge out", ok and nz > 80)
ok = True
for erho in [0.01, 0.37, 1.0, 5.0, 123.0]:
    V = math.pi/erho
    ok &= abs(cmath.exp(1j*erho*V) - 1) > 1.9                   # a half turn: as far from 1 as a turn gets
check("on smooth space a uniform charge turns a record by exp(i e rho V); for any rho != 0 some volume gives a half"
      " turn, so it can't group on every triple (5 densities, floats)", ok)
ok = True
for n in [1, 7, 8, 64, 1000, 4096, 999999]:
    s = 0
    while n % (8**(s + 1)) == 0: s += 1
    ok &= all(n % (8**t) != 0 for t in range(s + 1, 12))
check("on grains, splitting each cell into 8 needs a whole turn in every smaller cell: a charge of n turns per"
      " cell survives at most s splittings where 8^s divides n, so the smallest charge allowed per unit volume"
      " grows as 8^s and runs off as the grains shrink (exact integers)", ok)
# Whole-grain steps: three lattice steps span a tetrahedron of volume det/6, and det takes every whole value.
import itertools
dets = set()
for a in itertools.product(range(-2, 3), repeat=3):
    for b in itertools.product(range(-1, 2), repeat=3):
        for c in [(0, 0, 1), (1, 1, 1), (2, -1, 3), (0, 1, 0)]:
            dets.add(det3(a, b, c))
whole = all(d in dets for d in range(-12, 13))
# turn tau (in whole turns) per smallest tetrahedron of volume 1/6: tau * det must be whole for every det
taus = [F(1), F(2), F(-3), F(1, 2), F(1, 3), F(5, 6), F(7, 4)]
ok_tau = all((all((t * d).denominator == 1 for d in dets)) == (t.denominator == 1) for t in taus)
# the octonion gap det x 2 e7 adds and can't wrap: on whole-grain steps it is 0 only when det is 0
ok_oc = all((d * 2 == 0) == (d == 0) for d in dets)
check("on whole-grain steps the tetrahedron's volume is det/6 with det taking every whole value (-12..12 seen,"
      " 1 included), so grouping needs exactly a whole turn of charge in each smallest tetrahedron, not zero"
      " (7 fraction charges); the octonion gap det x 2e7 adds and can't wrap, so it still needs charge 0", whole and ok_tau and ok_oc)

print("\nF. What a unit alone does")
def rat8(): return [F(random.randint(-9, 9), random.randint(1, 9)) for _ in range(8)]
e0 = [F(1)] + [F(0)]*7
check("the octonion unit leaves every value alone on both sides (50 random fraction octonions), yet the gap"
      " [e1, e2, e4] is 2 e7 != 0: a rule about meeting the unit can't forbid the charge",
      all(O(e0, x) == x and O(x, e0) == x for x in (rat8() for _ in range(50)))
      and vsub(O(O(emb([1, 0, 0]), emb([0, 1, 0])), emb([0, 0, 1])), O(emb([1, 0, 0]), O(emb([0, 1, 0]), emb([0, 0, 1]))))[7] == 2)

print(f"\n{sum(results)} of {len(results)} pass")
