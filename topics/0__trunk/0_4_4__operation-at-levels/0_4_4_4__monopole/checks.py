#!/usr/bin/env python3
"""Checks for 0.4.4.4, the monopole test: octonions, 3-part tables, 5, 6 and 7 parts, spheres and the Hopf map.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_4_4_4__Monopole.lean, plus what Lean does not carry
(searches, symmetry algebras, the point-monopole flux). Exact fractions in every verdict except the marked
searches (least squares) and the point-charge solid angle (floats, with a tolerance). Evidence, not proof.
"""
import random, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import least_squares

random.seed(20261208)
rng = np.random.default_rng(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

# ---------- vectors and tables
def vadd(*vs): return [sum(t) for t in zip(*vs)]
def vsub(x, y): return [a - b for a, b in zip(x, y)]
def smul(k, x): return [k * a for a in x]
def dot(x, y): return sum(a * b for a, b in zip(x, y))
def basis(n, i): return [F(int(j == i)) for j in range(n)]
def rint(n, lo=-5, hi=5): return [F(random.randint(lo, hi)) for _ in range(n)]
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def det3(a, b, c): return dot(a, cross(b, c))
def assoc(m, x, y, z): return vsub(m(m(x, y), z), m(x, m(y, z)))
def comm(m, x, y): return vsub(m(x, y), m(y, x))
def jac(m, x, y, z):  # [[x,y],z] + [[y,z],x] + [[z,x],y] for the commutator
    return vadd(comm(m, comm(m, x, y), z), comm(m, comm(m, y, z), x), comm(m, comm(m, z, x), y))
def circ(m, k, x, y): return vadd(x, y, smul(k, m(x, y)))

# ---------- octonions, repo convention (a,b)(c,d) = (ac - conj(d) b, d a + b conj(c)); flat index as in Lean
def cd_conj(x):
    if len(x) == 1: return list(x)
    h = len(x) // 2; return cd_conj(x[:h]) + [-t for t in x[h:]]
def O(x, y):
    if len(x) == 1: return [x[0] * y[0]]
    h = len(x) // 2; a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return vsub(O(a, c), O(cd_conj(d), b)) + vadd(O(d, a), O(b, cd_conj(c)))
e = [basis(8, i) for i in range(8)]
def emb(c): return vadd(smul(c[0], e[1]), smul(c[1], e[2]), smul(c[2], e[4]))   # space = span(e1, e2, e4)
def im(x): return [F(0)] + x[1:]

print("A. Octonions: the grouping gap on a 3-plane is volume times a fixed charge")
Q = assoc(O, e[1], e[2], e[4])
check("the charge of the plane span(e1, e2, e4) is Q = [e1, e2, e4] = 2 e7", Q == smul(2, e[7]))
trip = [(rint(3), rint(3), rint(3)) for _ in range(40)]
check("volume rule: [a, b, c] = det(a, b, c) Q for all a, b, c in the plane (40 integer triples)",
      all(assoc(O, emb(a), emb(b), emb(c)) == smul(det3(a, b, c), Q) for a, b, c in trip))
e3 = O(e[1], e[2])
check("the quaternion plane span(e1, e2, e1e2) carries no charge: [e1, e2, e1e2] = 0",
      assoc(O, e[1], e[2], e3) == [0] * 8)
tri = [(im(rint(8)), im(rint(8)), im(rint(8))) for _ in range(40)]
check("on any 3-plane the gap is trilinear and alternating: [x, y, z] changes sign under a swap (40 triples)",
      all(assoc(O, y, x, z) == smul(-1, assoc(O, x, y, z)) for x, y, z in tri))
check("the charge points out of space: [x, y, z] is orthogonal to x, y, z and to 1 (40 triples)",
      all(dot(assoc(O, x, y, z), w) == 0 for x, y, z in tri for w in (x, y, z, e[0])))
def gram(x, y, z): return sp.Matrix(3, 3, lambda i, j: dot((x, y, z)[i], (x, y, z)[j])).det()
check("Harvey-Lawson: phi(x,y,z)^2 + |[x,y,z]|^2/4 = |x^y^z|^2, phi = <x, yz> (40 triples)",
      all(dot(x, O(y, z))**2 + dot(assoc(O, x, y, z), assoc(O, x, y, z)) / 4 == gram(x, y, z) for x, y, z in tri))
check("the commutator's Jacobi gap is 6 times the grouping gap: J = 6 [x, y, z] (40 triples)",
      all(jac(O, x, y, z) == smul(6, assoc(O, x, y, z)) for x, y, z in tri))
ks = [F(1), F(-2), F(3, 7)]
check("the operation's grouping gap is k^2 times the table's (octonions, 3 dials, 40 triples)",
      all(assoc(lambda u, v: circ(O, k, u, v), x, y, z) == smul(k * k, assoc(O, x, y, z)) for k in ks for x, y, z in tri[:13]))
check("the operation's Jacobi gap is k^2 times the table's, so on the plane it is 6 k^2 det Q",
      all(jac(lambda u, v: circ(O, k, u, v), emb(a), emb(b), emb(c)) == smul(6 * k * k * det3(a, b, c), Q)
          for k in ks for a, b, c in trip[:10]))
def slope(k, a): return vadd(e[0], smul(k, a))
check("through the lift the slopes m = 1 + k a miss grouping by k^3 [a, b, c]",
      all(assoc(O, slope(k, x), slope(k, y), slope(k, z)) == smul(k**3, assoc(O, x, y, z)) for k in ks for x, y, z in tri[:10]))

print("\nB. The octonion charge survives rotations of space")
def derivations(m, n, keep=None):
    s = sp.symbols(f'd0:{n*n}'); D = sp.Matrix(n, n, s); E = [basis(n, i) for i in range(n)]
    ap = lambda v: list(D * sp.Matrix(v)); eqs = []
    for i in range(n):
        for j in range(n):
            eqs += [sp.expand(l - p - q) for l, p, q in zip(ap(m(E[i], E[j])), m(ap(E[i]), E[j]), m(E[i], ap(E[j])))]
    if keep is not None:
        eqs += [D[r, c] for c in keep for r in range(n) if r not in keep]
    A, _ = sp.linear_eq_to_matrix(eqs, s)
    return [sp.Matrix(n, n, list(v)) for v in A.nullspace()]
def rotations_on(Ds, keep):
    acts = [D.extract(keep, keep) for D in Ds]
    if not acts: return False
    S = sp.Matrix([list(a) for a in acts]); r = S.rank(); gens = []
    for p, q in [(0, 1), (0, 2), (1, 2)]:
        g = sp.zeros(3, 3); g[p, q] = 1; g[q, p] = -1; gens.append(list(g))
    return all(sp.Matrix([list(a) for a in acts] + [g]).rank() == r for g in gens)
DO = derivations(O, 8)
check("the octonion symmetries (derivations) form a 14-dimensional algebra (G2)", len(DO) == 14)
DV = derivations(O, 8, keep=[1, 2, 4])
check("those keeping the plane span(e1, e2, e4) act on it as all rotations (so(3))", rotations_on(DV, [1, 2, 4]))
check("and every one of them leaves the charge Q fixed: a rotation-invariant charge outside space",
      all(D * sp.Matrix(Q) == sp.zeros(8, 1) for D in DV))
# the three rotations used in the Lean file (named there oc_rot12, oc_rot14, oc_rot24)
def octrot(p, q, extra):
    D = sp.zeros(8, 8); D[q, p] = 1; D[p, q] = -1
    for (r, c, v) in extra: D[r, c] = v
    return D
def is_der(D):
    E = [basis(8, i) for i in range(8)]; ap = lambda v: [F(int(t)) for t in D * sp.Matrix(v)]
    return all(ap(O(E[i], E[j])) == vadd(O(ap(E[i]), E[j]), O(E[i], ap(E[j]))) for i in range(8) for j in range(8))
ROT = {}
for D in DV:
    a = D.extract([1, 2, 4], [1, 2, 4])
ROTS = []
# solve for the derivation in DV whose action on the plane is each basic rotation
Sym = sp.symbols(f't0:{len(DV)}')
for (p, q) in [(0, 1), (0, 2), (1, 2)]:
    target = sp.zeros(3, 3); target[q, p] = 1; target[p, q] = -1
    comb = sum((t * D for t, D in zip(Sym, DV)), sp.zeros(8, 8))
    sol = sp.solve(list(comb.extract([1, 2, 4], [1, 2, 4]) - target), Sym, dict=True)[0]
    ROTS.append(comb.subs(sol).subs({t: 0 for t in Sym}))
check("explicit: the three plane rotations are octonion derivations that fix Q (matrices printed below)",
      all(is_der(D) and D * sp.Matrix(Q) == sp.zeros(8, 1) for D in ROTS))
for D in ROTS: print("   ", [[int(D[i, j]) for j in range(8)] for i in range(8) if any(D[i, j] for j in range(8))])

print("\nC. Uniform charge, not a point charge")
def flux_linear(rho, tet):
    # flux of B = (rho/3) r out of a tetrahedron, exact: for a linear field, flux through a flat triangle
    # is B(centroid) . (area normal); faces oriented outward
    P = tet; tot = F(0); c0 = [sum(p[i] for p in P) / 4 for i in range(3)]
    for f in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
        A, B, C = (P[i] for i in f); n = smul(F(1, 2), cross(vsub(B, A), vsub(C, A)))
        cen = [(A[i] + B[i] + C[i]) / 3 for i in range(3)]
        if dot(n, vsub(cen, c0)) < 0: n = smul(-1, n)
        tot += dot(smul(rho / 3, cen), n)
    return tot
ok = True
for a, b, c in trip[:20]:
    r = rint(3); P = [r, vadd(r, a), vadd(r, a, b), vadd(r, a, b, c)]
    ok &= flux_linear(F(5), P) == F(5) * abs(det3(a, b, c)) / 6
check("uniform magnetic charge rho: flux out of Jackiw's tetrahedron r, r+a, r+a+b, r+a+b+c is rho |det(a,b,c)|/6,"
      " the same wherever the tetrahedron sits: the table's rule", ok)
def solid_angle(tet, p):
    # signed solid angle of the tetrahedron's surface seen from p (Van Oosterom-Strackee), float
    tot = 0.0; c0 = np.mean(tet, axis=0)
    for f in [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]:
        A, B, C = (np.array(tet[i], float) for i in f)
        n = np.cross(B - A, C - A)
        if np.dot(n, (A + B + C) / 3 - c0) < 0: B, C = C, B
        a, b, c = A - p, B - p, C - p; la, lb, lc = map(np.linalg.norm, (a, b, c))
        tot += 2 * math.atan2(np.dot(a, np.cross(b, c)), la*lb*lc + np.dot(a, b)*lc + np.dot(a, c)*lb + np.dot(b, c)*la)
    return tot
tet = [[0, 0, 0], [1, 0, 0], [1, 1, 0], [1, 1, 1]]
inside = solid_angle(tet, np.array([0.75, 0.5, 0.25])); outside = solid_angle(tet, np.array([3.0, -1.0, 0.5]))
check("point monopole: the same tetrahedron gets flux 4 pi g with the charge inside and 0 outside (floats)",
      abs(inside - 4 * math.pi) < 1e-9 and abs(outside) < 1e-9)
check("so a point monopole's gap depends on where the triple sits, which no fixed table can do (bound)",
      abs(inside - outside) > 1)

print("\nD. 3-part tables: the bald spot")
c = sp.symbols('c0:27')
def Tm(x, y): return [sum(x[i] * y[j] * c[9*i + 3*j + k] for i in range(3) for j in range(3)) for k in range(3)]
E3 = [sp.Matrix([int(i == j) for j in range(3)]) for i in range(3)]
eqs = []
for p, q in [(0, 1), (0, 2), (1, 2)]:
    g = sp.zeros(3, 3); g[p, q] = 1; g[q, p] = -1
    for i in range(3):
        for j in range(3):
            eqs += list(g * sp.Matrix(Tm(list(E3[i]), list(E3[j]))) - sp.Matrix(Tm(list(g * E3[i]), list(E3[j])))
                        - sp.Matrix(Tm(list(E3[i]), list(g * E3[j]))))
A_, _ = sp.linear_eq_to_matrix(eqs, c); ns = A_.nullspace()
crossok = len(ns) == 1 and all(ns[0][9*i + 3*j + k] == ns[0][9*0 + 3*1 + 2] * sp.LeviCivita(i, j, k) for i in range(3) for j in range(3) for k in range(3))
check("the only 3-part tables that every rotation keeps are multiples of the cross product", crossok)
f3 = [basis(3, i) for i in range(3)]
check("the cross product's Jacobi gap is zero (it is a Lie bracket): no charge", jac(cross, f3[0], f3[1], f3[2]) == [0, 0, 0])
def randtable():
    C = [[rint(3) for _ in range(3)] for _ in range(3)]
    return lambda x, y: vadd(*[smul(x[i] * y[j], C[i][j]) for i in range(3) for j in range(3)])
ok = True
for _ in range(10):
    m = randtable(); QJ = jac(m, *f3)
    ok &= all(jac(m, x, y, z) == smul(det3(x, y, z), QJ) for x, y, z in trip[:8])
check("every 3-part table: Jacobi gap = det(x, y, z) times one fixed vector Q_J (10 random tables)", ok)
a3 = [F(0), F(0), F(1)]
def T3(x, y):  # the hand-made table: x*y = M (x cross y), M = 1 + [e3]x
    w = cross(x, y); return vadd(w, cross(a3, w))
QJ = jac(T3, *f3)
check("hand-made table x*y = M(x cross y), M = 1 + [e3]x: Q_J = -8 e3, and J = det Q_J",
      QJ == smul(-8, f3[2]) and all(jac(T3, x, y, z) == smul(det3(x, y, z), QJ) for x, y, z in trip))
check("it fails grouping, and not even two at a time: (e1 e1) e2 - e1 (e1 e2) = (-1, 1, 0)",
      assoc(T3, f3[0], f3[0], f3[1]) == [-1, 1, 0])
D3 = derivations(T3, 3)
check("its only symmetry is turning about the charge's own axis e3 (one derivation)",
      len(D3) == 1 and D3[0] == sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]]) * D3[0][1, 0])
check("the field that symmetry stirs on the sphere, x -> Q_J cross x, vanishes only at the poles +-e3",
      all((cross(QJ, x) == [0, 0, 0]) == (x[0] == 0 and x[1] == 0) for x in [rint(3, -2, 2) for _ in range(200)]))
check("the operation's Jacobi gap on this table is k^2 det Q_J",
      all(jac(lambda u, v: circ(T3, k, u, v), x, y, z) == smul(k * k * det3(x, y, z), QJ) for k in ks for x, y, z in trip[:10]))
def altres(n, tries):
    I = np.eye(n); best = 1e9
    for _ in range(tries):
        def r(p):
            cc = p.reshape(n, n, n); mm = lambda u, v: np.einsum('ijk,i,j->k', cc, u, v)
            Aa = lambda x, y, z: mm(mm(x, y), z) - mm(x, mm(y, z)); out = []
            for i in range(n):
                for j in range(n):
                    for l in range(n):
                        out += list(Aa(I[i], I[j], I[l]) + Aa(I[j], I[i], I[l])); out += list(Aa(I[l], I[i], I[j]) + Aa(I[l], I[j], I[i]))
            out.append(np.sum(Aa(I[0], I[1], I[2])**2) - 1.0); return np.array(out)
        best = min(best, np.linalg.norm(least_squares(r, rng.normal(size=n**3) * rng.uniform(.3, 3)).fun))
    return best
b3 = altres(3, 60)
check(f"search (least squares, 60 starts): no 3-part table groups two at a time with [e1,e2,e3] != 0 (best miss {b3:.3f})", b3 > 0.5)

print("\nE. 5, 6 and 7 parts")
def Z(x, y):  # split octonions as Zorn vector matrices (a, u, v, b)
    a, u, v, b = x[0], x[1:4], x[4:7], x[7]; cc, s, t, d = y[0], y[1:4], y[4:7], y[7]
    return ([a*cc + dot(u, t)] + vsub(vadd(smul(a, s), smul(d, u)), cross(v, t)) +
            vadd(smul(cc, v), smul(b, t), cross(u, s)) + [b*d + dot(v, s)])
def ZN(x): return x[0]*x[7] - dot(x[1:4], x[4:7])
z = [basis(8, i) for i in range(8)]
def restrict(idx):
    def m(x, y):
        X = [F(0)]*8; Y = [F(0)]*8
        for t, i in enumerate(idx): X[i] = x[t]; Y[i] = y[t]
        p = Z(X, Y); return [p[i] for i in idx]
    return m
def closed(idx): return all(all(Z(z[i], z[j])[k] == 0 for k in range(8) if k not in idx) for i in idx for j in idx)
SIZES = {5: [0, 1, 2, 6, 7], 6: [0, 1, 2, 4, 6, 7], 3: [0, 1, 7]}
for n, idx in sorted(SIZES.items()):
    m = restrict(idx); N = lambda x, idx=idx: ZN([x[idx.index(i)] if i in idx else F(0) for i in range(8)])
    T = [(rint(n), rint(n), rint(n)) for _ in range(30)]
    one_ = vadd(basis(n, 0), basis(n, n - 1))
    G = sp.Matrix(n, n, lambda i, j: (N(vadd(basis(n, i), basis(n, j))) - N(basis(n, i)) - N(basis(n, j))) / 2)
    check(f"{n} parts inside the split octonions: closed, with unit (1, 0, .., 1)",
          closed(idx) and all(m(one_, x) == x and m(x, one_) == x for x, _, _ in T))
    check(f"{n} parts: groups two at a time (alternative), so powers group too", all(assoc(m, x, x, y) == [0]*n and assoc(m, y, x, x) == [0]*n for x, y, _ in T))
    full = all(assoc(m, *t) == [0]*n for t in T)
    check(f"{n} parts: groups in full? {'yes' if full else 'no'} (as expected: {'yes' if n == 3 else 'no'})", full == (n == 3))
    check(f"{n} parts: its size N = ab - u.v multiplies, N(xy) = N(x) N(y)", all(N(m(x, y)) == N(x) * N(y) for x, y, _ in T))
    check(f"{n} parts: but the size is flat in {n - G.rank()} directions (rank {G.rank()} of {n}), so zero divisors",
          G.rank() == {3: 2, 5: 2, 6: 4}[n] and m(basis(n, 0), basis(n, n - 1)) == [0]*n)
    k = F(1); w = vadd(smul(-1, basis(n, 0)), basis(n, 1))  # 1 + k w has a = 0: on the wall
    check(f"{n} parts, k = 1: the wall N(1 + k w) = 0 exists (w = -E_a + u1 lies on it)", N(vadd(one_, smul(k, w))) == 0)
for n, idx in [(5, SIZES[5]), (6, SIZES[6])]:
    m = restrict(idx); E = [basis(n, i) for i in range(n)]; h = vsub(E[0], E[n - 1])
    q = assoc(m, h, E[1], E[2])
    check(f"{n} parts: the plane (E_a - E_b, u1, u2) is charged, [.,.,.] = 2 v3, outside the plane", q == smul(2, E[3 if n == 5 else 4]))
    Bm = sp.Matrix([h, E[1], E[2], vadd(E[0], E[n - 1])] + [E[i] for i in range(3, n - 1)]).T; Bi = Bm.inv()
    mm = lambda x, y, m=m: [sp.nsimplify(t) for t in Bi * sp.Matrix(m(list(Bm * sp.Matrix(x)), list(Bm * sp.Matrix(y))))]
    Dk = derivations(mm, n, keep=[0, 1, 2])
    check(f"{n} parts: the symmetries keeping that plane do not include its rotations (checked on this plane only)",
          not rotations_on(Dk, [0, 1, 2]))
def ker_res(f):
    f = f / np.linalg.norm(f); _, _, vt = np.linalg.svd(f[None, :]); K = vt[1:]
    CZ = np.array([[[float(t) for t in Z(z[i], z[j])] for j in range(8)] for i in range(8)])
    mm = lambda x, y: np.einsum('ijk,i,j->k', CZ, x, y)
    return np.array([f @ mm(K[i], K[j]) for i in range(7) for j in range(7)])
b7 = min(np.linalg.norm(least_squares(ker_res, rng.normal(size=8)).fun) for _ in range(100))
check(f"search (least squares, 100 starts): no 7-part piece of the split octonions is closed (best miss {b7:.3f})", b7 > 0.5)
def X7(x, y): return O([F(0)] + x, [F(0)] + y)[1:]   # the 7-part cross product: imaginary octonions
g = [basis(7, i) for i in range(7)]
QJ7 = jac(X7, g[0], g[1], g[3])
check("7-part cross product x * y = Im(xy): Jacobi gap on span(e1, e2, e4) is 12 e7, volume times a fixed charge",
      QJ7 == smul(12, g[6]) and all(jac(X7, *[[p[0], p[1], 0, p[2], 0, 0, 0] for p in t]) == smul(det3(*t), QJ7) for t in trip[:15]))
D7 = derivations(X7, 7, keep=[0, 1, 3])
check("its symmetries keeping that plane act as all rotations and fix the charge (the octonion monopole, no unit needed)",
      rotations_on(D7, [0, 1, 3]) and all(D * sp.Matrix(QJ7) == sp.zeros(7, 1) for D in D7))
check("7-part cross product: |x * y|^2 = |x|^2 |y|^2 - (x.y)^2 (a true cross product, which exists only in 3 and 7)",
      all(dot(X7(x, y), X7(x, y)) == dot(x, x)*dot(y, y) - dot(x, y)**2 for x, y in [(rint(7), rint(7)) for _ in range(30)]))
def odd_zero_divisor(n):
    C = rng.integers(-4, 5, size=(n, n, n)).astype(float)
    L = lambda x: np.einsum('ijk,i->kj', C, x)
    p, q = rng.normal(size=n), rng.normal(size=n)
    ts = np.linspace(-50, 50, 20001); d = [np.linalg.det(L(p + t*q)) for t in (ts[0], ts[-1])]
    return np.sign(d[0]) != np.sign(d[1])   # det L(x) has odd degree n, so it changes sign along a line
check("odd sizes always have zero divisors: det(left multiplication) is odd degree, so it has a real zero"
      " (sign change along a line, 30 random 3-, 5- and 7-part tables, floats)",
      all(odd_zero_divisor(n) for n in (3, 5, 7) for _ in range(10)))

print("\nF. Spheres from grains: the operation's unit shell")
def rat_unit(n):  # a rational point of the unit sphere in n parts (inverse stereographic projection)
    t = rint(n - 1, -6, 6); s = dot(t, t)
    return [(1 - s) / (1 + s)] + [2 * ti / (1 + s) for ti in t]
for n, name in [(2, "complex"), (4, "quaternions"), (8, "octonions")]:
    ok = True
    for k in ks:
        for _ in range(8):
            ua, ub = rat_unit(n), rat_unit(n)        # slopes of size 1
            a = smul(1 / k, vsub(ua, basis(n, 0))); b = smul(1 / k, vsub(ub, basis(n, 0)))
            ab = circ(O, k, a, b); m = vadd(basis(n, 0), smul(k, ab))
            ok &= dot(m, m) == 1
    check(f"{name}: grains on the shell |1 + k a| = 1 (a sphere S^{n-1} of radius 1/|k|) compose to grains on it", ok)
m5 = restrict(SIZES[5]); one5 = vadd(basis(5, 0), basis(5, 4))
far = [F(0), F(10**6), F(-10**6), F(0), F(0)]
check("5 parts: the shell N(1 + k a) = 1 is not a sphere: it runs off to infinity (a = 10^6 (u1 - u2) is on it)",
      ZN([1 + far[0], far[1], far[2], 0, 0, 0, far[3], 1 + far[4]]) == 1)
check("3 parts (a, u1, b): the size ab is indefinite (ab = -1 at a = 1, b = -1), so no sphere shell", F(1) * F(-1) < 0)

print("\nG. Losing a dimension: the Hopf map is the reading that cannot see a frame's own zero of turn")
H = lambda x, y: O(x, y)
i4 = basis(4, 1)
def hopf(q): return H(H(q, i4), cd_conj(q))
qs = [rint(4) for _ in range(30)]
check("h(q) = q i q-bar is purely imaginary with |h(q)| = |q|^2 (so unit q land on the 2-sphere)",
      all(hopf(q)[0] == 0 and dot(hopf(q), hopf(q)) == dot(q, q)**2 for q in qs))
ph = [rat_unit(2) for _ in range(10)]
check("h(q c) = h(q) for every unit c = cos + i sin: the turn about i, a frame's own zero, is forgotten",
      all(hopf(H(q, [p[0], p[1], 0, 0])) == hopf(q) for q in qs[:10] for p in ph))
pairs = [(rat_unit(4), rat_unit(4)) for _ in range(40)] + [(q, H(q, [p[0], p[1], 0, 0])) for q in [rat_unit(4) for _ in range(5)] for p in ph[:4]]
check("and only that: for unit rationals, h(q) = h(q') exactly when q-bar q' is a complex unit (60 pairs, both ways)",
      all((hopf(q) == hopf(q2)) == (H(cd_conj(q), q2)[2:] == [0, 0]) for q, q2 in pairs) and
      sum(hopf(q) == hopf(q2) for q, q2 in pairs) == 20)
def qrot(q, v): return H(H(q, v), cd_conj(q))
ok = True
for _ in range(10):
    nv = rat_unit(3); n = [F(0)] + nv
    for q in [rat_unit(4) for _ in range(5)]:
        ok &= (qrot(q, n) == n) == (q[1:] == smul(q[1] / n[1], n[1:]) if n[1] != 0 else q[1:] == [0, 0, 0])
    for p in ph[:5]:
        ok &= qrot(vadd(smul(p[0], basis(4, 0)), smul(p[1], n)), n) == n
check("picking one direction n on the 2-sphere leaves exactly the circle cos + n sin of turns that keep it"
      " (S^3 sheds two dimensions to S^1: the Hopf fibre, the form of symmetry breaking; 10 directions)", ok)

print("\nH. Lowering the dial k: structure fades, dimensions stay")
x, y, w = tri[0]
check("the operation's commutator is k [x, y] and its grouping gap k^2 [x, y, w]: both vanish as k -> 0",
      all(comm(lambda u, v: circ(O, k, u, v), x, y) == smul(k, comm(O, x, y)) for k in ks + [F(1, 10**9)])
      and assoc(lambda u, v: circ(O, F(0), u, v), x, y, w) == [0] * 8)
check("but the unit shell stays a whole S^7 at every k != 0 (radius 1/|k|): no dimension is lost by lowering k",
      all(dot(vadd(basis(8, 0), smul(k, smul(1 / k, vsub(u, basis(8, 0))))), vadd(basis(8, 0), smul(k, smul(1 / k, vsub(u, basis(8, 0)))))) == 1
          for k in [F(1), F(1, 10), F(1, 10**6)] for u in [rat_unit(8) for _ in range(5)]))
print(f"\n{sum(results)} of {len(results)} pass")
