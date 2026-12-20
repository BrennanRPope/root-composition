"""Round 44: a tripling ladder. Every number system on this page so far is made by doubling (0.4.4.2): pairs with a
half-turn twist, (a, b)(c, d) = (ac - conj(d) b, da + b conj(c)). This script builds the other ladder, triples with a
third-of-a-turn twist (a + b x + c x^2 with x a = sigma(a) x and x^3 = u, Dickson's cyclic construction), and asks of each
rung: which known shape does it land on, and which does it miss? All counts are exact (whole numbers, or ranks taken
modulo a prime, which can only be at most the true rank; the expected values from the literature are printed beside)."""
from fractions import Fraction
import itertools
import numpy as np
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from octonions import mul as omul, conj as oconj, add as oadd, neg as oneg, flat, build

P = 32003


def rank_mod_p(A):
    """Rank of a whole-number matrix modulo P (never more than the true rank)."""
    A = np.array(A, dtype=np.int64) % P
    A = A[np.any(A, axis=1)]
    r = 0
    for c in range(A.shape[1]):
        if r == A.shape[0]:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + nz[0]
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), P - 2, P)) % P
        rows = np.nonzero(A[:, c])[0]
        rows = rows[rows != r]
        if len(rows):
            A[rows] = (A[rows] - np.outer(A[rows, c], A[r])) % P
        r += 1
    return r


print("== Rung 1: three-part numbers a + b j + c j^2 with j^3 = 1 ==")
def tri(a, b):
    return (a[0]*b[0] + a[1]*b[2] + a[2]*b[1], a[0]*b[1] + a[1]*b[0] + a[2]*b[2], a[0]*b[2] + a[1]*b[1] + a[2]*b[0])
box = list(itertools.product(range(-2, 3), repeat=3))
print("commutative on the box:", all(tri(a, b) == tri(b, a) for a in box for b in box))
print("associative on the box:", all(tri(tri(a, b), c) == tri(a, tri(b, c)) for a in box[::7] for b in box[::5] for c in box))
j = (0, 1, 0)
print("j^3 =", tri(j, tri(j, j)), " (1 - j)(1 + j + j^2) =", tri((1, -1, 0), (1, 1, 1)))
# the product is the circulant table: the 3x3 'mass maps' of round 33 are exactly these, with c = conj(b)
def eis(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])
def to_eis(a):            # j -> omega, omega^2 = -1 - omega
    return (a[0] - a[2], a[1] - a[2])
print("j -> omega keeps the product on the box:", all(to_eis(tri(a, b)) == eis(to_eis(a), to_eis(b)) for a in box for b in box))
def eis_norm(x):
    return x[0]*x[0] - x[0]*x[1] + x[1]*x[1]
units = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if eis_norm((a, b)) == 1]
ang = sorted(round(float(np.degrees(np.angle(a + b*np.exp(2j*np.pi/3)))) % 360) for a, b in units)
print("Eisenstein units:", len(units), "at angles", ang, "-> the hexagon")

print("\n== Rung 2: nine-part numbers (clock Z and shift X over the Eisenstein numbers) ==")
w = np.exp(2j*np.pi/3)
Z = np.diag([1, w, w*w]); X = np.roll(np.eye(3), 1, axis=0)
print("Z^3 = 1:", np.allclose(np.linalg.matrix_power(Z, 3), np.eye(3)), " X^3 = 1:", np.allclose(np.linalg.matrix_power(X, 3), np.eye(3)),
      " ZX = omega XZ:", np.allclose(Z @ X, w * X @ Z))
basis9 = [np.linalg.matrix_power(Z, a) @ np.linalg.matrix_power(X, b) for a in range(3) for b in range(3)]
print("the nine Z^a X^b fill all 3x3 tables (span dim):", np.linalg.matrix_rank(np.array([m.flatten() for m in basis9])))
# the group they make, with omega: order 27 (Heisenberg group mod 3)
def key(m):
    return tuple(np.round(m.flatten(), 6).tolist())
grp = {key(np.eye(3)): np.eye(3)}; frontier = [np.eye(3)]
while frontier:
    new = []
    for g in frontier:
        for s in (Z, X):
            h = g @ s
            if key(h) not in grp:
                grp[key(h)] = h; new.append(h)
    frontier = new
print("group made by Z and X:", len(grp), "elements")
# its symmetries that keep omega: SL(2, F3) acting on the exponents (a, b)
sl23 = [m for m in itertools.product(range(3), repeat=4) if (m[0]*m[3] - m[1]*m[2]) % 3 == 1]
def m3(x, y):
    return ((x[0]*y[0] + x[1]*y[2]) % 3, (x[0]*y[1] + x[1]*y[3]) % 3, (x[2]*y[0] + x[3]*y[2]) % 3, (x[2]*y[1] + x[3]*y[3]) % 3)
def order(x, mul, one):
    y, n = x, 1
    while y != one:
        y, n = mul(y, x), n + 1
    return n
prof = {n: sum(order(m, m3, (1, 0, 0, 1)) == n for m in sl23) for n in (1, 2, 3, 4, 6)}
print("SL(2,3):", len(sl23), "elements, orders", prof)
# the 24 Hurwitz units (binary tetrahedral group)
def qmul(a, b):
    a1, a2, a3, a4 = a; b1, b2, b3, b4 = b
    return (a1*b1 - a2*b2 - a3*b3 - a4*b4, a1*b2 + a2*b1 + a3*b4 - a4*b3, a1*b3 - a2*b4 + a3*b1 + a4*b2, a1*b4 + a2*b3 - a3*b2 + a4*b1)
hur = [tuple(Fraction(s, 1) if i == k else Fraction(0) for i in range(4)) for k in range(4) for s in (1, -1)]
hur += [tuple(Fraction(s, 2) for s in signs) for signs in itertools.product((1, -1), repeat=4)]
one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
hprof = {n: sum(order(h, qmul, one) == n for h in hur) for n in (1, 2, 3, 4, 6)}
print("Hurwitz units:", len(hur), "elements, orders", hprof, "-> the same profile: the tetrahedron's double cover")
pts = list(itertools.product(range(3), repeat=2))
lines = set()
for p, q in itertools.combinations(pts, 2):
    d = ((q[0]-p[0]) % 3, (q[1]-p[1]) % 3)
    lines.add(frozenset(((p[0] + t*d[0]) % 3, (p[1] + t*d[1]) % 3) for t in range(3)))
print("Hesse configuration: 9 points (the Z^a X^b),", len(lines), "lines of 3, every pair of points on one line:",
      all(sum(p in L and q in L for L in lines) == 1 for p, q in itertools.combinations(pts, 2)))

print("\n== Rung 3: 3x3 tables of the doubled numbers (the cubic Jordan algebras) ==")
def unit(d, u):
    v = [0]*8; v[u] = 1
    return build(v)
def jordan_basis(d):
    B = []
    for i in range(3):
        M = [[0]*3 for _ in range(3)]; M[i][i] = build([1] + [0]*7); B.append(M)
    for (i, k) in ((0, 1), (0, 2), (1, 2)):
        for u in range(d):
            M = [[build([0]*8) for _ in range(3)] for _ in range(3)]
            M[i][k] = unit(d, u); M[k][i] = oconj(unit(d, u)); B.append(M)
    return [[[m if not isinstance(m, int) else build([m] + [0]*7) for m in row] for row in M] for M in B]
def matmul(A, B):
    return [[oadd(oadd(omul(A[i][0], B[0][k]), omul(A[i][1], B[1][k])), omul(A[i][2], B[2][k])) for k in range(3)] for i in range(3)]
def coords(M, d):
    v = [flat(M[i][i])[0] for i in range(3)]
    for (i, k) in ((0, 1), (0, 2), (1, 2)):
        v += flat(M[i][k])[:d]
    return v
def jordan_table(d):
    B = jordan_basis(d); n = len(B)
    C = [[None]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            AB, BA = matmul(B[a], B[b]), matmul(B[b], B[a])
            S = [[oadd(AB[i][k], BA[i][k]) for k in range(3)] for i in range(3)]
            C[a][b] = coords(S, d)           # twice the Jordan product X o Y = (XY + YX)/2
    return C
def derivation_dim(C):
    n = len(C); rows = []
    for i in range(n):
        for jj in range(i, n):
            for out in range(n):
                row = np.zeros(n*n, dtype=np.int64)
                for m in range(n):
                    row[out*n + m] += C[i][jj][m]
                for a in range(n):
                    row[a*n + i] -= C[a][jj][out]
                    row[a*n + jj] -= C[i][a][out]
                if row.any():
                    rows.append(row)
    return n*n - rank_mod_p(np.array(rows))
def det_poly(d):
    """det = abc - a n(x) - b n(y) - c n(z) + 2 Re(x y z) for [[a, z, conj y], [conj z, b, x], [y, conj x, c]]."""
    n = 3 + 3*d
    a, b, c = 0, 1, 2
    z = list(range(3, 3 + d)); y = list(range(3 + d, 3 + 2*d)); x = list(range(3 + 2*d, 3 + 3*d))
    poly = {}
    def put(mono, coef):
        key = tuple(sorted(mono)); poly[key] = poly.get(key, 0) + coef
    put((a, b, c), 1)
    for s, block in ((a, x), (b, y), (c, z)):
        for t in block:
            put((s, t, t), -1)
    E8 = [unit(8, u) for u in range(8)]
    for p, q, r in itertools.product(range(d), repeat=3):
        re = flat(omul(omul(E8[p], E8[q]), E8[r]))[0]
        if re:
            put((x[p], y[q], z[r]), 2*re)
    # entries: (0,1) = z, (0,2) = conj y, (1,2) = x; coords() reads (0,1), (0,2), (1,2): conj on y flips its imaginary signs
    return {k: v for k, v in poly.items() if v}, n
def check_det(d):
    poly, n = det_poly(d)
    rng = np.random.default_rng(1)
    ok = True
    for _ in range(5):
        v = rng.integers(-3, 4, n)
        val = sum(c*np.prod([v[i] for i in m]) for m, c in poly.items())
        if d == 1:
            M = np.array([[v[0], v[3], v[4]], [v[3], v[1], v[5]], [v[4], v[5], v[2]]], float)
            ok &= abs(np.linalg.det(M) - val) < 1e-6
        if d == 2:
            zc, yc, xc = v[3] + 1j*v[4], v[5] + 1j*v[6], v[7] + 1j*v[8]
            M = np.array([[v[0], zc, np.conj(yc)], [np.conj(zc), v[1], xc], [yc, np.conj(xc), v[2]]])
            ok &= abs(np.linalg.det(M).real - val) < 1e-6
    return ok
def det_keeper_dim(d):
    """Linear maps D with sum_ij D_ij x_j d(det)/dx_i = 0 identically: the maps that keep the determinant."""
    poly, n = det_poly(d)
    grads = [dict() for _ in range(n)]
    for m, c in poly.items():
        for pos in set(m):
            k = m.count(pos); rest = list(m); rest.remove(pos)
            grads[pos][tuple(rest)] = grads[pos].get(tuple(rest), 0) + c*k
    idx, rows = {}, []
    entries = {}
    for i in range(n):
        for jj in range(n):
            for m, c in grads[i].items():
                key = tuple(sorted(m + (jj,)))
                if key not in idx:
                    idx[key] = len(idx)
                entries[(idx[key], i*n + jj)] = entries.get((idx[key], i*n + jj), 0) + c
    A = np.zeros((len(idx), n*n), dtype=np.int64)
    for (r, col), c in entries.items():
        A[r, col] = c
    return n*n - rank_mod_p(A)
names = {1: "real", 2: "complex", 4: "quaternion", 8: "octonion"}
expect = {1: (6, 3, 8), 2: (9, 8, 16), 4: (15, 21, 35), 8: (27, 52, 78)}
for d in (1, 2, 4, 8):
    C = jordan_table(d)
    print(f"  3x3 {names[d]:10s}: dim {len(C):2d}, derivations {derivation_dim(C):2d}, determinant keepers {det_keeper_dim(d):2d}"
          f"   (literature: {expect[d]}; det check {check_det(d) if d <= 2 else 'n/a'})")
print("  -> so(3), su(3), sp(3), F4 keep the product; sl(3,R), sl(3,C), sl(3,H), E6 keep the determinant")

print("\n== Division: can a tripled level divide? ==")
# over the rationals: K = Q(theta), theta = 2cos(2 pi/7), theta^3 + theta^2 - 2 theta - 1 = 0, sigma(theta) = theta^2 - 2
def kmul(p, q):
    r = [Fraction(0)]*5
    for i in range(3):
        for k in range(3):
            r[i + k] += p[i]*q[k]
    for e in (4, 3):                         # theta^3 = 1 + 2 theta - theta^2
        c = r[e]; r[e] = 0
        r[e - 3] += c; r[e - 2] += 2*c; r[e - 1] -= c
    return r[:3]
def ksig(p):
    s = [Fraction(0)]*3; t = [Fraction(1), Fraction(0), Fraction(0)]; th = [Fraction(-2), Fraction(0), Fraction(1)]
    for c in p:
        s = [s[i] + c*t[i] for i in range(3)]; t = kmul(t, th)
    return s
def kadd(*ps):
    return [sum(p[i] for p in ps) for i in range(3)]
def kscale(c, p):
    return [c*v for v in p]
def reduced_norm(a, b, c, u):
    s, s2 = ksig, lambda p: ksig(ksig(p))
    M = [[a, kscale(u, s(c)), kscale(u, s2(b))], [b, s(a), kscale(u, s2(c))], [c, s(b), s2(a)]]
    def kdet(M):
        t = [Fraction(0)]*3
        for perm, sg in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
            t = kadd(t, kscale(sg, kmul(kmul(M[0][perm[0]], M[1][perm[1]]), M[2][perm[2]])))
        return t
    return kdet(M)
print("sigma has order 3:", ksig(ksig(ksig([Fraction(0), Fraction(1), Fraction(0)]))) == [0, 1, 0])
small = list(itertools.product((-1, 0, 1), repeat=3))
for u in (1, 2):
    zeros = 0; fixed = True
    for a in small:
        for b in small:
            for c in small:
                if not any(a + b + c):
                    continue
                N = reduced_norm([Fraction(v) for v in a], [Fraction(v) for v in b], [Fraction(v) for v in c], u)
                fixed &= N[1] == 0 and N[2] == 0
                zeros += N[0] == 0
    print(f"  twist u = {u}: norm is a fraction: {fixed}; nonzero elements with norm 0 on the box: {zeros}")
print("  u = 1 splits (a zero divisor appears); u = 2 has none, and Wedderburn's norm test (cited) says none at all,")
print("  since 2 is not a norm from the heptagon field (x^3 + x^2 - 2x - 1 has no root mod 2).")
print("  Over the reals no 3- or 9-part division algebra exists (Frobenius; Bott-Milnor-Kervaire, cited).")

print("\n== The operation on the tripled numbers: which dial keeps a three-cycle ==")
def whole_turns_eis(k, R=6):
    out = []
    for a0 in range(-R, R + 1):
        for a1 in range(-R, R + 1):
            if eis_norm(tuple(np.add((1, 0), eis(k, (a0, a1))))) == 1:
                out.append((a0, a1))
    return out
for k in ((1, -1), (2, 0), (3, 0), (1, 0)):
    print(f"  Eisenstein dial {k} (norm {eis_norm(k)}): whole values with whole undo: {len(whole_turns_eis(k))}")
print("  whole numbers at dial 2:", [a for a in range(-5, 6) if abs(1 + 2*a) == 1],
      "  Gaussian dial 1 - i:", sum(1 for a in range(-4, 5) for b in range(-4, 5)
                                   if ((1 + a + b)**2 + (b - a)**2) == 1))
print("  3-adic clock: lifts 1 + 3a mod 3^n, generated by 4:",
      [len({pow(4, t, 3**n) for t in range(3**n)}) == 3**(n - 1) for n in range(2, 9)])

print("\n== Shapes reached and missed ==")
for row in (("rung 1 (Z[j], Z[omega])", "hexagon (6 units), equilateral triangle (j)", "no tetrahedron; one plane only"),
            ("rung 2 (nonions, 3x3)", "tetrahedron's group (SL(2,3) = 24 Hurwitz units), Hesse 9-12", "no division over the reals"),
            ("rung 3 (3x3 Jordan)", "F4 (52) and E6 (78) on the octonion row", "only by putting the doubled numbers inside")):
    print("  %-26s reaches: %-58s misses: %s" % row)
