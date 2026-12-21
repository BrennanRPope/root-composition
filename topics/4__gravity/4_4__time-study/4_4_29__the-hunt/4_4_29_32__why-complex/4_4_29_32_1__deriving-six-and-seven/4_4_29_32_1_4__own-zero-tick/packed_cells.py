"""Round 76: rounds 70, 71, 73 and 74 on close-packed cells. Run as fixed in the README before computing. Face-centred
grid (rhombic dodecahedron cells): integer points with an even coordinate sum, 12 neighbours (+-1, +-1, 0). Body-
centred grid (truncated octahedron cells): integer points with all coordinates of one parity, 8 neighbours
(+-1, +-1, +-1). Cubic grid for comparison: 6 neighbours."""
import itertools, math, random
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator

import sys
H = int(sys.argv[1]) if len(sys.argv) > 1 else 20; N = 2 * H + 1
print("box of %d points a side" % N)
ax = np.arange(-H, H + 1); X, Y, Z = np.meshgrid(ax, ax, ax, indexing="ij")
GRIDS = {
    "face-centred": ((X + Y + Z) % 2 == 0, [v for v in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, v)) == [0, 1, 1]]),
    "body-centred": ((X % 2 == Y % 2) & (Y % 2 == Z % 2), [v for v in itertools.product((-1, 1), repeat=3)]),
    "cubic": (np.ones_like(X, bool), [v for v in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, v)) == [0, 0, 1]]),
}


def solve(mask, vecs):
    def lap(v):
        u = v.reshape(X.shape); out = np.where(mask, len(vecs) * u, u)
        for vv in vecs:
            r = np.roll(u, shift=tuple(-c for c in vv), axis=(0, 1, 2))
            for a, c in enumerate(vv):          # zero beyond the box
                if c == 1:
                    idx = [slice(None)] * 3; idx[a] = -1; r[tuple(idx)] = 0
                if c == -1:
                    idx = [slice(None)] * 3; idx[a] = 0; r[tuple(idx)] = 0
            out = out - np.where(mask, r, 0)
        return out.ravel()
    b = np.zeros(X.shape); b[H, H, H] = 1.0
    x, info = cg(LinearOperator((N ** 3, N ** 3), matvec=lap), b.ravel(), rtol=1e-12, maxiter=20000)
    return x.reshape(X.shape)


def at(phi, p):
    return phi[p[0] + H, p[1] + H, p[2] + H]


phis = {k: solve(*v) for k, v in GRIDS.items()}

print("== F1: flux through closed surfaces, and the slope ==")
for name in ("face-centred", "body-centred"):
    mask, vecs = GRIDS[name]; phi = phis[name]
    for R in (2, 5, 9):
        inside = mask & (np.maximum(np.maximum(abs(X), abs(Y)), abs(Z)) <= R)
        flux = 0.0
        for p in zip(*np.nonzero(inside)):
            for v in vecs:
                q = (p[0] + v[0], p[1] + v[1], p[2] + v[2])
                if not inside[q]:
                    flux += phi[p] - phi[q]
        print("  %-13s box of half-width %d: flux %.10f" % (name, R, flux))
    d = (1, 1, 0) if name == "face-centred" else (1, 1, 1)
    ok = True; sl = []
    for k in range(4, 10):
        e1 = at(phi, tuple(k * c for c in d)) - at(phi, tuple((k + 1) * c for c in d))
        e2 = at(phi, tuple((k + 1) * c for c in d)) - at(phi, tuple((k + 2) * c for c in d))
        s = math.log(e2 / e1) / math.log((k + 1.5) / (k + 0.5)); sl.append(s); ok &= -2.1 <= s <= -1.9
    print("  %-13s slope along %s, 4 to 10 steps: %s -> %s" % (name, d, ", ".join("%.3f" % s for s in sl), "passes" if ok else "FAILS"))

print("\n== F2: the settled response along a direction ==")
for name, d in (("face-centred", (1, 1, 0)), ("body-centred", (1, 1, 1))):
    G = [at(phis[name], tuple(k * c for c in d)) for k in range(0, 12)]
    print("  %-13s positive: %s, falling: %s" % (name, all(g > 0 for g in G), all(G[k + 1] < G[k] for k in range(11))))

print("\n== F3: magnetic counts in the face-centred grid's tetrahedra and octahedra ==")
random.seed(5); NT = 12
vecs = GRIDS["face-centred"][1]
L = 3
sites = [p for p in itertools.product(range(-L, L + 1), repeat=3) if sum(p) % 2 == 0]
S = set(sites)
turn = {}
def lt(a, b):
    if (a, b) not in turn:
        turn[(a, b)] = random.randint(0, NT - 1); turn[(b, a)] = -turn[(a, b)]
    return turn[(a, b)]
def smallest(t):
    t %= NT; return t - NT if t > NT // 2 else t
def cell_count(verts, faces):
    cen = np.mean(verts, axis=0); tot = 0
    for a, b, c in faces:
        n = np.cross(np.subtract(b, a), np.subtract(c, a))
        if np.dot(n, np.mean([a, b, c], axis=0) - cen) < 0: b, c = c, b
        tot += smallest(lt(a, b) + lt(b, c) + lt(c, a))
    return tot
tet = set()
for p in sites:
    nb = [tuple(np.add(p, v)) for v in vecs if tuple(np.add(p, v)) in S]
    for a, b, c in itertools.combinations(nb, 3):
        if all(tuple(np.subtract(x, y)) in vecs for x, y in ((a, b), (b, c), (a, c))):
            tet.add(tuple(sorted((p, a, b, c))))
tcounts = [cell_count(t, list(itertools.combinations(t, 3))) for t in tet]
oct_ = []
for c in itertools.product(range(-L + 1, L), repeat=3):
    if sum(c) % 2 == 1:
        vs = [tuple(np.add(c, s * np.eye(3, dtype=int)[i])) for i in range(3) for s in (1, -1)]
        if all(v in S for v in vs):
            faces = [tuple(tuple(np.add(c, np.multiply(sg, np.eye(3, dtype=int)[i]))) for i, sg in zip(range(3), sgs))
                     for sgs in itertools.product((1, -1), repeat=3)]
            oct_.append(cell_count(vs, faces))
for name, cs in (("tetrahedra", tcounts), ("octahedra", oct_)):
    whole = all(x % NT == 0 for x in cs)
    ks = sorted(set(x // NT for x in cs))
    print("  %d %s: every count whole: %s; counts seen %s" % (len(cs), name, whole, ks))

print("\n== F4: a hedgehog over the surface of a large face-centred octahedron ==")
def solid(a, b, c):
    return 2 * math.atan2(np.dot(a, np.cross(b, c)), 1 + np.dot(a, b) + np.dot(b, c) + np.dot(c, a))
def octa_tris(n):
    tris = []
    for sg in itertools.product((1, -1), repeat=3):
        P = lambda i, j: (sg[0] * i, sg[1] * j, sg[2] * (n - i - j))
        for i in range(n):
            for j in range(n - i):
                tris.append((P(i, j), P(i + 1, j), P(i, j + 1)))
                if i + j + 2 <= n: tris.append((P(i + 1, j), P(i + 1, j + 1), P(i, j + 1)))
    return tris
def degree(centre, n=8):
    tot = 0.0
    for a, b, c in octa_tris(n):
        if np.dot(np.cross(np.subtract(b, a), np.subtract(c, a)), np.mean([a, b, c], axis=0)) < 0: b, c = c, b
        f = lambda p: (np.subtract(p, centre)) / np.linalg.norm(np.subtract(p, centre))
        tot += solid(f(a), f(b), f(c))
    return tot / (4 * math.pi)
print("  hedgehog inside: %.6f; hedgehog outside (at x = 20): %.6f" % (degree((0.3, 0.2, 0.1)), degree((20.3, 0.2, 0.1))))

print("\n== F5: which grid is rounder (information) ==")
for name, phi in phis.items():
    mask = GRIDS[name][0]; dnn = math.sqrt(2) if name == "face-centred" else (math.sqrt(3) if name == "body-centred" else 1.0)
    R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2) / dnn
    sel = mask & (abs(R - 5) < 0.5)
    vals = (phi * R * dnn)[sel]
    print("  %-13s %4d sites at 5 steps: spread of distance x potential %.2f%%" % (name, sel.sum(), 100 * (vals.max() - vals.min()) / vals.mean()))
