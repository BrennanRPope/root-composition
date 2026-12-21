"""Round 78: deriving the settling rule, run as fixed in the README before computing. T1: on a line of cells with the
neighbour pull and mirror walls, a wall stepped out one cell at a time keeps the wave's count (action) when the steps
are slow. T2: on the tick's own rates, the cell where a shared wall's pushes balance is the cell of least total. T3:
whether the derived rule, applied to grid cells as enclosures, decides the cell shape (round 26's rates redone finer and
extrapolated; round 77's field energies weighted by the measured fine-structure constant)."""
import math, sys, time, pathlib
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh

C2 = 0.5   # pull strength per link on the line


def modes(a):
    """Interior cells 1..a-1 between mirrors at 0 and a: patterns and rates of the tick."""
    n = a - 1
    k = np.arange(1, n + 1)
    phi = np.sqrt(2.0 / a) * np.sin(np.outer(k, np.arange(1, n + 1)) * np.pi / a)   # rows: patterns
    lam = 2 * C2 * (1 - np.cos(k * np.pi / a))
    w = np.arccos(1 - lam / 2)
    return phi, w


def actions(u, uold, a):
    phi, w = modes(a)
    q, qo = phi @ u[1:a], phi @ uold[1:a]
    A2 = (q ** 2 + qo ** 2 - 2 * np.cos(w) * q * qo) / np.sin(w) ** 2
    return w * A2 / 2, w * w * A2 / 2, w          # action, energy, rate of each pattern


def run_wall(M, a0=40, a1=60, L=70):
    phi, w = modes(a0)
    u = np.zeros(L); uold = np.zeros(L)
    u[1:a0] = phi[0] * math.cos(0.0); uold[1:a0] = phi[0] * math.cos(-w[0])
    a = a0
    J0, E0, _ = actions(u, uold, a); J0, Ea0 = J0.sum(), E0.sum() * a
    rows = []
    while True:
        for _ in range(M):
            lap = np.zeros(L); lap[1:a] = u[0:a - 1] - 2 * u[1:a] + u[2:a + 1]
            unew = 2 * u - uold + C2 * lap
            unew[a:] = 0; unew[0] = 0
            uold, u = u, unew
        J, E, wr = actions(u, uold, a)
        rows.append((a, J[0] / J0, J[0] / J.sum(), E.sum() * a / Ea0))
        if a == a1:
            break
        a += 1   # the wall steps out one cell; the new cell starts empty
    return rows


print("== T1: a wall stepped out from 40 to 60 cells ==")
t1 = {}
for M in (1, 20, 200, 2000):
    rows = run_wall(M)
    t1[M] = rows
    a, kept, share, Ea = rows[-1]
    worst_share = min(r[2] for r in rows); worst_Ea = max(abs(r[3] - 1) for r in rows)
    tag = "" if M != 2000 else (" -> passes" if worst_share >= 0.98 and worst_Ea <= 0.02 else " -> FAILS")
    print("  %4d ticks per step: lowest pattern's count kept %.4f of the start, its share at least %.4f, "
          "energy x width within %.2f%%%s" % (M, kept, worst_share, 100 * worst_Ea, tag))

print("\n== T2: a shared wall between two boxes, a + b = 120 ==")
om = lambda a: 2 * math.sin(math.pi / (2 * (a + 1)))
for Ja, Jb in ((1, 1), (4, 1)):
    tot = {a: Ja * om(a) + Jb * om(120 - a) for a in range(2, 119)}
    amin = min(tot, key=tot.get)
    # net energy released by stepping the wall one cell right, from a to a + 1
    push = {a: tot[a] - tot[a + 1] for a in range(2, 118)}
    bal = [a for a in range(2, 117) if push[a] > 0 and push[a + 1] <= 0]
    print("  counts %d and %d: least total at a = %d (b = %d, a/b = %.3f); pushes change sign moving from a = %s; %s"
          % (Ja, Jb, amin, 120 - amin, amin / (120 - amin), [x + 1 for x in bal],
             "passes" if bal and bal[0] + 1 == amin else "FAILS"))

print("\n== T3: does the derived rule pick a grid cell? ==")
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import itertools
from tiles import voronoi, region, OFF3


def lam3(pts):
    idx = {p: i for i, p in enumerate(pts)}; m = len(pts)
    A = lil_matrix((m, m))
    for p, i in idx.items():
        A[i, i] = 6.0
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            j = idx.get((p[0] + d[0], p[1] + d[1], p[2] + d[2]))
            if j is not None:
                A[i, j] = -1.0
    return eigsh(A.tocsc(), k=1, sigma=0, which="LM", return_eigenvectors=False).min(), m


BALL = math.pi ** 2 * (4 * math.pi / 3) ** (2 / 3)   # lowest Dirichlet value x volume^(2/3) for a smooth ball
res = {"rhombic dodecahedron": [], "truncated octahedron": [], "cube": []}
for h in (10, 14, 18, 22, 26):
    fcc = voronoi([v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2], 3, h)
    bcc = voronoi([v for v in itertools.product((-1, 1), repeat=3)] +
                  [tuple(2 * x for x in v) for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 1], 3, h)
    for name, pts in (("rhombic dodecahedron", fcc), ("truncated octahedron", bcc)):
        lam, m = lam3(pts)
        res[name].append((m, lam * m ** (2 / 3) / BALL))
    t = time.time()
    print("  h = %2d: rhombic dodecahedron %6d cells, %.5f of a ball; truncated octahedron %6d cells, %.5f of a ball"
          % (h, res["rhombic dodecahedron"][-1][0], res["rhombic dodecahedron"][-1][1],
             res["truncated octahedron"][-1][0], res["truncated octahedron"][-1][1]))
CUBE = 3 * math.pi ** 2 / BALL      # a smooth cube of volume 1: lowest value 3 pi^2
print("  smooth cube: %.5f of a ball (exact)" % CUBE)
ext = {}
for name in ("rhombic dodecahedron", "truncated octahedron"):
    m = np.array([r[0] for r in res[name]], float); y = np.array([r[1] for r in res[name]])
    x = m ** (-1 / 3)                       # one over the cell's width in grid steps
    f1 = np.polyfit(x[-3:], y[-3:], 1)[1]; f2 = np.polyfit(x, y, 2)[2]
    ext[name] = (f1, f2)
    print("  %s, smooth limit: %.5f (straight fit, three finest) and %.5f (quadratic fit, all five)" % (name, f1, f2))
rd, to = np.mean(ext["rhombic dodecahedron"]), np.mean(ext["truncated octahedron"])
spread = max(abs(ext["rhombic dodecahedron"][0] - ext["rhombic dodecahedron"][1]),
             abs(ext["truncated octahedron"][0] - ext["truncated octahedron"][1]))
# rest energy per cell: the lowest rate, the square root of the lowest value, in units of hbar c over the cell width
rest = {"cube": math.sqrt(CUBE * BALL), "rhombic dodecahedron": math.sqrt(rd * BALL), "truncated octahedron": math.sqrt(to * BALL)}
U = {"cube": 0.12637, "rhombic dodecahedron": 0.14118, "truncated octahedron": 0.13822}   # round 77, same cell volume
alpha = 1 / 137.036
field = {k: 4 * math.pi * alpha * v for k, v in U.items()}
for k in rest:
    print("  %-21s rest energy %.4f, field energy of one count %.5f, total %.4f (hbar c per cell width)"
          % (k, rest[k], field[k], rest[k] + field[k]))
best = min(("rhombic dodecahedron", "truncated octahedron"), key=lambda k: rest[k])
gap_rest = rest["cube"] - rest[best]; gap_field = field[best] - field["cube"]
print("  (i) cube's rest-energy excess over the %s %.4f, against the field-energy edge of cubes %.5f: ratio %.0f -> %s"
      % (best, gap_rest, gap_field, gap_rest / gap_field, "passes" if gap_rest >= 10 * gap_field else "FAILS"))
g = abs(rd - to)
print("  (ii) rhombic dodecahedron %.5f vs truncated octahedron %.5f of a ball: gap %.5f, spread of fits %.5f, ratio %.1f -> %s"
      % (rd, to, g, spread, g / spread if spread else float("inf"),
         ("passes: the %s is lighter" % ("rhombic dodecahedron" if rd < to else "truncated octahedron")) if g >= 3 * spread
         else "does not decide"))

print("\n== Rerun after T1's miss, reported apart: the lowest pattern alone, and a box ten times larger ==")


def run_parts(M, a0, a1):
    L = a1 + 10
    phi, w = modes(a0)
    u = np.zeros(L); uold = np.zeros(L); u[1:a0] = phi[0]; uold[1:a0] = phi[0] * math.cos(w[0]); a = a0
    J, E, _ = actions(u, uold, a); J0, E10, Et0 = J[0], E[0] * a, E.sum() * a
    rows = []
    while True:
        for _ in range(M):
            lap = np.zeros(L); lap[1:a] = u[0:a - 1] - 2 * u[1:a] + u[2:a + 1]
            un = 2 * u - uold + C2 * lap; un[a:] = 0; un[0] = 0; uold, u = u, un
        J, E, _ = actions(u, uold, a)
        rows.append((a, J[0] / J.sum(), E[0] * a / E10, E.sum() / (Et0 / a0)))
        if a == a1:
            break
        a += 1
    return rows


parts = {}
for a0 in (40, 400):
    for M in (200, 2000):
        rows = run_parts(M, a0, a0 * 3 // 2); parts[(a0, M)] = rows
        a, share, E1a, Et = rows[-1]
        print("  box %3d -> %3d, %4d ticks per step: lowest pattern's share %.4f, its energy x width %.4f of the start; "
              "total energy %.4f of the start (it does not fall with the width: the stepped wall takes no energy)" % (a0, a, M, share, E1a, Et))
