"""4.4.29.30 on a finite grid (Dec 15, 2026): what of C80's fairness holds on a finite net, and what is a limit.

G1  On a periodic 4D grid (5 cells a side, every value a whole number), sliding the points by any slide xi changes
    the rulers' table h by the slide's strain D_i xi_j + D_j xi_i but leaves every component of the second-difference
    curvature unchanged, exactly (the Lean theorem SlideFairGrid.curvature_of_slide_eq_curvature).
G2  The plain sync sum, sum of h_ij squared, does change under the same slide (the kept miss of 4.4.29.31).
G3  Whole versus cell by cell, on a piecewise-flat sphere (an icosahedron refined, vertices jittered): the loop turns
    (angle deficits) inside a cap add up to the cap's smooth curvature 2 pi (1 - cos 1) as the cells shrink, while
    each cell's own deficit over its area does not settle to the smooth value 1 (Cheeger, Mueller and Schrader 1984:
    the whole converges, the pointwise version is false).
Writes checks_grid_output.txt. A few seconds.
"""
import itertools, numpy as np

out = []
def say(s=""):
    print(s); out.append(s)
passed = 0; total = 0
def check(name, ok, detail):
    global passed, total
    total += 1; passed += bool(ok)
    say(f"{name}: {'PASS' if ok else 'FAIL'}  {detail}")

# ---- G1, G2: 4D periodic grid, whole numbers ----
N, d = 5, 4
rng = np.random.default_rng(15122026)
def D(f, i):                      # forward difference along direction i on the periodic grid
    return np.roll(f, -1, axis=i) - f
h = rng.integers(-9, 10, size=(d, d) + (N,) * d)
h = h + np.swapaxes(h, 0, 1)      # symmetric table of ruler changes
xi = rng.integers(-9, 10, size=(d,) + (N,) * d)
hs = np.array([[h[i, j] + D(xi[j], i) + D(xi[i], j) for j in range(d)] for i in range(d)])
def curv(h, i, j, m, n):
    return D(D(h[i, n], m), j) + D(D(h[j, m], n), i) - D(D(h[j, n], m), i) - D(D(h[i, m], n), j)
worst = 0; nonzero = 0
for i, j, m, n in itertools.product(range(d), repeat=4):
    a, b = curv(h, i, j, m, n), curv(hs, i, j, m, n)
    worst = max(worst, int(np.abs(a - b).max())); nonzero += int(np.count_nonzero(a))
check("G1 slide leaves every curvature component unchanged", worst == 0,
      f"largest change over all 256 components and {N**d} points: {worst} (curvature itself nonzero at {nonzero} entries)")
p0, p1 = int((h ** 2).sum()), int((hs ** 2).sum())
check("G2 plain sync sum is not fair to the slide (kept miss)", p0 != p1, f"sum h^2 before {p0}, after {p1}")

# ---- G3: whole versus cell by cell on a piecewise-flat sphere ----
def icosphere(level):
    t = (1 + 5 ** 0.5) / 2
    V = [(-1, t, 0), (1, t, 0), (-1, -t, 0), (1, -t, 0), (0, -1, t), (0, 1, t), (0, -1, -t), (0, 1, -t),
         (t, 0, -1), (t, 0, 1), (-t, 0, -1), (-t, 0, 1)]
    F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6),
         (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10),
         (8, 6, 7), (9, 8, 1)]
    V = [np.array(v, float) / np.linalg.norm(v) for v in V]
    for _ in range(level):
        cache = {}; NF = []
        def mid(a, b):
            k = (min(a, b), max(a, b))
            if k not in cache:
                m = V[a] + V[b]; V.append(m / np.linalg.norm(m)); cache[k] = len(V) - 1
            return cache[k]
        for a, b, c in F:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            NF += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
        F = NF
    return np.array(V), np.array(F)
def cap(level, jit=0.15, th0=1.0, seed=1):
    V, F = icosphere(level); r = np.random.default_rng(seed)
    e = np.linalg.norm(V[F[0, 0]] - V[F[0, 1]])
    V = V + jit * e * r.normal(size=V.shape); V /= np.linalg.norm(V, axis=1)[:, None]
    ang = np.zeros(len(V)); area = np.zeros(len(V))
    for k in range(3):
        a, b, c = V[F[:, k]], V[F[:, (k + 1) % 3]], V[F[:, (k + 2) % 3]]
        u, v = b - a, c - a
        cs = (u * v).sum(1) / np.linalg.norm(u, axis=1) / np.linalg.norm(v, axis=1)
        np.add.at(ang, F[:, k], np.arccos(np.clip(cs, -1, 1)))
        np.add.at(area, F[:, k], 0.5 * np.linalg.norm(np.cross(u, v), axis=1) / 3)
    dfc = 2 * np.pi - ang; inside = V[:, 2] > np.cos(th0)
    K = dfc[inside] / area[inside]
    return e, dfc[inside].sum(), float(np.std(K - 1))
exact = 2 * np.pi * (1 - np.cos(1.0))
rows = [cap(L) for L in range(2, 7)]
say(""); say("G3 cap of polar angle 1 on a jittered refined icosahedron; smooth total 2 pi (1 - cos 1) = %.6f" % exact)
say("   cell size   total deficit   whole error   scatter of each cell's curvature about 1")
for e, tot, sc in rows:
    say(f"   {e:9.5f}   {tot:13.6f}   {tot - exact:+11.6f}   {sc:.4f}")
errs = [abs(t - exact) for _, t, _ in rows]; scat = [s for *_, s in rows]
check("G3a the whole converges: total loop turn in the cap tends to the smooth curvature",
      errs[-1] < 0.01 * exact and errs[-1] < errs[0] / 10, f"error {errs[0]:.4f} -> {errs[-1]:.4f}")
check("G3b cell by cell does not: each cell's curvature keeps its scatter as cells shrink",
      scat[-1] > 0.5 * scat[0] and scat[-1] > 0.02, f"scatter {scat[0]:.4f} -> {scat[-1]:.4f}")
say(""); say(f"{passed} of {total} checks pass")
open(__file__.replace("checks_grid.py", "checks_grid_output.txt"), "w").write("\n".join(out) + "\n")
