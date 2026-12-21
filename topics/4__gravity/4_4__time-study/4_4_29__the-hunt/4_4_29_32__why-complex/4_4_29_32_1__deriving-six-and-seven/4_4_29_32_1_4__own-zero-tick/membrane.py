"""Round 81: membrane tension, run as fixed in the README before computing. Part 1: a smooth wall that keeps energy
exactly (a strong local pull of Gaussian shape, width one cell, strength 20, round the wall's position), its mass round
79's proposal; round 80's settling tests rerun on it. Part 4: a lone ball of cells with a skin under tension. Part 5:
ripple rates against the swing's. Part 6: which packed cell tension picks."""
import math, sys
import numpy as np

C2, KW, SW, DT = 0.5, 20.0, 1.0, 0.02


class Wall:
    def __init__(self, L, x):
        self.L = L; self.x = x; self.i = np.arange(1, L, dtype=float)
        self.u = np.zeros(L - 1); self.p = np.zeros(L - 1)

    def g(self):
        z = self.i - self.x
        return z, np.exp(-z * z / (2 * SW * SW))

    def forces(self):
        u = self.u; z, g = self.g()
        a = np.concatenate(([0.0], u, [0.0]))
        F = C2 * (a[2:] - 2 * u + a[:-2]) - KW * g * u
        fw = -0.5 * KW * np.sum(u * u * z / SW ** 2 * g)
        return F, fw

    def energy(self):
        u = self.u; z, g = self.g()
        a = np.concatenate(([0.0], u, [0.0]))
        return 0.5 * (self.p @ self.p) + 0.5 * C2 * np.sum(np.diff(a) ** 2) + 0.5 * KW * np.sum(g * u * u)

    def matrix(self):
        n = self.L - 1; z, g = self.g()
        A = C2 * (2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1)) + KW * np.diag(g)
        return A


def fill(wall, EL, ER, spread, rng):
    w2, V = np.linalg.eigh(wall.matrix()); w = np.sqrt(w2)
    left = (V[: int(wall.x) - 1, :] ** 2).sum(axis=0) > 0.5
    for side, E in ((left, EL), (~left, ER)):
        idx = np.where(side)[0]
        if not spread:
            idx = idx[:1]
        ph = rng.uniform(0, 2 * np.pi, len(idx)) if spread else np.zeros(len(idx))
        A = np.sqrt(2 * E / len(idx)) / w[idx]
        wall.u += V[:, idx] @ (A * np.cos(ph)); wall.p += V[:, idx] @ (-A * w[idx] * np.sin(ph))


def run(wall, M, ticks, every=50, fixed=False):
    P = 0.0; F, fw = wall.forces(); E0 = wall.energy()
    ts, xs, dev = [], [], 0.0
    for s in range(int(ticks / DT)):
        wall.p += DT / 2 * F
        if not fixed:
            P += DT / 2 * fw
        wall.u += DT * wall.p
        if not fixed:
            wall.x += DT * P / M
        F, fw = wall.forces()
        wall.p += DT / 2 * F
        if not fixed:
            P += DT / 2 * fw
        if s % every == 0:
            ts.append(s * DT); xs.append(wall.x)
            if s % (every * 20) == 0:
                dev = max(dev, abs((wall.energy() + P * P / (2 * M)) / E0 - 1))
    return np.array(ts), np.array(xs), dev


def swings(t, x):
    win = max(1, int(200 / (50 * DT)))
    xs = np.convolve(x, np.ones(win) / win, mode="valid")
    m = xs.mean(); up = np.where((xs[:-1] < m) & (xs[1:] >= m))[0]
    return np.array([(xs[up[i]:up[i + 1]].max() - xs[up[i]:up[i + 1]].min()) ** 2 for i in range(len(up) - 1)])


if __name__ == "__main__":
    out = {}
    print("== Part 1: the smooth wall ==")
    wall = Wall(200, 100.0); fill(wall, 1.0, 0.0, False, np.random.default_rng(0))
    right = wall.i > 104
    t, x, dev = run(wall, 1.0, 20000, fixed=True)
    a = np.concatenate(([0.0], wall.u, [0.0]))
    eright = 0.5 * np.sum(wall.p[right] ** 2) + 0.5 * C2 * np.sum(np.diff(a)[105:] ** 2)
    print("  wall held still, one box's lowest pattern, 20 000 ticks: share leaked into the empty box %.2e; "
          "energy kept within %.1e" % (eright / wall.energy(), dev))
    leak_ok = eright / wall.energy() < 0.01

    def case(L, x0, spread, nsw, seed=1):
        wall = Wall(L, float(x0)); bal = L / 2
        a, b = x0, L - x0
        EL, ER = 1 / a, 1 / b; s_ = EL + ER; EL, ER = EL / s_, ER / s_     # energy x width equal: balance in the middle
        fill(wall, EL, ER, spread, np.random.default_rng(seed))
        T = 22 * L / 200 * (4400 if L == 200 else 4400)
        t, x, dev = run(wall, 100.0, nsw * 1.15 * 4400 * L / 200)
        return t, x, dev, swings(t, x)

    devs = []
    for name, (L, x0, spread, nsw) in {"R1": (200, 80, False, 20), "R2": (200, 80, True, 20),
                                        "R3": (40, 16, True, 40)}.items():
        t, x, dev, sw = case(L, x0, spread, nsw); devs.append(dev); out[name] = (t, x, sw)
        rel = sw / sw[:2].mean()
        below = np.where(rel < 0.25)[0]
        back = bool(below.size and (rel[below[0]:] > 0.5).any())
        last = rel[-2:].mean()
        if name == "R1":
            verdict = "passes: does not settle" if last >= 0.9 else "FAILS"
        elif name == "R2":
            verdict = "passes: settles and stays settled" if last < 0.25 and below.size and not back else "FAILS"
        else:
            verdict = "passes: the settling undoes itself" if below.size and back else "FAILS"
        print("  %s: %d swings; last two over first two %.3f; lowest %.3f; after first below a quarter, highest %s; "
              "energy kept within %.1e -> %s" % (name, len(sw), last, rel.min(),
                                                 ("%.3f" % rel[below[0]:].max()) if below.size else "never below",
                                                 dev, verdict))
    ok = leak_ok and max(devs) <= 1e-4
    print("  the smooth wall itself: leak under 1 %%: %s; energy within one part in ten thousand in every run: %s -> %s"
          % (leak_ok, max(devs) <= 1e-4, "passes" if ok else "FAILS: the runs above are not results"))

    print("\n== Part 4: a lone ball of cells with a skin under tension (cubic grid) ==")
    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import eigsh

    def ball_rate(R):
        pts = [p for p in np.ndindex(2 * R + 3, 2 * R + 3, 2 * R + 3)
               if sum((c - R - 1 + 0.37 * (k == 0) + 0.21 * (k == 1) + 0.11 * (k == 2)) ** 2 for k, c in enumerate(p)) <= R * R]
        idx = {p: n for n, p in enumerate(pts)}; m = len(pts); A = lil_matrix((m, m))
        for p, n in idx.items():
            A[n, n] = 6.0
            for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
                j = idx.get((p[0] + d[0], p[1] + d[1], p[2] + d[2]))
                if j is not None:
                    A[n, j] = -1.0
        lam = eigsh(A.tocsc(), k=1, sigma=0, which="LM", return_eigenvectors=False)[0]
        return math.sqrt(lam), m        # rate in units of light's speed per cell (grid wave speed one)

    J = 1.0; sigma = 1e-4
    Rs = list(range(4, 15)); F = []
    for R in Rs:
        w, m = ball_rate(R)
        Rv = (3 * m / (4 * math.pi)) ** (1 / 3)
        F.append((Rv, sigma * 4 * math.pi * Rv ** 2 + J * w))
    Rv = np.array([f[0] for f in F]); Fv = np.array([f[1] for f in F])
    k = int(np.argmin(Fv))
    Rsmooth = (J * math.pi / (8 * math.pi * sigma)) ** (1 / 3)
    stable = 0 < k < len(Fv) - 1
    print("  tension %.0e, one count: total energy at radius %s" % (sigma, ", ".join("%.1f: %.5f" % (r, f) for r, f in zip(Rv, Fv))))
    print("  least at radius %.2f (smooth formula %.2f, off by %.1f%%); rising on both sides: %s -> %s"
          % (Rv[k], Rsmooth, 100 * abs(Rv[k] / Rsmooth - 1), stable,
             "passes: tension holds the cell at its own size" if stable and abs(Rv[k] / Rsmooth - 1) <= 0.1 else "FAILS"))
    out["H"] = (Rv, Fv, Rsmooth)

    print("\n== Part 5: ripples against the swing ==")
    swing_rate = 2 * math.pi / 4400
    ripple = 1.0 * 2 * math.pi / 16       # slowest ripple on a wall 16 cells across, at light's speed (grid units)
    print("  swing %.2e per tick, slowest ripple %.2e: the ripple is %.0f times faster -> %s"
          % (swing_rate, ripple, ripple / swing_rate,
             "ripples can't take the swing's energy" if ripple > 10 * swing_rate else "ripples could take it"))

    print("\n== Part 6: which packed cell does tension pick? ==")
    cells = {"cube": (1.15450, 0.0, 6.0), "rhombic dodecahedron": (1.05169, 0.00049, 5.3454),
             "truncated octahedron": (1.05420, 0.00005, 5.3147)}
    meas = {k: (v[0] * v[2]) ** (1 / 3) for k, v in cells.items()}     # energy goes as (rate^2 x area)^(1/3)
    spread = {k: (v[1] * v[2]) ** (1 / 3) / 3 / meas[k] * meas[k] if v[1] else 0 for k, v in cells.items()}
    for k, v in meas.items():
        print("  %-21s lowest value over a ball's %.5f, area %.4f: measure %.5f" % (k, cells[k][0], cells[k][2], v))
    best = sorted(meas, key=meas.get)
    gap = meas[best[1]] - meas[best[0]]
    unc = max(meas[k] * cells[k][1] / (3 * cells[k][0]) for k in cells)
    print("  best %s, ahead of the %s by %.5f; spread from the fits %.5f; ratio %.1f -> %s"
          % (best[0], best[1], gap, unc, gap / unc, "passes: decides" if gap >= 3 * unc else "does not decide"))
