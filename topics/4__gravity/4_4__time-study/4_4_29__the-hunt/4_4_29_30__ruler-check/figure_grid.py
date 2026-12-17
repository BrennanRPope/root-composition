"""Draws figures/rc2_grid.png for the section "On a finite grid" (Dec 15, 2026). Run: python3 figure_grid.py"""
import os, sys, numpy as np, matplotlib, matplotlib.ticker
matplotlib.use("Agg"); import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import importlib.util
spec = importlib.util.spec_from_file_location("cg", os.path.join(here, "checks_grid.py"))
cg = importlib.util.module_from_spec(spec); spec.loader.exec_module(cg)   # reruns the checks (a few seconds)

N = 12; rng = np.random.default_rng(3)
D = lambda f, i: np.roll(f, -1, axis=i) - f
x, y = np.meshgrid(np.arange(N), np.arange(N), indexing="ij")
h = np.zeros((2, 2, N, N)); bump = np.exp(-((x - 5.5) ** 2 + (y - 5.5) ** 2) / 8)
h[0, 0] = h[1, 1] = 2 * bump                       # a stretched patch: curved
xi = np.array([0.6 * np.sin(2 * np.pi * y / N), 0.6 * np.sin(2 * np.pi * x / N)])
hs = np.array([[h[i, j] + D(xi[j], i) + D(xi[i], j) for j in range(2)] for i in range(2)])
curv = lambda h: D(D(h[0, 1], 1), 0) + D(D(h[1, 0], 0), 1) - D(D(h[1, 1], 0), 0) - D(D(h[0, 0], 1), 1)
c0, c1 = curv(h), curv(hs)

fig, ax = plt.subplots(1, 4, figsize=(15, 3.8))
v = abs(c0).max()
for a, c, title, slid in ((ax[0], c0, "curvature before the slide", False), (ax[1], c1, "after sliding every point", True)):
    a.imshow(c.T, origin="lower", cmap="RdBu", vmin=-v, vmax=v)
    if slid:
        for k in range(N):
            a.plot(np.arange(N) + xi[0][:, k], k + xi[1][:, k], color="0.4", lw=0.6)
            a.plot(k + xi[0][k, :], np.arange(N) + xi[1][k, :], color="0.4", lw=0.6)
    a.set_title(title, fontsize=10); a.set_xticks([]); a.set_yticks([])
ax[1].set_xlabel(f"largest change: {abs(c1 - c0).max():.1e} (4D whole numbers: 0)", fontsize=9)
b = ax[2]; p0, p1 = (h ** 2).sum(), (hs ** 2).sum()
b.bar(["before", "after"], [p0, p1], color=["0.6", "tab:orange"]); b.set_title("plain sync sum: charges the slide", fontsize=10)
c = ax[3]; e = [r[0] for r in cg.rows]; err = [abs(r[1] - cg.exact) for r in cg.rows]; sc = [r[2] for r in cg.rows]
c.loglog(e, err, "o-", label="whole cap: total loop turn - smooth"); c.loglog(e, sc, "s--", label="cell by cell: scatter")
c.invert_xaxis(); c.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter()); c.set_xlabel("cell size (shrinking to the right)"); c.legend(fontsize=8)
c.set_title("whole converges, cells don't (CMS 1984)", fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(here, "figures", "rc2_grid.png"), dpi=90)
