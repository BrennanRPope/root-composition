#!/usr/bin/env python3
"""Pictures for 0.4.4.2 (our own drawings, matplotlib only)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

# 1. The ladder: each doubling and what it costs, with the reason from the step.
fig, ax = plt.subplots(figsize=(10.5, 4.6)); ax.axis("off"); ax.set_xlim(0, 10.5); ax.set_ylim(0, 4.6)
levels = [("fractions", "1 part"), ("complex", "2 parts"), ("quaternions", "4 parts"),
          ("octonions", "8 parts"), ("sedenions", "16 parts")]
keeps = ["everything", "commute, group,\nsizes multiply", "group, sizes\nmultiply", "two at a time,\nsizes multiply",
         "flexible, powers,\nJordan product"]
costs = [("lose nothing", "conjugate is plain"), ("lose commuting", "conjugate isn't plain\n(ℓa = āℓ)"),
         ("lose grouping", "quaternions don't\ncommute (ab ≠ ba)"),
         ("lose two at a time,\nsizes, division", "octonions don't\ngroup")]
xs = [0.2 + 2.1 * i for i in range(5)]
for i, ((name, parts), keep) in enumerate(zip(levels, keeps)):
    col = "#cfe3f7" if i < 4 else "#f7dcc4"
    ax.add_patch(FancyBboxPatch((xs[i], 2.3), 1.7, 1.6, boxstyle="round,pad=0.05", fc=col, ec="#333"))
    ax.text(xs[i] + 0.85, 3.6, name, ha="center", fontsize=11, weight="bold")
    ax.text(xs[i] + 0.85, 3.3, parts, ha="center", fontsize=9, color="#555")
    ax.text(xs[i] + 0.85, 2.65, "keeps:\n" + keep, ha="center", va="center", fontsize=8.5)
for i, (lost, why) in enumerate(costs):
    x0, x1 = xs[i] + 1.75, xs[i + 1] - 0.05
    ax.annotate("", xy=(x1, 3.1), xytext=(x0, 3.1), arrowprops=dict(arrowstyle="->", lw=1.5))
    ax.text((x0 + x1) / 2 + 0.3, 1.75, "double:\n" + lost, ha="center", va="top", fontsize=8.5, color="#a33")
    ax.text((x0 + x1) / 2 + 0.3, 0.85, "because\n" + why, ha="center", va="top", fontsize=8, color="#555")
ax.set_title("Doubling with the operation: each step pays for one property the level below lacked", fontsize=12)
fig.tight_layout(); fig.savefig("figures/ladder.png", dpi=130); plt.close(fig)

# 2. Jordan: which Hermitian matrices obey the Jordan identity (from checks.py).
grid = np.array([[1, 1, 1], [1, 1, 1], [1, 1, 0], [1, 0, 0]])
fig, ax = plt.subplots(figsize=(5.6, 4.4))
ax.imshow(grid, cmap=matplotlib.colors.ListedColormap(["#f7dcc4", "#cfe3f7"]), vmin=0, vmax=1)
ax.set_xticks(range(3)); ax.set_xticklabels(["2×2", "3×3", "4×4"])
ax.set_yticks(range(4)); ax.set_yticklabels(["complex", "quaternions", "octonions", "sedenions"])
for i in range(4):
    for j in range(3):
        ax.text(j, i, "Jordan" if grid[i, j] else "fails", ha="center", va="center", fontsize=10)
ax.add_patch(plt.Rectangle((0.5, 1.5), 1, 1, fill=False, ec="#a33", lw=2.5))
ax.text(1, 2.3, "Albert", ha="center", fontsize=8, color="#a33")
ax.set_title("Hermitian matrices with the Jordan product")
fig.tight_layout(); fig.savefig("figures/jordan.png", dpi=130); plt.close(fig)

# 3. Sedenion zero divisors sit at the wall's real level: the least stretch of X is |real part of X|.
import sys, random
sys.path.insert(0, ".")
src = open("checks.py").read().split("NAMES =")[0]
ns = {}; exec(src, ns)
def L(X):
    cols = []
    for j in range(16):
        v = [0] * 16; v[j] = 1
        cols.append([float(t) for t in ns["flat"](ns["mul"](ns["unflat"](list(X)), ns["unflat"](v)))])
    return np.array(cols).T
U = [0] * 16; U[1] = 1; U[10] = 1
rs = np.linspace(-1.5, 1.5, 61)
smin = [np.linalg.svd(L([r] + U[1:]), compute_uv=False)[-1] for r in rs]
fig, ax = plt.subplots(figsize=(6, 4))
ax.plot(rs, smin, "o", ms=3, label="least stretch of X = r + e1 + e10")
ax.plot(rs, np.abs(rs), "-", lw=1, color="#a33", label="|r|")
ax.set_xlabel("real part r of X = 1 + kx  (r = 0 is x's real part at the wall, −1/k)")
ax.set_ylabel("smallest |Xv| over |v| = 1")
ax.legend(fontsize=9); ax.set_title("Sedenions: X kills some v only when its real part is 0")
fig.tight_layout(); fig.savefig("figures/wall_level.png", dpi=130); plt.close(fig)
