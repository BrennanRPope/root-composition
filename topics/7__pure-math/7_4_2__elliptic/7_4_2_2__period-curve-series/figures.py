"""Page 7.4.2.2: why 12 divides 5d³ + 7d⁵. Run: python3 figures.py (writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
fig, axes = plt.subplots(1, 2, figsize=(10, 4.4))
# left: square pyramids of sides 0..4 as stacked squares
ax = axes[0]
x0 = 0
for d in range(1, 5):
    for level in range(1, d + 1):
        side = level
        y = d - level
        ax.add_patch(plt.Rectangle((x0 + (d - side) / 2, y), side, 1, facecolor=plt.cm.Blues(0.3 + 0.15 * level),
                                   edgecolor="white"))
    n = sum(k * k for k in range(d + 1))
    ax.text(x0 + d / 2, -0.6, "side %d\n%d ball%s" % (d, n, "" if n == 1 else "s"), ha="center", fontsize=8)
    x0 += d + 1
ax.set_xlim(-0.5, x0); ax.set_ylim(-1.4, 5); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("square pyramids: 1, 5, 14, 30, …", fontsize=10)
# right: d²(d² − 1) next to 12·T(d)
ax = axes[1]
ds = list(range(0, 11))
T = [0]
P = [0]
for d in range(1, 12):
    P.append(P[-1] + d * d)
for d in range(1, 11):
    T.append(T[-1] + P[d - 1])
ax.plot(ds, [d * d * (d * d - 1) for d in ds], "o", color="#2a5d9f", label="d²·(d² − 1)")
ax.plot(ds, [12 * t for t in T], "-", color="#e08a1e", label="12 × (pyramids of sides 0 … d − 1)")
ax.set_xlabel("d"); ax.legend(fontsize=9, frameon=False)
ax.set_title("d²·(d² − 1) is twelve stacks of pyramids,\nso 5d³ + 7d⁵ = 12d³ + 7d·d²(d² − 1) is a multiple of 12",
             fontsize=10)
for sp in ["top", "right"]:
    ax.spines[sp].set_visible(False)
fig.tight_layout()
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
out = os.path.join(here, "figures", "twelve-pyramid-stacks.png")
save_small(fig, out, dpi=110)
print("wrote", out)
