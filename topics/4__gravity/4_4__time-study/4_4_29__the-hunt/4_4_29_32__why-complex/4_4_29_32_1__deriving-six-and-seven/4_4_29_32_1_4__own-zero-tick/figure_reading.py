"""Round 11: the form of a reading from locality. A shared record of this cell and a far cell with four values,
columns u, v, 0, 0, read in frame A (joins far values 1 with 3, 2 with 4) leaves {u, u, v, v}; read in frame B
(joins 1 with 2, 3 with 4) it leaves {u + v, u - v, 0, 0}. Same mix here, so a reading worked out from the record
alone gives the parallelogram rule, up to the reading of the empty slot 0. Right: a constant reading passes both
frames (4 against 4) but fails rule 2 ({0} against {} reads 1 against 0)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 2, figsize=(11, 4.6), gridspec_kw={"width_ratios": [1.5, 1]})
ax = axes[0]
u, v = (2, 1), (1, -1)
pts_A = [u, u, v, v]
pts_B = [(u[0] + v[0], u[1] + v[1]), (u[0] - v[0], u[1] - v[1]), (0, 0), (0, 0)]
ax.axhline(0, color="#bbbbbb", lw=0.8); ax.axvline(0, color="#bbbbbb", lw=0.8)
for p in set(pts_A):
    ax.annotate("", xy=p, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#4a7bd0", lw=2))
for p in pts_B[:2]:
    ax.annotate("", xy=p, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#d07a2a", lw=2, ls="--"))
ax.plot([0], [0], "o", color="#d07a2a", ms=9, mfc="none", mew=2)
ax.text(u[0] + 0.1, u[1] + 0.1, "u (twice)", color="#4a7bd0"); ax.text(v[0] + 0.1, v[1] - 0.3, "v (twice)", color="#4a7bd0")
ax.text(3.1, 0.1, "u + v", color="#d07a2a"); ax.text(1.1, 2.1, "u − v", color="#d07a2a")
ax.text(0.15, -0.45, "0, 0: empty slots", color="#d07a2a")
ax.set_title("Frame A leaves {u, u, v, v} (blue), frame B {u + v, u − v, 0, 0} (orange):\nsame mix, so G(u+v) + G(u−v) + 2G(0) = 2G(u) + 2G(v)", fontsize=10)
ax.set_xlim(-0.8, 3.8); ax.set_ylim(-1.6, 2.6); ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
ax = axes[1]
labels = ["frame A", "frame B", "{0}", "{ }"]
vals = [4, 4, 1, 0]
cols = ["#4a7bd0", "#d07a2a", "#3a9a5b", "#3a9a5b"]
ax.bar(labels, vals, color=cols, alpha=0.7)
for i, x in enumerate(vals):
    ax.text(i, x + 0.1, str(x), ha="center")
ax.set_title("Miss kept: the constant reading 1\npasses both frames, fails rule 2", fontsize=10)
ax.set_ylim(0, 5); ax.set_yticks([])
fig.tight_layout()
save_small(fig, "figures/reading_from_locality.png", dpi=110)
print("wrote figures/reading_from_locality.png")
