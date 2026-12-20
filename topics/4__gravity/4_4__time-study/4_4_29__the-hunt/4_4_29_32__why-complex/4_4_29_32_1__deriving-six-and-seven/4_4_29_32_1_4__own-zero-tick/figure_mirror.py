"""Round 40: adding the mirror. Left: three generations' turns (arrows show each turn's sense) before and after a
mirror of the tetrahedron: the mirror reverses all three at once, so a table of one sense stays one sense. Middle:
motions that keep each kind of table: round 39's 30-degree tables are kept by 3 turns (the cycle), round 35's
15-degree tables only by doing nothing, and no motion with a mirror keeps either. Right: mirroring a single
generation of a 30-degree table: two thirds of the time it gives a 15-degree table, otherwise two generations land
on one axis; this is the step nothing in the theory makes."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))
ax = axes[0]; ax.set_aspect("equal"); ax.axis("off")
cols = ["#4a7bd0", "#2a7a2a", "#d08a2a"]
for side, (x0, senses, lab) in enumerate([(-1.4, (1, 1, 1), "a 30° table"), (1.4, (-1, -1, -1), "after a mirror")]):
    for g in range(3):
        y = 1 - g
        ax.add_patch(plt.Circle((x0, y), 0.28, fill=False, color=cols[g], lw=2))
        s = senses[g]
        ax.annotate("", xy=(x0 + 0.28 * s * 0.0 + 0.2 * s, y + 0.2), xytext=(x0 - 0.2 * s, y + 0.2),
                    arrowprops=dict(arrowstyle="->", color=cols[g], lw=2))
        ax.text(x0 + 0.45 * (1 if side else -1), y, "gen %d" % (g + 1), ha="left" if side else "right", va="center", fontsize=9)
    ax.text(x0, 1.55, lab, ha="center", fontsize=10)
ax.annotate("", xy=(0.7, 0), xytext=(-0.7, 0), arrowprops=dict(arrowstyle="->", lw=2, color="#555"))
ax.text(0, 0.15, "mirror", ha="center", fontsize=9)
ax.set_xlim(-2.6, 2.6); ax.set_ylim(-1.6, 1.9)
ax.set_title("A mirror reverses every generation's turn at once", fontsize=10)

ax = axes[1]
x = np.arange(2)
ax.bar(x - 0.2, [3, 1], 0.4, color="#888", label="turns that keep it (doing nothing counts)")
ax.bar(x + 0.2, [0, 0], 0.4, color="#c0392b", label="motions with a mirror that keep it")
for xi, v in zip(x - 0.2, [3, 1]):
    ax.text(xi, v + 0.06, str(v), ha="center")
for xi in x + 0.2:
    ax.text(xi, 0.06, "0", ha="center", color="#c0392b")
ax.set_xticks(x); ax.set_xticklabels(["30° tables (round 39)", "15° tables (round 35)"], fontsize=9)
ax.set_ylim(0, 3.8); ax.legend(fontsize=8)
ax.set_title("No mirror keeps either kind; the 15° kind\nis kept only by doing nothing", fontsize=10)

ax = axes[2]
ax.bar([0, 1], [96, 48], color=["#2a7a2a", "#bbb"])
for xi, v in zip([0, 1], [96, 48]):
    ax.text(xi, v + 2, str(v), ha="center")
ax.set_xticks([0, 1]); ax.set_xticklabels(["gives a 15° table", "two generations\non one axis"], fontsize=9)
ax.set_ylabel("of 144 ways to mirror one generation")
ax.set_title("Mirroring one generation alone reaches 15°,\nbut that one-alone step is chosen", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "mirror.png")
