"""Round 33: triality. Left: the three slots of Re((xy)z) are passed round in a circle with nothing changed, so each
slot carries the same singlet-and-triplet layout and colour can't tell them apart: three copies. Middle: the exact
counts: 28 turns of the three slots, 14 left alone by cycling (the octonions' own), 8 keeping e7 (colour); 18 maps on
the three triplets that colour leaves alone, 6 that cycling leaves alone too, 3 of them mass maps. Right: a mass map
of that kind has three numbers, and its masses sit on a circle of radius r about 1 at three points a third of a turn
apart, turned by a phase: Koide's form. The leptons' square roots sit at r = sqrt 2 and 12.73 degrees, but every r and
phase is allowed."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))


fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
ax.set_aspect("equal"); ax.axis("off")
cols = ["#4a7bd0", "#2a7a2a", "#d08a2a"]
pos = [np.array([np.cos(t), np.sin(t)]) * 1.3 for t in np.pi / 2 + np.arange(3) * 2 * np.pi / 3]
for s, p in enumerate(pos):
    ax.add_patch(plt.Circle(p, 0.55, color=cols[s], alpha=0.25))
    ax.text(*(p + [0, 0.18]), "slot %s" % "xyz"[s], ha="center", fontsize=10, weight="bold")
    ax.text(*(p - [0, 0.15]), "1 + 1 + 3 + 3\u0305", ha="center", fontsize=9)
for s in range(3):
    a, b = pos[s], pos[(s + 1) % 3]
    ax.annotate("", xy=a + (b - a) * 0.72, xytext=a + (b - a) * 0.28,
                arrowprops=dict(arrowstyle="->", lw=1.5, color="#555", connectionstyle="arc3,rad=0.3"))
ax.text(0, 0, "Re((xy)z)", ha="center", va="center", fontsize=10)
ax.set_xlim(-2.2, 2.2); ax.set_ylim(-2.0, 2.2)
ax.set_title("Cycling the three slots changes nothing:\nthree copies colour can't tell apart", fontsize=10)

ax = axes[1]
lines = open(here / "triality_output.txt").read().splitlines()
nums = [int(l.rsplit(":", 1)[1]) for l in lines[1:4] + lines[4:7]]
names = ["turns of\n3 slots", "left alone\nby cycling", "keeping e7\n(colour)", "maps colour\nleaves", "and cycling\nleaves", "mass\nmaps"]
ax.bar(range(6), nums, color=["#555", "#888", "#c0392b", "#d08a2a", "#d08a2a", "#2a7a2a"])
for x, v in enumerate(nums):
    ax.text(x, v + 0.4, str(v), ha="center", fontsize=10)
ax.set_xticks(range(6)); ax.set_xticklabels(names, fontsize=8)
ax.axvline(2.5, color="k", lw=0.5, ls=":")
ax.set_title("Exact counts: colour's 8 again, and three\nfree numbers for the three generations' masses", fontsize=10)

ax = axes[2]
th = np.linspace(0, 2 * np.pi, 200)
for r, c in ((0.6, "#bbbbbb"), (1.0, "#bbbbbb"), (np.sqrt(2), "#c0392b"), (1.8, "#bbbbbb")):
    ax.plot(1 + r * np.cos(th), r * np.sin(th), color=c, lw=1.2 if c == "#c0392b" else 0.7)
d = np.radians(12.733)
k = np.arange(3)
px, py = 1 + np.sqrt(2) * np.cos(d + 2 * np.pi * k / 3), np.sqrt(2) * np.sin(d + 2 * np.pi * k / 3)
ax.scatter(px, py, color="#c0392b", zorder=3)
ax.axvline(0, color="k", lw=0.5)
ax.plot(1, 0, "k+")
ax.set_aspect("equal")
ax.set_xlabel("square root of mass, over the mean (the horizontal reading)")
ax.set_title("Koide's form: three points a third of a turn apart;\nleptons at r = \u221a2, 12.73\u00b0, but any r, any turn fits", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "triality.png")
