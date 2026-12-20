"""Round 39: generations related by a whole turn. Left: a tetrahedron seen down one vertex axis; the cycle, a
third-turn about that vertex, carries each of the other three vertices to the next, so generations related by it
carry turns about three different axes with nothing chosen. Middle: what the 192 choices (8 cycles, 24 starting
turns) give: generations that are not distinct, three equal masses (half-turns), or the kind with a negative level;
never round 35's 15 degree kind. Right: Koide's circle of radius root 2 with the cycle's tables (30 degrees), round
35's mixed tables (15 degrees) and the leptons (12.73 degrees)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))
ax = axes[0]
ax.set_aspect("equal"); ax.axis("off")
pts = [np.array([math.cos(t), math.sin(t)]) for t in np.pi / 2 + np.arange(3) * 2 * np.pi / 3]
for i in range(3):
    ax.plot(*zip(pts[i], pts[(i + 1) % 3]), color="#999")
    ax.plot(*zip((0, 0), pts[i]), color="#bbb", ls=":")
    ax.add_patch(plt.Circle(pts[i], 0.17, color=["#4a7bd0", "#2a7a2a", "#d08a2a"][i]))
    ax.text(*(pts[i] * 1.35), "generation %d" % (i + 1), ha="center", va="center", fontsize=9)
    a, b = pts[i] * 0.75, pts[(i + 1) % 3] * 0.75
    ax.annotate("", xy=b * 0.9 + a * 0.1, xytext=a * 0.9 + b * 0.1,
                arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.4, connectionstyle="arc3,rad=0.3"))
ax.add_patch(plt.Circle((0, 0), 0.12, color="#c0392b"))
ax.text(0, -0.3, "cycle's axis", ha="center", fontsize=8, color="#c0392b")
ax.set_xlim(-1.7, 1.7); ax.set_ylim(-1.3, 1.7)
ax.set_title("A third-turn about one vertex cycles\nthe other three: three axes, nothing chosen", fontsize=10)

ax = axes[1]
labels = ["not distinct", "three equal\nmasses", "negative-level\nkind (30°)", "15° kind"]
vals = [48, 48, 96, 0]
ax.bar(range(4), vals, color=["#bbb", "#888", "#c0392b", "#2a7a2a"])
for x, v in enumerate(vals):
    ax.text(x, v + 1.5, str(v), ha="center")
ax.set_xticks(range(4)); ax.set_xticklabels(labels, fontsize=8)
ax.set_ylabel("choices of cycle and starting turn (of 192)")
ax.set_title("The cycle never gives round 35's 15° kind", fontsize=10)

ax = axes[2]
th = np.linspace(0, 2 * np.pi, 200); r = math.sqrt(2)
ax.plot(1 + r * np.cos(th), r * np.sin(th), color="#bbb")
k = np.arange(3)
for d, col, mk, lab in ((30, "#c0392b", "s", "cycle's tables, 30°: one level negative"),
                        (15, "#2a7a2a", "x", "round 35's mixed tables, 15°"),
                        (12.733, "k", "o", "leptons, 12.73°")):
    ax.scatter(1 + r * np.cos(np.radians(d) + 2 * np.pi * k / 3), r * np.sin(np.radians(d) + 2 * np.pi * k / 3),
               color=col, marker=mk, s=40, zorder=3, label=lab)
ax.axvline(0, color="k", lw=0.5); ax.plot(1, 0, "k+")
ax.set_aspect("equal"); ax.set_ylim(-1.6, 2.4); ax.legend(fontsize=8, loc="upper center")
ax.set_xlabel("square root of mass, over the mean")
ax.set_title("Koide's circle: the derived tables sit at 30°", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "turns_cycle.png")
