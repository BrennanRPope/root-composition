"""The picture of 4.1.7.7: a patch of grid at three moments. The points stay, and a bump passes over them."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 4, "tools"))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import exp, hypot

INK, BLUE, LINK = "#1f2430", "#2a78d6", "#c9d1da"
QUIET, BUMP = (.55, .61, .68), (.92, .41, .20)
ROW = 3 ** .5 / 2
points = [(x + .5 * (y % 2), y * ROW) for y in range(4) for x in range(9)]
followed = points[2 * 9 + 4]

fig, moments = plt.subplots(3, 1, figsize=(6, 6.9))
for ax, middle, name in zip(moments, (1.3, 4.5, 7.4), ("first", "then", "later")):
    for i, p in enumerate(points):
        for q in points[i + 1:]:
            if abs(hypot(p[0] - q[0], p[1] - q[1]) - 1) < .01:
                ax.plot((p[0], q[0]), (p[1], q[1]), color=LINK, lw=1.4, zorder=1)
    for x, y in points:
        near = exp(-(x - middle) ** 2 - (y - 1.35) ** 2)
        ax.scatter(x, y, s=120 + 330 * near, color=[a * (1 - near) + b * near for a, b in zip(QUIET, BUMP)], zorder=2)
    ax.scatter(*followed, s=760, facecolors="none", edgecolors=BLUE, linewidths=2.6, zorder=3)
    ax.text(-.75, 1.3, name, fontsize=17, ha="right", va="center", color=INK)
    ax.set_xlim(-2.1, 9), ax.set_ylim(-.5, 3.1), ax.set_aspect("equal"), ax.axis("off")
fig.suptitle("The points stay. The particle passes.", fontsize=20, y=.985, color=INK)
fig.text(.5, .02, "orange: the particle     blue ring: one and the same point", ha="center", fontsize=14, color=INK)
fig.subplots_adjust(left=.01, right=.99, top=.93, bottom=.06, hspace=.02)
save_small(fig, os.path.join(HERE, "figures", "ps1_points_stay.png"), dpi=120)
