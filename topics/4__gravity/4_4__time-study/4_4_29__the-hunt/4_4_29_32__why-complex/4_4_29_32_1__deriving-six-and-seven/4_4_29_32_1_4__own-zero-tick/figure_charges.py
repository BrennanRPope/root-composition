"""Round 57: deriving the charges. Four columns by how many of the three colour slots are filled (0 to 3). Each
filling is drawn as a triangle of three slots, filled dots dark; the shift turns the triangle, so the empty and full
triangles stay the same (colourless) and the others come round in threes (three colours). Under each column, the
charge, a third per filled slot, and the known particle with that charge."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math
from itertools import product

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, ax = plt.subplots(figsize=(12, 5.6))
corners = [(math.cos(math.pi / 2 + 2 * math.pi * k / 3), math.sin(math.pi / 2 + 2 * math.pi * k / 3)) for k in range(3)]
labels = {0: ("0", "neutrino", "colourless"), 1: ("−1/3", "down-type quark", "three colours"),
          2: ("−2/3", "anti-up-type quark\n(up-type quark: +2/3)", "three colours"), 3: ("−1", "electron", "colourless")}
for j in range(4):
    group = [f for f in product((0, 1), repeat=3) if sum(f) == j]
    cx = 3.2 * j
    for r, f in enumerate(group):
        cy = 4.6 - 2.1 * r if len(group) == 3 else 2.5
        pts = [(cx + 0.55 * x, cy + 0.55 * y) for x, y in corners]
        ax.add_patch(plt.Polygon(pts, closed=True, fill=False, color="#bbb"))
        for (x, y), filled in zip(pts, f):
            ax.add_patch(plt.Circle((x, y), 0.17, color="#2a6ab0" if filled else "white", ec="#2a6ab0", lw=1.5))
    q, name, col = labels[j]
    ax.text(cx, -0.6, "%d filled" % j, ha="center", fontsize=11)
    ax.text(cx, -1.2, "charge %s" % q, ha="center", fontsize=12, color="#2a7a2a")
    ax.text(cx, -2.0, name, ha="center", va="top", fontsize=10)
    ax.text(cx, -2.95, col, ha="center", va="top", fontsize=9, color="#777")
ax.set_xlim(-1.4, 11.0); ax.set_ylim(-3.4, 5.6); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("three colour slots: charge a third per filled slot; the shift leaves only empty and full alone", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "charges.png")
