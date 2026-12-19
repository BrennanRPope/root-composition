"""Round 19: three space directions. Left: the checkerboard in three directions, each cell's six neighbours holding the
other value. Middle: the floor's edge for the pull's strength n per link, 0 <= d*n <= 1, for d = 1, 2, 3; whole-number
strengths (dots) pass only on a line. Right: the mass window in three directions, 0 <= m and 12p + m <= 4q^2, drawn for
n = p/q^2 and the kind spring m/q^2: at the edge n = 1/3 no mass fits, below it there is room."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig = plt.figure(figsize=(14, 4.4))
ax = fig.add_subplot(1, 3, 1, projection="3d")
pts = [(i, j, k) for i in range(3) for j in range(3) for k in range(3)]
for (i, j, k) in pts:
    ax.scatter(i, j, k, color="#d07a2a" if (i + j + k) % 2 else "#4a7bd0", s=60)
c = (1, 1, 1)
for dx, dy, dz in [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]:
    ax.plot([1, 1 + dx], [1, 1 + dy], [1, 1 + dz], color="#555555", lw=1.5)
ax.set_title("Six neighbours, each holding the other value", fontsize=10)
ax.set_axis_off()

ax = fig.add_subplot(1, 3, 2)
for d, col in [(1, "#2a7a2a"), (2, "#d07a2a"), (3, "#c0392b")]:
    ax.plot([0, 1 / d], [d, d], color=col, lw=6, solid_capstyle="butt")
    ax.plot([0], [d], "o", color="#2a7a2a", ms=8)
    ax.plot([1], [d], "o", color="#2a7a2a" if d == 1 else "#c0392b", ms=8)
    ax.text(1 / d + 0.03, d + 0.12, f"edge n = 1/{d}" if d > 1 else "edge n = 1", fontsize=8, color=col)
ax.set_yticks([1, 2, 3]); ax.set_yticklabels(["a line (1)", "a plane (2)", "space (3)"])
ax.set_xlabel("pull strength n per link"); ax.set_xlim(-0.05, 1.3); ax.set_ylim(0.5, 3.6)
ax.set_title("The floor's range: n = 1 passes only on a line", fontsize=10)

ax = fig.add_subplot(1, 3, 3)
n = np.linspace(0, 1 / 3, 200)
ax.fill_between(n, 0, 4 - 12 * n, color="#d8ecd8")
ax.plot([1 / 4], [1], "o", color="#2a7a2a")
ax.text(1 / 4 + 0.01, 1.1, "n = 1/4, spring 1:\npasses", fontsize=8, color="#2a7a2a")
ax.plot([1 / 3], [0], "o", color="#c0392b")
ax.text(1 / 3 - 0.01, 0.25, "edge n = 1/3:\nno mass", fontsize=8, color="#c0392b", ha="right")
ax.set_xlabel("pull strength n per link (three directions)"); ax.set_ylabel("kind spring, the mass")
ax.set_title("Below the edge, room for a mass", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "three_dims.png")
