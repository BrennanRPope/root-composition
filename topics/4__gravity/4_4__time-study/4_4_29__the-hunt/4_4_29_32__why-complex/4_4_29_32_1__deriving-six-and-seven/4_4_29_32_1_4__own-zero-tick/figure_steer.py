"""Figure for 4.4.29.32.1.4 round 6: steering built on two cells (Lean: OwnZeroTick, section I).

One shared record of two cells, [[1, 0], [0, 1]]. Reading the far cell in the flat frame leaves this cell holding
(1, 0) or (0, 1); reading it in the turned frame leaves (1, 1) or (1, -1). Both collections have the same mix here (a
circle: every direction weighs the same), so nothing local tells them apart. The displacement, read as the expected
value of D = c I + sigma_x, is {c, c} for the flat pair and {c + 1, c - 1} for the turned pair: at c = 1, {1, 1}
against {2, 0}, the two collections of round 5. Saved as a 256-colour palette PNG. Run: python3 figure_steer.py
"""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
FLAT, TURNED = "#f6b26b", "#7fb3d5"
fig, axes = plt.subplots(1, 3, figsize=(13, 4.4))
circle = [(math.cos(t / 50 * 2 * math.pi), math.sin(t / 50 * 2 * math.pi)) for t in range(51)]
for ax, vecs, col, title in ((axes[0], [(1, 0), (0, 1)], FLAT, "far cell read flat:\nthis cell holds (1, 0) or (0, 1)"),
                             (axes[1], [(1, 1), (1, -1)], TURNED, "far cell read turned:\nthis cell holds (1, 1) or (1, −1)")):
    ax.plot([1.0 * x for x, _ in circle], [1.0 * y for _, y in circle], color="0.6", ls="--", lw=1)
    for x, y in vecs:
        n = math.hypot(x, y)
        ax.annotate("", xy=(x / n, y / n), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=col, lw=2.5))
        ax.text(1.18 * x / n, 1.18 * y / n, f"({x}, {y})", ha="center", va="center", fontsize=10)
    ax.text(0, -1.45, "mix here: the same circle", ha="center", fontsize=9, color="0.35")
    ax.set_xlim(-1.6, 1.6); ax.set_ylim(-1.6, 1.6); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=10)
ax = axes[2]
c = 1
for y0, vals, col, name in ((1.0, [c, c], FLAT, "flat pair"), (0.0, [c + 1, c - 1], TURNED, "turned pair")):
    ax.plot([-0.5, 2.5], [y0, y0], color="0.8", lw=1)
    for k, v in enumerate(vals):
        ax.plot(v, y0 + (0.12 if (k and vals[0] == vals[1]) else 0), "o", ms=13, color=col, mec="black")
    ax.text(-0.45, y0 + 0.28, f"{name}: {{{', '.join(str(v) for v in sorted(vals, reverse=True))}}}", fontsize=10)
ax.set_xticks([0, 1, 2]); ax.set_yticks([]); ax.set_ylim(-0.5, 1.6); ax.set_xlim(-0.5, 2.5)
ax.set_xlabel("displacement read here (rest value c = 1)")
ax.set_title("the same mix, two collections:\na nonlinear pull would show which frame was read", fontsize=10)
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "steering_two_cells.png"), dpi=110)
print("wrote figures/steering_two_cells.png")
