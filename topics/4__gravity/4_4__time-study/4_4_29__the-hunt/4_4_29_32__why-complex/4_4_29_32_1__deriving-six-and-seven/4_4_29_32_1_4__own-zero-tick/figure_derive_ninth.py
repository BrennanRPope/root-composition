"""Round 49: deriving the ninth. Left: the nine points (a, b) of the 3 x 3 torus, the parts Z^a X^b; the clock steps
right, the shift up, wrapping round; from any point one combination of steps reaches any other, so a share they keep is
the same at every point. Middle: one radian per tick shared among the nine points; a hop takes two shares (the two
orders of a meeting), 2/9 of a radian. Right: the other ways of sharing the theory offers, with the hop's angle
against the leptons' band; only the nine points land in it."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 3, figsize=(16, 4.8))
ax = axs[0]
for a in range(3):
    for b in range(3):
        ax.plot(a, b, "o", color="#2a6ab0", ms=16)
        lab = ("" if a == 0 else ("Z" if a == 1 else "Z²")) + ("" if b == 0 else ("X" if b == 1 else "X²"))
        ax.text(a, b - 0.3, lab or "1", ha="center", fontsize=8)
for a in range(3):
    for b in range(3):
        ax.annotate("", xy=(a + 0.75, b), xytext=(a + 0.2, b), arrowprops=dict(arrowstyle="->", color="#d07a10", lw=1))
        ax.annotate("", xy=(a, b + 0.75), xytext=(a, b + 0.2), arrowprops=dict(arrowstyle="->", color="#2a9a5a", lw=1))
ax.text(1, -0.85, "orange: a clock step   green: a shift step\n(steps off the edge wrap round)", ha="center", fontsize=8)
ax.set_xlim(-0.6, 3.0); ax.set_ylim(-1.1, 2.9); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("the nine parts as points of a 3×3 torus:\nevery point reached from every other once", fontsize=10)

ax = axs[1]
for k in range(9):
    a0, a1 = k / 9, (k + 1) / 9
    t = np.linspace(a0, a1, 20)
    col = "#2a7a2a" if k < 2 else "#c9b8e8"
    ax.fill(np.r_[0, np.cos(t)], np.r_[0, np.sin(t)], color=col, ec="white", lw=1)
ax.plot(np.cos(np.linspace(0, 2 * np.pi, 200)), np.sin(np.linspace(0, 2 * np.pi, 200)), color="#ddd")
ax.text(0.35, -0.35, "green: the hop,\n2 shares = 2/9 rad", color="#2a7a2a", fontsize=9)
ax.text(0.15, 0.95, "one radian per tick,\nnine equal shares", color="#7a4ab0", fontsize=9)
ax.set_xlim(-1.1, 1.3); ax.set_ylim(-1.1, 1.3); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("one radian shared among the nine points;\na hop is a meeting's two orders", fontsize=10)

ax = axs[2]
ways = [("9 points", 9), ("8 directions", 8), ("27 group", 27), ("3 generations", 3), ("6 hexagon", 6), ("12 lines", 12), ("24 turns", 24)]
y = np.arange(len(ways))
vals = [math.degrees(2 / n) for _, n in ways]
cols = ["#2a7a2a" if abs(v - 12.7328) < 0.001 else "#7a4ab0" for v in vals]
ax.barh(y, vals, color=cols)
ax.axvline(12.7328, color="#2a7a2a", lw=1.2, label="leptons' phase 12.73°")
for yy, v in zip(y, vals):
    ax.text(v + 0.5, yy, "%.2f°" % v, va="center", fontsize=8)
ax.set_yticks(y); ax.set_yticklabels([w for w, _ in ways]); ax.set_xlim(0, 45); ax.invert_yaxis()
ax.set_xlabel("hop angle with two shares (degrees)"); ax.legend(fontsize=8, loc="lower right")
ax.set_title("sharing one radian other ways:\nonly the nine points fit", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "derive_ninth.png")
