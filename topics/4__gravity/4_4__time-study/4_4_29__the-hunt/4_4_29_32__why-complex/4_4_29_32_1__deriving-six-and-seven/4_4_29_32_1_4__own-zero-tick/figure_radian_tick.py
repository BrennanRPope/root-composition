"""Round 50 (rests on proposed axiom 8, withdrawn): the radian tick. Left: one radian is the turn whose arc along the circle equals the radius;
the proposed axiom says one tick turns a whole cell's clock hand by that much. Middle: the same turn as the operation
compounded: n meetings of size i/n (a quarter-turn's direction, a 1/n step) land on (1 + i/n)^n, which closes in on
the one-radian point as n grows (n = 1, 2, 3, 6, 12, 48). Right: what follows with the rounds before it: the radian
shared among the nine points of the nine-part numbers, a hop taking two shares, the leptons' phase 2/9 of a radian."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 3, figsize=(16, 5))
ax = axs[0]
t = np.linspace(0, 2 * np.pi, 300)
ax.plot(np.cos(t), np.sin(t), color="#ccc")
ax.plot([0, 1], [0, 0], color="#2a6ab0", lw=2)
ax.text(0.5, -0.1, "radius 1", ha="center", color="#2a6ab0", fontsize=9)
arc = np.linspace(0, 1, 60)
ax.plot(np.cos(arc), np.sin(arc), color="#d07a10", lw=4)
ax.text(1.05 * math.cos(0.5) + 0.05, 1.05 * math.sin(0.5), "arc 1", color="#d07a10", fontsize=9)
ax.annotate("", xy=(math.cos(1), math.sin(1)), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#2a7a2a", lw=2))
ax.text(0.12, 0.35, "one tick:\nthe hand turns\none radian", color="#2a7a2a", fontsize=9)
ax.set_xlim(-1.2, 1.4); ax.set_ylim(-1.2, 1.3); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("the proposed axiom: one tick turns a cell\nby the arc equal to its radius", fontsize=10)

ax = axs[1]
ax.plot(np.cos(t), np.sin(t), color="#ccc")
for n, col in ((1, "#bbb"), (2, "#999"), (3, "#7a4ab0"), (6, "#2a6ab0"), (12, "#2a9a5a"), (48, "#d07a10")):
    z = [1 + 0j]
    for _ in range(n):
        z.append(z[-1] * (1 + 1j / n))
    z = np.array(z)
    ax.plot(z.real, z.imag, "-o", color=col, ms=3, lw=1, label=f"n = {n}")
ax.plot(math.cos(1), math.sin(1), "*", color="#2a7a2a", ms=14, label="one radian")
ax.set_xlim(-0.2, 1.3); ax.set_ylim(-0.1, 1.5); ax.set_aspect("equal"); ax.legend(fontsize=7, loc="upper left")
ax.set_title("the same turn as the operation compounded:\nn meetings of i/n close in on one radian", fontsize=10)

ax = axs[2]
for k in range(9):
    tt = np.linspace(k / 9, (k + 1) / 9, 20)
    ax.fill(np.r_[0, np.cos(tt)], np.r_[0, np.sin(tt)], color="#2a7a2a" if k < 2 else "#c9b8e8", ec="white")
ax.plot(np.cos(t), np.sin(t), color="#ddd")
ax.text(-1.15, -1.25, "a tick: 1 radian (proposed axiom)\nnine equal shares (round 49, derived)\na hop: 2 shares, its two orders (round 37)\n→ phase 2/9 rad = 12.7324°\n   leptons: 12.7328 ± 0.0005°\n→ tau 1776.97 MeV (measured 1776.86 ± 0.12)", fontsize=8.5, va="top")
ax.set_xlim(-1.2, 1.2); ax.set_ylim(-2.4, 1.2); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("what it would give, with rounds 47 to 49", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "radian_tick.png")
