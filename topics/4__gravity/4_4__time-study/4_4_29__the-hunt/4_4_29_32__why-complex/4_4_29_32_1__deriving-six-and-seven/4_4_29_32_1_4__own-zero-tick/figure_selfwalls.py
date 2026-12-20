"""Round 25: can walls hold themselves? Left: the only profiles the tick lets rest are straight ramps; a wall (a step
between two flat stretches) can't rest, and under the tick it splits and runs. Middle: a box's size from a balance of
contents and walls: total c/s + sigma*a*s^2 for three wall costs sigma; its least value sits near one cell unless sigma
is made tiny by hand, and on a line (dashed) there is no least value at all. Right: what a self-holding wall would
need: a term that repeats every quarter turn. On whole quarter-turn counts it is flat (dots); only with finer turn
grains does it have wells, and a kink between two wells is the standard held wall."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
i = np.arange(-10, 11)
ax.plot(i, 0.15 * i, "o-", ms=3, color="#2a7a2a", label="a ramp: rests")
ax.plot(i, np.where(i < 0, 0, 1), "o-", ms=3, color="#c0392b", label="a wall at tick 0")
x = np.where(i < 0, 0, 1).astype(float); xb = x.copy()
for _ in range(5):
    xn = np.zeros_like(x); xn[1:-1] = x[2:] + x[:-2] - xb[1:-1]; xn[0] = 0; xn[-1] = 1
    xb, x = x, xn
ax.plot(i, x, "o--", ms=3, color="#e08a7a", label="the same wall at tick 5")
ax.set_xlabel("cell"); ax.set_ylabel("turn (quarter turns)")
ax.legend(fontsize=8)
ax.set_title("Only ramps rest; a wall runs", fontsize=10)

ax = axes[1]
c, a = 0.56, 2.8
s = np.linspace(0.2, 60, 600)
for sigma, col in [(1.0, "#c0392b"), (1e-3, "#8e44ad"), (1e-5, "#4a7bd0")]:
    ax.loglog(s, c / s + sigma * a * s ** 2, color=col, label=f"wall cost {sigma:g} per cell")
ax.loglog(s, c / s + 2 * 1e-3, "--", color="#888888", label="on a line (cost 1e-3): no least value")
ax.set_xlabel("size (cells)"); ax.set_ylabel("total rest rate (turns per tick)")
ax.legend(fontsize=7)
ax.set_title("A balance picks a size only from a chosen cost", fontsize=10)

ax = axes[2]
th = np.linspace(-0.5, 2.5, 400)
ax.plot(th, 1 - np.cos(2 * np.pi * th), color="#4a7bd0", label="a term repeating every quarter turn")
ax.plot([0, 1, 2], [0, 0, 0], "o", ms=9, color="#c0392b", label="on whole counts: all equal")
ax.set_xlabel("turn (quarter turns)"); ax.set_ylabel("cost")
ax.legend(fontsize=8, loc="upper center")
ax.set_ylim(-0.2, 2.6)
ax.set_title("A held wall needs finer turns and a new strength", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "self_walls.png")
