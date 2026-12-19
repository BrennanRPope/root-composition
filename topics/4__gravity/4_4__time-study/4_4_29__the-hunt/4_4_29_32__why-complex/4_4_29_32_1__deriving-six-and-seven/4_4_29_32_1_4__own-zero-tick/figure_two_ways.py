"""Round 18: two ways to make room for a mass. Left: the turn at the corner on the checkerboard: with no turn a part
runs straight at one cell per tick (light); with a turn it sometimes reverses, so on average it drifts slower, and the
uniform part turns in place. Middle: frequency against wavenumber for the corner turn, cos w = cos t * cos k: no turn
(massless), the 3-4-5 turn (a mass, light still one cell per tick at the edges), a quarter turn (frozen). Right: the
finer tick, q = 2: a mass needs the light speed below one cell per tick; with light at one cell per tick the mass is
zero for every q."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
for x0, col, lab in [(0, "#888888", "no turn: straight, one cell per tick")]:
    ax.plot([x0, x0 + 8], [0, 8], color=col, lw=2, label=lab)
path = [(0, 0)]
x, d = 0, 1
turns = [3, 5, 6]
for t in range(1, 9):
    if t in turns:
        d = -d
    x += d
    path.append((x, t))
px, py = zip(*path)
ax.plot(np.array(px) + 2, py, color="#2a7a2a", lw=2, marker="o", ms=3, label="a turn at the corner: some steps reverse")
ax.set_xlabel("cell"); ax.set_ylabel("tick"); ax.legend(fontsize=7, loc="upper left")
ax.set_title("The two parts, and a turn at the corner", fontsize=10)

ax = axes[1]
k = np.linspace(-np.pi, np.pi, 400)
for ct, col, lab in [(1.0, "#888888", "no turn: no mass"), (3 / 5, "#2a7a2a", "3-4-5 turn: a mass"),
                     (0.0, "#c0392b", "quarter turn: frozen")]:
    w = np.arccos(np.clip(ct * np.cos(k), -1, 1))
    ax.plot(k, w, color=col, label=lab)
ax.set_xlabel("wavenumber"); ax.set_ylabel("frequency per tick")
ax.legend(fontsize=7, loc="lower center")
ax.set_title("Corner turn: a gap with light kept at 1", fontsize=10)

ax = axes[2]
q2 = 4
speed2 = np.linspace(0, 1, 200)  # p / q^2, light speed squared in cells per tick
mmax = 4 * q2 * (1 - speed2)
ax.fill_between(speed2, 0, mmax / q2, color="#d8ecd8")
ax.plot([1], [0], "o", color="#c0392b")
ax.text(0.98, 0.3, "light at 1 cell/tick:\nmass 0", ha="right", fontsize=8, color="#c0392b")
ax.text(0.05, 2.0, "room for a mass", color="#2a7a2a")
ax.set_xlabel("light speed squared (cells per tick), tick 2x finer"); ax.set_ylabel("largest mass spring m / q^2")
ax.set_title("Finer tick: a mass costs light speed", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "two_ways.png")
