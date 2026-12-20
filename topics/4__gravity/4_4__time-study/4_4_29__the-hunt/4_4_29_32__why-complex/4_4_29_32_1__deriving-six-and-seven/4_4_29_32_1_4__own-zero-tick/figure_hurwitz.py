"""Round 21: the corner turn in three directions. Left: the turns that whole numbers allow: on two parts (Gaussian
integers) none, a quarter and a half; on four parts (Hurwitz quaternions) also a sixth and a third of a turn. Middle:
the clock at rest: the real part of the turn after t ticks, period four for a quarter turn and period six for the
Hurwitz unit. Right: frequency against wavenumber for a two-part walk with these turn sizes, cos w = cos t * cos k:
no turn is massless, a quarter turn is flat (frozen), a sixth of a turn has a gap and still moves."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
t = np.linspace(0, 2 * np.pi, 300)
ax.plot(np.cos(t), np.sin(t), color="#bbbbbb")
for ang in [0, 90, 180, 270]:
    a = np.radians(ang)
    ax.plot(np.cos(a), np.sin(a), "o", ms=12, color="#4a7bd0", zorder=3)
for ang in [60, 120, 240, 300]:
    a = np.radians(ang)
    ax.plot(np.cos(a), np.sin(a), "o", ms=10, color="#2a7a2a", zorder=3)
ax.text(0, -1.45, "blue: two parts (none, quarter, half)\ngreen: four parts add a sixth and a third", ha="center", fontsize=8)
ax.set_aspect("equal"); ax.set_xlim(-1.5, 1.5); ax.set_ylim(-1.7, 1.4); ax.axis("off")
ax.set_title("Turns that whole numbers allow", fontsize=10)

ax = axes[1]
ticks = np.arange(0, 13)
ax.plot(ticks, np.cos(ticks * np.pi / 2), "o-", color="#4a7bd0", label="quarter turn: period 4")
ax.plot(ticks, np.cos(ticks * np.pi / 3), "o-", color="#2a7a2a", label="Hurwitz unit: period 6")
ax.set_xlabel("tick"); ax.set_ylabel("real part of the turn")
ax.legend(fontsize=8, loc="lower left")
ax.set_title("A clock at rest", fontsize=10)

ax = axes[2]
k = np.linspace(-np.pi, np.pi, 400)
for ct, col, lab in [(1.0, "#888888", "no turn: no mass"), (0.5, "#2a7a2a", "a sixth of a turn: a gap, moves"),
                     (0.0, "#c0392b", "a quarter turn: frozen")]:
    w = np.arccos(np.clip(ct * np.cos(k), -1, 1))
    ax.plot(k, w, color=col, label=lab)
ax.set_xlabel("wavenumber"); ax.set_ylabel("frequency per tick")
ax.legend(fontsize=7, loc="lower center")
ax.set_title("A sixth of a turn: a mass that still moves", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "hurwitz_turn.png")
