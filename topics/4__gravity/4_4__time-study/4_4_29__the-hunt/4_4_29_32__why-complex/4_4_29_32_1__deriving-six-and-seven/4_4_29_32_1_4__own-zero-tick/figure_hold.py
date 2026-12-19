"""Round 17: what could hold a pair at rest. Left: a spring to a fixed place (breaks the frame's own zero) against a
spring between two kinds at one place (keeps it, since own zero moves both alike). Middle: the window the floor
leaves for the pull's strength n and the kind spring mu (0 <= mu <= 2, 0 <= 2n + mu <= 2): on whole numbers with
n = 1 only mu = 0 fits; a fraction n below 1 opens room. Right: frequency against wavenumber of the relative motion:
mu = 0 (no mass, frequency 0 at rest) and n = 1/2, mu = 1/2 (a gap: a clock in place at rest)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
def spring(ax, x0, y0, x1, y1, col):
    t = np.linspace(0, 1, 60)
    xs = x0 + (x1 - x0) * t
    ys = y0 + (y1 - y0) * t
    nx, ny = -(y1 - y0), (x1 - x0)
    L = np.hypot(nx, ny)
    w = 0.08 * np.sin(t * 2 * np.pi * 6)
    ax.plot(xs + w * nx / L, ys + w * ny / L, color=col, lw=1.5)
ax.plot([0.1, 0.9], [0.1, 0.1], color="#555555", lw=4)
ax.text(0.5, 0.0, "a fixed place", ha="center", fontsize=8)
spring(ax, 0.5, 0.12, 0.5, 0.55, "#c0392b")
ax.plot(0.5, 0.6, "o", ms=14, color="#4a7bd0")
ax.text(0.5, 0.72, "spring to a fixed place:\nmoving the zero stretches it,\nso own zero breaks", ha="center", fontsize=8, color="#c0392b")
ax.plot(1.4, 0.35, "o", ms=14, color="#4a7bd0"); ax.plot(1.4, 0.75, "o", ms=14, color="#d07a2a")
spring(ax, 1.4, 0.4, 1.4, 0.7, "#2a7a2a")
ax.text(1.4, 0.05, "spring between two kinds\nat one place: moving the zero\nmoves both, own zero kept", ha="center", fontsize=8, color="#2a7a2a")
ax.set_xlim(-0.1, 1.9); ax.set_ylim(-0.15, 1.0); ax.axis("off")
ax.set_title("What may hold a value in place", fontsize=10)

ax = axes[1]
n = np.linspace(0, 1.0, 300)
ax.fill_between(n, np.maximum(0, -2 * n), np.minimum(2, 2 - 2 * n), where=np.minimum(2, 2 - 2 * n) >= np.maximum(0, -2 * n),
                color="#d8ecd8")
for nn in range(0, 2):
    for mm in range(0, 3):
        ok = 0 <= mm <= 2 and 0 <= 2 * nn + mm <= 2
        ax.plot(nn, mm, "o", color="#2a7a2a" if ok else "#c0392b", ms=7)
ax.axvline(1, color="#4a7bd0", ls="--", lw=1); ax.set_xlim(-0.05, 1.1)
ax.text(0.97, 1.4, "n = 1 (round 16):\nonly mu = 0", fontsize=8, color="#4a7bd0", ha="right")
ax.text(0.05, 1.6, "floor holds", color="#2a7a2a")
ax.set_xlabel("pull strength n along the line"); ax.set_ylabel("spring mu between kinds")
ax.set_title("The floor's window: light uses it all at n = 1", fontsize=10)

ax = axes[2]
k = np.linspace(-np.pi, np.pi, 400)
for nn, mu, col, lab in [(1, 0, "#888888", "n = 1, mu = 0: no mass"), (0.5, 0.5, "#2a7a2a", "n = 1/2, mu = 1/2: a gap")]:
    c = 2 - nn * (2 - 2 * np.cos(k)) - 2 * mu
    w = np.arccos(np.clip(c / 2, -1, 1))
    ax.plot(k, w, color=col, label=lab)
ax.set_xlabel("wavenumber"); ax.set_ylabel("frequency per tick")
ax.legend(fontsize=8, loc="lower center")
ax.set_title("A gap at rest is a clock in place: a mass", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "hold_at_rest.png")
