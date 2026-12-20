"""Round 23: what could hold the walls. Left: the whole-number corner turns at one cell. No turn and a half turn pass
a pulse on; a quarter turn sends it back: a mirror. Middle: a pulse between two quarter-turn cells N = 8 apart, cell
against tick (brightness is L^2 + R^2): it bounces between the walls and nothing reaches the cells outside. Right: the
box's rest rate, a flip every 2N ticks so one turn per 4N, against N, beside round 22's box with imposed walls."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small


def walk(turns, L, R, T):
    a = np.array([t[0] for t in turns], float); b = np.array([t[1] for t in turns], float)
    hist = [L ** 2 + R ** 2]
    for _ in range(T):
        nL = np.zeros_like(L); nR = np.zeros_like(R)
        nL[:-1] = a[1:] * L[1:] - b[1:] * R[1:]
        nR[1:] = b[:-1] * L[:-1] + a[:-1] * R[:-1]
        L, R = nL, nR
        hist.append(L ** 2 + R ** 2)
    return np.array(hist)

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
M = 13
for row, (turn, name) in enumerate([((1, 0), "no turn: passes"), ((-1, 0), "half turn: passes, flipped"),
                                     ((0, 1), "quarter turn: a mirror")]):
    turns = [(1, 0)] * M; turns[8] = turn
    L = np.zeros(M); R = np.zeros(M); R[2] = 1.0
    h = walk(turns, L, R, 10)
    path = [int(np.argmax(x)) for x in h]
    ax.plot(path, np.arange(len(path)) + row * 0.15, "o-", ms=3, label=name)
ax.axvline(8, color="#888888", ls=":")
ax.text(8.2, 0.3, "the turning cell", fontsize=8, color="#666666")
ax.set_xlabel("cell"); ax.set_ylabel("tick"); ax.invert_yaxis()
ax.legend(fontsize=8, loc="lower left")
ax.set_title("Whole turns: pass, or a mirror", fontsize=10)

ax = axes[1]
N = 8; pad = 4; M = N + 1 + 2 * pad
turns = [(1, 0)] * M; turns[pad] = (0, 1); turns[pad + N] = (0, 1)
L = np.zeros(M); R = np.zeros(M); R[pad + 3] = 1.0
h = walk(turns, L, R, 4 * N)
ax.imshow(h, aspect="auto", cmap="Greens", extent=[-pad - 0.5, N + pad + 0.5, 4 * N + 0.5, -0.5])
for x in (0, N):
    ax.axvline(x, color="#c0392b", lw=1.5)
ax.set_xlabel("cell (quarter turns at 0 and 8, in red)"); ax.set_ylabel("tick")
ax.set_title("Held between two mirrors; nothing leaks", fontsize=10)

ax = axes[2]
Ns = np.arange(1, 41)
ax.loglog(Ns, 1 / (4 * Ns), "o", ms=3, color="#2a7a2a", label="quarter-turn walls: 1/(4N)")
ax.loglog(Ns, 1 / (2 * Ns), "o", ms=3, color="#4a7bd0", alpha=0.5, label="round 22, walls put in: 1/(2N)")
ax.set_xlabel("box size N (cells)"); ax.set_ylabel("rest rate (turns per tick)")
ax.legend(fontsize=8)
ax.set_title("Still lighter as it gets bigger", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "walls.png")
