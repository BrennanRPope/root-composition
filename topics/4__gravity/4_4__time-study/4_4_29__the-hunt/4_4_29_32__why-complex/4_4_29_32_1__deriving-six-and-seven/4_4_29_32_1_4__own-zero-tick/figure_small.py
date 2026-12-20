"""Round 22: can a composite rest much slower than the grid? Left: composing whole turns. Every product of the 24
whole quaternion turns is one of the 24 again, so the angles stay at 0, 60, 90, 120 and 180 degrees; nothing between 0
and 60 is ever reached (the miss). Middle: a box of N cells, the strength-1 tick's own waves (a shape moving right and
its mirror moving left) cancel at both walls; the standing wave flips every N ticks. Right: rest rate against box size,
1/(2N) of a turn per tick, falling as 1/N, with the sixth turn's rate meeting the box of three cells."""
import itertools
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

# the 24 doubled whole turns and their closure
units = []
for i in range(4):
    for s in (2, -2):
        v = [0, 0, 0, 0]; v[i] = s; units.append(tuple(v))
units += list(itertools.product((1, -1), repeat=4))

def mul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)

reached = set(units)
frontier = set(units)
for _ in range(6):  # products of up to seven turns
    frontier = {tuple(x // 2 for x in mul(p, q)) for p in frontier for q in units} - reached
    reached |= frontier
assert reached == set(units)
angles = sorted({round(np.degrees(np.arccos(u[0] / 2))) for u in reached})

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
counts = {a: sum(1 for u in units if round(np.degrees(np.arccos(u[0] / 2))) == a) for a in angles}
ax.bar(angles, [counts[a] for a in angles], width=8, color="#2a7a2a")
ax.axvspan(0.5, 59.5, color="#c0392b", alpha=0.15)
ax.text(30, max(counts.values()) * 0.55, "never reached:\nno small turn", ha="center", fontsize=8, color="#c0392b")
ax.set_xticks(angles)
ax.set_xlabel("turn angle (degrees)"); ax.set_ylabel("how many of the 24")
ax.set_title("Composing whole turns: stays among 24", fontsize=10)

ax = axes[1]
N = 8
def f(s):
    return 1.0 if (s // N) % 2 == 0 else -1.0
cells = np.arange(0, N + 1)
for t, col in [(0, "#4a7bd0"), (2, "#7a9ad8"), (N, "#c0392b")]:
    x = [f(i - t) - f(-i - t) for i in cells]
    ax.plot(cells, x, "o-", color=col, label=f"tick {t}")
ax.axvline(0, color="k", lw=2); ax.axvline(N, color="k", lw=2)
ax.set_xlabel("cell"); ax.set_ylabel("value")
ax.legend(fontsize=8, loc="center")
ax.set_title(f"A box of {N} cells flips every {N} ticks", fontsize=10)

ax = axes[2]
Ns = np.arange(1, 41)
ax.loglog(Ns, 1 / (2 * Ns), "o", ms=3, color="#4a7bd0", label="box of N cells: 1/(2N)")
ax.axhline(1 / 6, color="#2a7a2a", ls="--", label="sixth turn: 1/6")
ax.plot([3], [1 / 6], "o", ms=9, mfc="none", color="#2a7a2a")
ax.set_xlabel("box size N (cells)"); ax.set_ylabel("rest rate (turns per tick)")
ax.legend(fontsize=8)
ax.set_title("Lighter as it gets bigger", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "small_masses.png")
