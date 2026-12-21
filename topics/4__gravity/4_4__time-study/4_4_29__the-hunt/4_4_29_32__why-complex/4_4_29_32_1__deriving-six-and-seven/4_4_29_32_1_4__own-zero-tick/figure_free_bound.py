"""Round 63: free and bound. Koide's quotient Q along one line: the free states (left alone by colour, whole charge)
read on dial 0 at two thirds, where the charged leptons sit; the bound states (moved by colour, a fraction of a
charge) read compounded, which points past the cone toward one radian (Q = 1.1418). The two quark families sit on that
side, but well short of it and apart from each other."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, ax = plt.subplots(figsize=(11, 3.4))
ax.axhline(0, color="#ccc", lw=1)
ax.plot(2 / 3, 0, "o", color="#2a7a2a", ms=14); ax.text(2 / 3, 0.25, "free: read on dial 0\ncharged leptons, Q = 2/3", ha="center", color="#2a7a2a", fontsize=10)
ax.plot(1.1418, 0, "o", color="#2a6ab0", ms=14); ax.text(1.1418, 0.25, "bound, fully compounded\none radian, Q = 1.1418", ha="center", color="#2a6ab0", fontsize=10)
for q, n in ((0.7478, "down-type\nquarks"), (0.8876, "up-type\nquarks")):
    ax.plot(q, 0, "s", color="#b04040", ms=11); ax.text(q, -0.42, n, ha="center", color="#b04040", fontsize=10)
ax.annotate("", xy=(1.1, -0.05), xytext=(0.7, -0.05), arrowprops=dict(arrowstyle="->", color="#999", lw=1.5))
ax.set_xlim(0.55, 1.25); ax.set_ylim(-0.75, 0.75); ax.set_yticks([])
ax.set_xlabel("Koide's quotient Q")
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
ax.set_title("free states on the cone, bound ones past it: the direction comes out, the distance does not", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "free_bound.png")
