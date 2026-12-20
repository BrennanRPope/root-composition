"""Round 20: what could fix the strength. Left: at the floor's edge the tick reflects the value before through the
neighbours' average (next = 2 * average - before), the same rule in every dimension. Middle: the weight the tick
puts on the cell's own current value, 2 - 2*d*n, against the strength n, for d = 1, 2, 3: it reaches zero exactly at
the edge n = 1/d. Right: wave speed along an axis and along the diagonal, divided by sqrt(n), for a long wave in three
directions: the two never match for any n (the grid is never the same in every direction), and the diagonal is exact
only at the edge n = 1/3."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
before, avg = 0.3, 1.0
nxt = 2 * avg - before
ax.axhline(0, color="#bbbbbb")
for x, y, lab, col in [(0, before, "value before", "#888888"), (1, avg, "neighbours' average", "#4a7bd0"),
                       (2, nxt, "next value", "#2a7a2a")]:
    ax.plot(x, y, "o", ms=10, color=col)
    ax.text(x, y + 0.12, lab, ha="center", fontsize=8, color=col)
ax.annotate("", xy=(2, nxt), xytext=(0, before), arrowprops=dict(arrowstyle="->", color="#2a7a2a", ls="--"))
ax.set_xlim(-0.5, 2.5); ax.set_ylim(-0.2, 2.1); ax.set_xticks([0, 1, 2]); ax.set_xticklabels(["t - 1", "", "t + 1"])
ax.set_title("At the edge: reflect through the average", fontsize=10)

ax = axes[1]
n = np.linspace(0, 1.1, 200)
for d, col in [(1, "#2a7a2a"), (2, "#d07a2a"), (3, "#c0392b")]:
    ax.plot(n, 2 - 2 * d * n, color=col, label=f"{d} direction{'s' if d > 1 else ''}")
    ax.plot([1 / d], [0], "o", color=col)
ax.axhline(0, color="#555555", lw=0.8)
ax.set_xlabel("strength n per link"); ax.set_ylabel("weight on the cell's own value")
ax.legend(fontsize=8); ax.set_ylim(-1.2, 2.1)
ax.set_title("The edge 1/d: the tick stops reading the cell", fontsize=10)

ax = axes[2]
ns = np.linspace(0.01, 1 / 3, 100)
q = 0.6
def w(kv, nn):
    s = nn * np.sum(np.sin(np.array(kv) / 2) ** 2)
    return 2 * np.arcsin(np.sqrt(min(s, 1)))
axis = [w([q, 0, 0], nn) / q / np.sqrt(nn) for nn in ns]
diag = [w([q / np.sqrt(3)] * 3, nn) / q / np.sqrt(nn) for nn in ns]
ax.plot(ns, axis, color="#4a7bd0", label="along an axis")
ax.plot(ns, diag, color="#2a7a2a", label="along the diagonal")
ax.axhline(1, color="#888888", ls="--", lw=0.8)
ax.set_xlabel("strength n per link (three directions)"); ax.set_ylabel("wave speed / sqrt(n)")
ax.legend(fontsize=8)
ax.set_title("Never the same in every direction", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "edge.png")
