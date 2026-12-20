"""Round 24: coexisting sizes and shapes. Left: the ladder of rest rates (each over its lowest) for four enclosures of
mirror cells, size 20: the sphere and the two holes packed spheres leave (tetrahedron, octahedron), with a cube; the
lepton mass ratios (muon over electron, tau over electron) are far off the top. Middle: rest rate against size for each
shape, all falling as 1/size. Right: when each cell's turn follows the tick, the mirror cells fly apart at one cell per
tick and the wave leaves the box."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from shapes import ladder
from turnwave import run

shapes = [("cube", "#4a7bd0"), ("tetrahedron", "#c0392b"), ("octahedron", "#8e44ad"), ("sphere", "#2a7a2a")]
fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
for x, (sh, col) in enumerate(shapes):
    _, r = ladder(sh, 20)
    ax.plot([x] * len(r), r / r[0], "_", ms=22, mew=2, color=col)
ax.set_xticks(range(4)); ax.set_xticklabels([s for s, _ in shapes], fontsize=8)
ax.set_yscale("log"); ax.set_ylim(0.8, 6000)
for val, lab in [(206.77, "muon / electron, 206.77"), (3477.2, "tau / electron, 3477")]:
    ax.axhline(val, color="#888888", ls="--"); ax.text(-0.4, val * 1.15, lab, fontsize=8, color="#555555")
ax.set_ylabel("rest rate / lowest (log)")
ax.set_title("Each shape's ladder stays below 2", fontsize=10)

ax = axes[1]
sizes = [4, 8, 12, 16, 20]
for sh, col in shapes:
    rates = [ladder(sh, s)[1][0] for s in sizes]
    ax.loglog(sizes, rates, "o-", color=col, label=sh)
ax.loglog(sizes, [0.5 / s for s in sizes], ":", color="#888888", label="slope of 1/size")
ax.set_xlabel("size (cells)"); ax.set_ylabel("lowest rest rate (turns per tick)")
ax.legend(fontsize=8)
ax.set_title("Every shape: lighter as it grows", fontsize=10)

ax = axes[2]
N = 8
kept, mirrors = run(N, 20)
for t, m in enumerate(mirrors):
    ax.plot(m, [t + 1] * len(m), "s", ms=4, color="#c0392b")
ax.invert_yaxis(); ax.set_xlabel("cell (red: mirror cells)"); ax.set_ylabel("tick")
ax2 = ax.twiny()
ax2.plot(kept, np.arange(1, 21), color="#2a7a2a"); ax2.set_xlim(0, 1.05)
ax2.set_xlabel("share of the wave inside the first box (green)", fontsize=8)
ax.set_title("Walls that follow the tick fly apart", fontsize=10, pad=28)

fig.tight_layout()
save_small(fig, here / "figures" / "shapes.png")
