"""Round 26: shared walls. Left: five boxes in a row sharing their mirror walls; each step moves one wall one cell to
where the total rest rate (the sum of 1/(4N) over the boxes, round 23) is less. From uneven sizes the walls settle at
equal sizes. Middle: tiles that fill the plane at equal area, their lowest rest rate over a disc's: the hexagon
(honeycomb) is lightest. Right: tiles that fill space, over a ball's, against size: the two cells of sphere packings
(rhombic dodecahedron, face-centred; truncated octahedron, body-centred) are close; the cube is heavier."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
walls = [0, 5, 31, 38, 52, 100]
hist = [walls[:]]
total = lambda w: sum(1 / (4 * (w[i + 1] - w[i])) for i in range(len(w) - 1))
for _ in range(200):
    best, bw = total(walls), None
    for k in range(1, len(walls) - 1):
        for d in (-1, 1):
            w = walls[:]; w[k] += d
            if w[k - 1] < w[k] < w[k + 1] and total(w) < best - 1e-12:
                best, bw = total(w), w
    if bw is None:
        break
    walls = bw; hist.append(walls[:])
hist = np.array(hist)
for k in range(hist.shape[1]):
    ax.plot(hist[:, k], np.arange(len(hist)), color="#c0392b")
ax.invert_yaxis(); ax.set_xlabel("cell"); ax.set_ylabel("step")
ax.set_title("Shared walls settle at equal sizes", fontsize=10)

ax = axes[1]
lines = [l for l in (here / "tiles_output.txt").read_text().splitlines() if l.startswith("  h= 60")]
names = [l[9:37].strip() for l in lines]; vals = [float(l.split()[-1]) for l in lines]
cols = ["#4a7bd0", "#2a7a2a", "#c0392b"]
ax.bar(range(len(vals)), np.array(vals) - 1, color=cols)
ax.set_xticks(range(len(vals))); ax.set_xticklabels([n.split(" ")[0] for n in names])
ax.set_ylabel("lowest rest rate over a disc's, minus 1")
ax.set_title("On a plane the packing picks hexagons", fontsize=10)

ax = axes[2]
data = {}
for l in (here / "tiles_output.txt").read_text().splitlines():
    if l.startswith("  h=") and ("dodeca" in l or "octahedron" in l or "cube" in l):
        h = int(l[4:7]); name = l[9:51].strip(); data.setdefault(name, []).append((int(l.split()[-3]), float(l.split()[-1])))
for (name, pts), col in zip(data.items(), ["#4a7bd0", "#2a7a2a", "#8e44ad"]):
    pts = np.array(pts)
    ax.plot(pts[:, 0], pts[:, 1], "o-", color=col, label=name)
ax.set_xscale("log"); ax.set_xlabel("open cells"); ax.set_ylabel("lowest rest rate over a ball's")
ax.legend(fontsize=7)
ax.set_title("In space two packing cells are close", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "packing.png")
