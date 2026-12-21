"""Round 73: from a winding to a point source. Left: a slice through a field of directions with a source at the left
and a sink at the right; the squares are shells whose count is +1 round the source, -1 round the sink and 0 round
both. Right: over 2000 random fields, every shell's count is a whole number."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "point_count.py"))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 5), gridspec_kw={"width_ratios": [1.4, 1]})
xs = np.arange(-9, 10); ys = np.arange(-6, 7)
U = np.zeros((len(ys), len(xs))); V = np.zeros_like(U)
for i, y in enumerate(ys):
    for j, x in enumerate(xs):
        v = g["pair"]((x, y, 0)); U[i, j], V[i, j] = v[0], v[1]
a1.quiver(xs + 0.5, ys + 0.5, U, V, color="#2a5aa0", scale=28, width=0.004)
for (cx, r, lab, col) in ((-4, 2, "+1", "#b04040"), (4, 2, "−1", "#d07a10"), (0, 7, "0 round both", "#2a7a2a")):
    a1.add_patch(plt.Rectangle((cx - r + 0.5, -r + 0.5), 2 * r, 2 * r, fill=False, color=col, lw=2))
    a1.text(cx + 0.5, r + 0.9, lab, color=col, ha="center", fontsize=11, bbox=dict(facecolor="white", edgecolor="none", pad=1))
a1.plot([-3.5], [0.5], "o", color="#b04040"); a1.plot([4.5], [0.5], "o", color="#d07a10")
a1.set_xlim(-9, 10.5); a1.set_ylim(-7.5, 8.5); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("a source and a sink: each shell counts what it holds", fontsize=11)
seen = g["seen"]; ks = sorted(seen)
a2.bar(ks, [seen[k] for k in ks], color="#2a7a2a")
a2.set_xlabel("count over a shell (whole spheres covered)"); a2.set_ylabel("random fields")
a2.set_title("every shell's count is a whole number", fontsize=11)
for sp in ("top", "right"):
    a2.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "point_count.png")
