"""Round 78: deriving the settling rule. Left: a wall stepped out one cell at a time; the lowest pattern keeps its
count and its energy falls as one over the width (better in a large box), but the total energy does not fall, because
a wall moved by hand takes no energy: what the pattern gives up goes into ringing at the grid's own scale. Middle: two
boxes sharing a wall; the total of their rates is least exactly where the pushes balance, at equal sizes for equal
counts and at two to one for counts of four to one. Right: the lowest rate of each cell over a ball's, on finer grids,
extrapolated to the smooth limit; the rhombic dodecahedron comes out lightest, the cube far above."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "settling.py"))
fig, (a1, a2, a3) = plt.subplots(1, 3, figsize=(15, 4.4))
for (a0, M), ls in (((40, 2000), "-"), ((400, 2000), "--")):
    rows = g["parts"][(a0, M)]
    x = [r[0] / a0 for r in rows]
    a1.plot(x, [r[2] for r in rows], ls, color="#1f77b4", label="lowest pattern, energy x width (box %d)" % a0)
    a1.plot(x, [r[3] for r in rows], ls, color="#d62728", label="total energy (box %d)" % a0)
    a1.plot(x, [r[1] for r in rows], ls, color="#2ca02c", label="lowest pattern's share (box %d)" % a0)
a1.plot([1, 1.5], [1, 1 / 1.5], ":", color="#888888", label="if the wall took the energy: one over width")
a1.set_xlabel("width over starting width"); a1.set_ylabel("over its start")
a1.set_title("A wall stepped out one cell at a time"); a1.legend(fontsize=7)
om = g["om"]
for (Ja, Jb), c in (((1, 1), "#1f77b4"), ((4, 1), "#d62728")):
    a = np.arange(10, 111)
    tot = [Ja * om(x) + Jb * om(120 - x) for x in a]
    a2.plot(a, tot, color=c, label="counts %d and %d" % (Ja, Jb))
    i = int(np.argmin(tot)); a2.plot(a[i], tot[i], "o", color=c)
a2.set_xlabel("wall position (cells from the left)"); a2.set_ylabel("total rate of the two boxes")
a2.set_title("Pushes balance where the total is least"); a2.legend(fontsize=8)
col = {"rhombic dodecahedron": "#1f77b4", "truncated octahedron": "#d62728"}
for name, c in col.items():
    m = np.array([r[0] for r in g["res"][name]], float); y = np.array([r[1] for r in g["res"][name]])
    x = m ** (-1 / 3)
    a3.plot(x, y, "o", color=c, label=name)
    p2 = np.polyfit(x, y, 2); xs = np.linspace(0, x.max(), 50)
    a3.plot(xs, np.polyval(p2, xs), "-", color=c, lw=0.8)
a3.axhline(g["CUBE"], color="#888888", ls="--", lw=1); a3.text(0.002, g["CUBE"] - 0.012, "cube (exact)", fontsize=8)
a3.axhline(1, color="k", lw=0.6); a3.text(0.002, 1.004, "ball", fontsize=8)
a3.set_xlabel("one over the cell's width in grid steps"); a3.set_ylabel("lowest value over a ball's")
a3.set_title("Lightest cell, extrapolated to smooth"); a3.legend(fontsize=8)
fig.tight_layout()
save_small(fig, here / "figures" / "settling.png")
