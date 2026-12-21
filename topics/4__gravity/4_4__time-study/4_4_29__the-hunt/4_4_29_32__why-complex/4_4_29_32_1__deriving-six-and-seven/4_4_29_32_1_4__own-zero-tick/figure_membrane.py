"""Round 81: membrane tension. Left: the swing's energy, swing by swing, on the exact wall: one pattern a side keeps
it, many patterns a side drain it and keep it drained, a small pair of boxes drains it and gives it back. Middle: a
lone ball of cells with a skin under tension: the total energy has a least value at its own radius. Right: with
tension, each packed cell's energy measure; the truncated octahedron is lowest, by a small margin, the cube far above."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
with contextlib.redirect_stdout(io.StringIO()):
    r = runpy.run_path(str(here / "membrane_rerun.py"), run_name="__main__")
    m = runpy.run_path(str(here / "membrane.py"), run_name="figure")
fig, (a1, a2, a3) = plt.subplots(1, 3, figsize=(15, 4.4))
lab = {"R1": "one pattern a side (200 cells)", "R2": "every pattern a side (200 cells)",
       "R3": "every pattern a side (40 cells)"}
col = {"R1": "#1f77b4", "R2": "#d62728", "R3": "#ff9896"}
for k, (t, x, sw) in r["out"].items():
    a1.plot(np.arange(1, len(sw) + 1), sw / sw[:2].mean(), "o-", ms=3, color=col[k], label=lab[k])
a1.axhline(0.25, color="#888888", ls=":", lw=0.8); a1.axhline(0.5, color="#888888", ls=":", lw=0.8)
a1.set_xlabel("swing"); a1.set_ylabel("swing energy over the first two")
a1.set_title("Settling needs many patterns"); a1.legend(fontsize=8)
# the lone ball, recomputed here cheaply from the saved output
H = [l for l in open(here / "membrane_output.txt") if "total energy at radius" in l][0]
pairs = [p.split(":") for p in H.split("radius ", 1)[1].strip().split(", ")]
R = np.array([float(a) for a, b in pairs]); F = np.array([float(b) for a, b in pairs])
a2.plot(R, F, "o-", color="#1f77b4", label="tension x area + count x rate")
s = 1e-4; Rs = np.linspace(3.5, 14.5, 100)
a2.plot(Rs, s * 4 * np.pi * Rs ** 2, ":", color="#888888", label="skin")
a2.plot(Rs, np.pi / Rs, "--", color="#888888", label="count (smooth)")
a2.set_xlabel("radius (cells)"); a2.set_ylabel("energy"); a2.set_ylim(0, 0.9)
a2.set_title("Tension holds a lone cell at its own size"); a2.legend(fontsize=8)
names = ["cube", "rhombic dodecahedron", "truncated octahedron"]
vals = {"cube": 1.90626, "rhombic dodecahedron": 1.77810, "truncated octahedron": 1.77610}
a3.bar(range(3), [vals[n] for n in names], color=["#888888", "#1f77b4", "#d62728"])
for i, n in enumerate(names):
    a3.text(i, vals[n] + 0.005, "%.4f" % vals[n], ha="center", fontsize=9)
a3.set_ylim(1.7, 1.95); a3.set_xticks(range(3)); a3.set_xticklabels(["cube", "rhombic\ndodecahedron", "truncated\noctahedron"])
a3.set_ylabel("energy per cell with tension (measure)"); a3.set_title("Tension picks Kelvin's cell")
fig.tight_layout()
save_small(fig, here / "figures" / "membrane.png")
