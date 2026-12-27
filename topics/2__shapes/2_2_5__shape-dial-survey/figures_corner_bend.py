"""Draws Figure 67: the margin bends one way, so one touching line settles it (corner_four_thirds.py, FC1 and FC2)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from figure_save import save_small
import corner_four_thirds as ft
alpha, kap, C, d = map(float, (ft.alpha, ft.kap, ft.C, ft.d))
P = lambda A: alpha*A*A/(1 + A**3)**(1/6) + (1 - A)/(2*d) + C - kap*(1 + A**3)**(1/3)
INK, SOFT, BLUE, OR = "#191919", "#666666", "#257de0", "#d9622b"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5, "text.color": INK, "axes.labelcolor": SOFT, "xtick.color": SOFT, "ytick.color": SOFT, "axes.edgecolor": "#bbbbbb"})
fig, (l, r) = plt.subplots(1, 2, figsize=(11, 4.6), facecolor="white")
y = np.linspace(0, 1, 600); up, down = alpha*(2 - 3*y + 7*y*y/4), 2*kap*y**(1/3)*(1 - y)**(7/6)
l.plot(y, up, color=BLUE, lw=2); l.plot(y, down, color=OR, lw=2); l.axhspan(down.max(), up.min(), color="#e6e6e6", lw=0)
l.text(0.3, 1.75, "upward bend: never below 0.893", color=INK); l.text(0.07, 0.22, "downward bend: never above 0.851", color=INK)
l.set_title("Step 1. The upward bend always wins,\nso the margin bends one way", loc="left", fontsize=12)
l.set_xlabel("y = t² / (1 + t²), every t from 0 to infinity"); l.set_ylabel("size of the bend"); l.set_ylim(0, 2.6)
A = np.linspace(0, 4.6, 600); r.plot(A, P(A), color=BLUE, lw=2)
s = float(ft.slope(ft.mp.mpf("1.34"))); r.plot(A, P(1.34) + s*(A - 1.34), color=OR, lw=2); r.plot([1.34], [P(1.34)], "o", color=OR, ms=8, mec="white", mew=2)
r.set_xlabel("A₁ = t to the power two thirds"); r.set_title("Step 2. So one straight line touching it from below\nsettles every t at once", loc="left", fontsize=12)
r.text(1.95, 0.42, "the margin", color=INK, ha="right"); r.annotate("touching line, never below 0.024", (3.2, P(1.34) + s*1.86), (2.5, 0.19), color=INK, arrowprops=dict(arrowstyle="-", color=SOFT))
r.axhline(0, color="#999999", lw=1); r.set_ylim(-0.06, 0.95); r.set_ylabel("margin (must stay above 0)")
for x in (l, r): x.spines[["top", "right"]].set_visible(False)
fig.tight_layout(w_pad=3); save_small(fig, str(pathlib.Path(__file__).parent/"figures"/"fig67-lee-yang-one-bend.png"), dpi=130)
