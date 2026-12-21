"""Round 59: do the quarks set the leptons' phase? Left: the electron's full cell of three colour slots split into a
one-slot piece (charge share 1/3, down-type shape) and a two-slot piece (2/3, anti-up-type shape). Right: their meeting
on the quarter-turn dial, one along and 2/9 across; walked along the turn, the tip's 2/9 of the arm turns the hand 2/9
of a radian (12.73 degrees, in the leptons' band), while one straight step would turn it 12.53 degrees (outside)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 5.2), gridspec_kw={"width_ratios": [1, 1.4]})
corners = [(math.cos(math.pi / 2 + 2 * math.pi * k / 3), math.sin(math.pi / 2 + 2 * math.pi * k / 3)) for k in range(3)]
for cx, fill, lab in ((0, (1, 1, 1), "electron\nfull cell, −1"), (3, (1, 0, 0), "one-slot piece\nshare 1/3"), (6, (0, 1, 1), "two-slot piece\nshare 2/3")):
    pts = [(cx + 0.7 * x, 0.7 * y) for x, y in corners]
    a1.add_patch(plt.Polygon(pts, closed=True, fill=False, color="#bbb"))
    for (x, y), f in zip(pts, fill):
        a1.add_patch(plt.Circle((x, y), 0.2, color="#2a6ab0" if f else "white", ec="#2a6ab0", lw=1.5))
    a1.text(cx, -1.4, lab, ha="center", va="top", fontsize=10)
a1.text(1.5, 0, "=", fontsize=20, ha="center", va="center"); a1.text(4.5, 0, "+", fontsize=20, ha="center", va="center")
a1.set_xlim(-1.2, 7.2); a1.set_ylim(-2.6, 1.4); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("the full cell splits into the two quark shapes", fontsize=11)

ang = 2 / 9; t = np.linspace(0, ang, 60)
a2.plot([0, 1], [0, 0], color="#555", lw=3)
a2.plot(np.cos(np.linspace(0, 0.5, 80)), np.sin(np.linspace(0, 0.5, 80)), color="#ddd")
a2.plot(np.cos(t), np.sin(t), color="#2a7a2a", lw=3, label="walked along the turn: 2/9 rad = 12.73° (in band)")
a2.annotate("", xy=(math.cos(ang), math.sin(ang)), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#2a7a2a", lw=2))
a2.plot([1, 1], [0, 2 / 9], color="#b04040", lw=2, ls="--", label="one straight step: 12.53° (outside the band)")
a2.annotate("", xy=(1, 2 / 9), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#b04040", lw=1.2, ls="--"))
a2.text(0.45, -0.07, "along: 1/3 + 2/3 = 1 (side picks)", fontsize=10)
a2.text(1.03, 0.1, "across: (1/3)(2/3) = 2/9\n(pair pick)", fontsize=10)
a2.set_xlim(-0.05, 1.5); a2.set_ylim(-0.15, 0.5); a2.set_aspect("equal"); a2.axis("off")
a2.legend(loc="upper left", fontsize=9, frameon=False)
a2.set_title("their meeting on the quarter-turn dial", fontsize=11)
fig.suptitle("the quarks' thirds give 2/9, but reading it as the electron's tick is a new step (a forced fit)", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "quark_phase.png")
