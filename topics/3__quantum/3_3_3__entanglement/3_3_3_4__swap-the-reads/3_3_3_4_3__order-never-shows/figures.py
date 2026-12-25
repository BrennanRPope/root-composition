"""3.3.3.4.3 figures: the box of starts and its table; the crossed order."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, AQUA = "#191919", "#666666", "#257de0", "#f47230", "#00b894"
plt.rcParams.update({"font.size": 11, "text.color": INK})

fig, (a, b) = plt.subplots(1, 2, figsize=(13, 4.6), gridspec_kw={"width_ratios": [1.35, 1]})
n, k = 10, 7
for row, side in enumerate(("heads", "tails")):
    for i in range(n):
        a.add_patch(plt.Rectangle((i, 1.3 - 1.3 * row), .92, .92, fc=BLUE if i < k else "#e4e4e4", ec="white"))
    a.text(-.25, 1.76 - 1.3 * row, side, ha="right", va="center")
a.annotate("", (k - .04, 2.45), (0, 2.45), arrowprops=dict(arrowstyle="<->", color=BLUE, lw=1.6)); a.text(k / 2, 2.55, "number below k: the ends agree", color=BLUE, ha="center", va="bottom")
a.annotate("", (n - .04, 2.45), (k, 2.45), arrowprops=dict(arrowstyle="<->", color=GREY, lw=1.6)); a.text((k + n) / 2, 2.55, "they differ", color=GREY, ha="center", va="bottom")
a.text(n / 2, -.3, "One pair's starts: a coin and a number, each box once.\nThe coin gives the first answer, the number says whether the second one matches.", ha="center", va="top")
a.set_xlim(-1.6, n + .2); a.set_ylim(-1.2, 3.1); a.axis("off")

import math
b.set_aspect("equal"); p, q, h = 119, 120, 169
b.plot([0, p, p, 0], [0, 0, q, 0], color=INK, lw=2)
b.text(p / 2, -6, "119", ha="center", va="top"); b.text(p + 5, q / 2, "120", va="center"); b.text(p / 2 - 8, q / 2 + 8, "169", ha="right")
b.plot([210, 210 + p + q], [40, 40], color=ORANGE, lw=7, solid_capstyle="butt"); b.plot([210, 210 + h * math.sqrt(2)], [80, 80], color=GREY, lw=7, solid_capstyle="butt")
b.text(210, 27, "both legs, end to end: 239", color=ORANGE, va="top"); b.text(210, 92, "the most quantum theory allows: √2 · 169 = 239.002…", color=GREY, va="bottom")
b.text(225, -30, "The score is twice the legs over 169: 478/169", ha="center", va="top"); b.set_xlim(-20, 500); b.set_ylim(-60, 140); b.axis("off")
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/ns1_box_and_legs.png"), dpi=125)

fig, (c, d) = plt.subplots(1, 2, figsize=(13, 4.6))
def crossed(ax, turned, title):
    for i in range(3):
        for j in range(3):
            if i != j: ax.annotate("", (j * 2.2, 2), (i * 2.2, 0), arrowprops=dict(arrowstyle="-|>", color="#b5b5b5", lw=1.5, shrinkA=15, shrinkB=15))
    for i in range(3):
        lo, hi = ((i * 2.2, 0), (i * 2.2, 2)); up = i not in turned
        ax.annotate("", hi if up else lo, lo if up else hi, arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.6, ls="--", shrinkA=15, shrinkB=15))
    order = {False: ["1", "2", "3", "4", "5", "6"], True: ["1", "2", "4", "5", "6", "3"]}[bool(turned)]
    for m, (x, y) in enumerate([(0, 0), (2.2, 0), (4.4, 0), (0, 2), (2.2, 2), (4.4, 2)]):
        ax.plot(x, y, "o", color="white", mec=INK, mew=1.5, ms=27, zorder=3); ax.text(x, y, order[m], ha="center", va="center", fontsize=12, zorder=4)
    ax.text(2.2, 2.75, title, ha="center", fontsize=12); ax.set_xlim(-.7, 5.1); ax.set_ylim(-.6, 3.1); ax.axis("off")
crossed(c, (), "One legal write order"); crossed(d, (2,), "Another: the third strand turned round")
fig.text(.5, .02, "Grey: happened before. Orange: the three pairs, each arrow from the end written first. The numbers are the write order. Same table.", ha="center", color=GREY)
fig.tight_layout(rect=(0, .05, 1, 1)); save_small(fig, os.path.join(here, "figures/ns2_crossed.png"), dpi=125)
