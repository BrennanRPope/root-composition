"""3.3.3.4.2 figure: the wired square, and the three things going round it can do to a value."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__))
INK, GREY, BLUE, ORANGE, AQUA, RED = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#dc3c3d"
plt.rcParams.update({"font.size": 11, "text.color": INK})
fig, (a, b) = plt.subplots(1, 2, figsize=(13, 5), gridspec_kw={"width_ratios": [1, 1.25]})
P = {"A1": (0, 0), "A2": (0, 2), "B2": (4, 0), "B1": (4, 2)}
arrow = lambda ax, p, q, col, **k: ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=col, lw=2.2, shrinkA=17, shrinkB=17, **k))
for p, q in (("A1", "B1"), ("A2", "B2")): a.plot(*zip(P[p], P[q]), color=ORANGE, lw=2, ls="--", zorder=1)
arrow(a, P["A1"], P["A2"], BLUE); arrow(a, P["B2"], P["B1"], BLUE)
for k, (x, y) in P.items():
    a.plot(x, y, "o", color="white", mec=INK, mew=1.5, ms=30, zorder=3); a.text(x, y, k, ha="center", va="center", fontsize=12, zorder=4)
a.text(-.45, 1, "its value\nchooses the\nnext setting", ha="right", va="center", color=BLUE, fontsize=10); a.text(4.45, 1, "its value\nchooses the\nnext setting", ha="left", va="center", color=BLUE, fontsize=10)
a.text(.75, .62, "pair 1", color=ORANGE, ha="center", fontsize=11); a.text(3.25, .62, "pair 2", color=ORANGE, ha="center", fontsize=11)
a.text(0, -.75, "first place", ha="center", color=GREY); a.text(4, -.75, "second place", ha="center", color=GREY); a.text(2, 2.75, "Each pair needs a setting the other pair fixes", ha="center", fontsize=12)
a.set_xlim(-2, 6); a.set_ylim(-1.1, 3); a.axis("off")
for i, (name, m, res, col) in enumerate((("the way round\nignores the value", (0, 0), "one answer", AQUA), ("it copies the value", (0, 1), "two answers", ORANGE), ("it flips the value", (1, 0), "no answer", RED))):
    x0 = i * 3
    for v in (0, 1):
        for x in (x0, x0 + 1.4): b.text(x, 1.6 - 1.2 * v, ("up", "down")[v], ha="center", va="center", fontsize=11, bbox=dict(boxstyle="round,pad=.3", fc="white", ec=INK if m[v] == v else "#cccccc", lw=1.6 if m[v] == v else 1))
        b.annotate("", (x0 + 1.4 - .38, 1.6 - 1.2 * m[v]), (x0 + .38, 1.6 - 1.2 * v), arrowprops=dict(arrowstyle="-|>", color=col, lw=2.2))
    b.text(x0 + .7, 2.35, name, ha="center", va="bottom", fontsize=10.5); b.text(x0 + .7, -.35, res, ha="center", va="top", fontsize=13)
b.text(3.7, -1.1, "An answer is a value that comes back as itself (dark frames)", ha="center", color=GREY, fontsize=10)
b.set_xlim(-.8, 8.2); b.set_ylim(-1.4, 3.1); b.axis("off")
os.makedirs(os.path.join(here, "figures"), exist_ok=True); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/ps1_square.png"), dpi=125)
