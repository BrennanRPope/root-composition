"""3.3.3.4.14 figure: three arrows, each cut into as many unit arrows as its square."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#191919", "#666666"; ANSWER = (("A", 3, "#1f6fc4"), ("B", 2, "#d9620f"), ("C", 1, "#4d7d2b"))
plt.rcParams.update({"font.size": 12, "text.color": INK}); fig, a = plt.subplots(figsize=(13, 5.4))
def arrow(x, y, n, c, lw): a.annotate("", (x, y + n), (x, y), arrowprops=dict(arrowstyle="-|>", color=c, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=14 if lw > 2 else 8))
a.text(1.5, 4.25, "the record: three answers,\narrows 3, 2 and 1 long", ha="center", va="bottom")
for i, (w, n, c) in enumerate(ANSWER): arrow(.6 + .9 * i, 0, n, c, 4); a.text(.6 + .9 * i, -.35, w, ha="center", va="top")
a.annotate("", (4.6, 1.5), (3.3, 1.5), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=1.6)); a.text(3.95, 1.75, "one turn\neach", ha="center", va="bottom", color=GREY)
a.text(8.6, 4.25, "the same answers, cut into arrows\nof length 1: there are 9, 4 and 1", ha="center", va="bottom"); x = 5.1
for w, n, c in ANSWER:
    for i in range(n):
        for j in range(n): a.add_patch(Rectangle((x + i, j), 1, 1, fc="white", ec=c, lw=1.4)); arrow(x + i + .5, j + .14, .72, c, 1.8)
    a.text(x + n / 2, -.35, w, ha="center", va="top"); x += n + .55
a.annotate("", (14.0, 1.5), (12.7, 1.5), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=1.6)); a.text(13.35, 1.75, "all alike,\nso count", ha="center", va="bottom", color=GREY)
a.text(16.1, 4.25, "the odds", ha="center", va="bottom"); y = 0
for w, n, c in ANSWER[::-1]:
    h = 3.9 * n * n / 14; a.add_patch(Rectangle((15.2, y), 1, h, fc=c, ec="white", lw=1.5)); a.text(16.4, y + h / 2, f"{w}: {n * n} in 14", va="center"); y += h
a.set_xlim(-.2, 18.6); a.set_ylim(-1, 5.7); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/oc1_cut_and_count.png"), dpi=125)
