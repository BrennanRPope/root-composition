"""3.3.3.4.15 figure: the answer is nowhere in the log until the birth that writes it; then the runs part in two equal halves."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, FancyBboxPatch, Polygon
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE = "#191919", "#666666", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 12, "text.color": INK}); fig, a = plt.subplots(figsize=(13, 5.8))
def log(x, y, answer=None):
    a.add_patch(FancyBboxPatch((x, y), 2.5, 1.9, boxstyle="round,pad=.1", fc="#f4f4f4", ec=GREY, lw=1.2))
    for i in range(3): a.plot([x + .15, x + 1.05], [y + 1.62 - .33 * i] * 2, color=GREY, lw=3, solid_capstyle="round")
    if answer is not None: a.text(x + .6, y + .42, ("no", "yes")[answer], color="white", ha="center", va="center", bbox=dict(boxstyle="round,pad=.25", fc=(BLUE, ORANGE)[answer], ec="none"))
    for k, c in ((0, BLUE), (1, ORANGE)):
        cx = x + 1.4 + .62 * k
        if answer is None or answer == k: a.annotate("", (cx + .18, y + 1.35), (cx + .18, y + .45), arrowprops=dict(arrowstyle="-|>", color=c, lw=3.4, shrinkA=0, shrinkB=0, mutation_scale=13))
        a.text(cx + .18, y + .28, ("no", "yes")[k], ha="center", va="top", fontsize=10, color=GREY)
log(0, 1.9); a.text(1.25, 4.15, "the log so far", ha="center"); a.text(1.25, 1.45, "Two equal arrows on the record.\nNothing written says which.", ha="center", va="top", color=GREY)
a.text(5.2, 5.35, "the birth that reads it", ha="center")
for s, c, y in ((1, BLUE, 4.0), (-1, ORANGE, 1.7)): a.add_patch(Polygon([(2.95, 2.85), (2.95, 2.85 + s * .95), (7.4, 2.85 + s * 2.1), (7.4, 2.85 + s * .35)], fc=c, alpha=.28, ec="none"))
a.text(5.6, 4.0, "half of the runs", ha="center", va="center"); a.text(5.6, 1.7, "half of the runs", ha="center", va="center")
log(7.7, 3.35, 0); log(7.7, .45, 1); a.text(8.95, 5.65, "the log after", ha="center")
a.text(10.75, 2.85, "Only now is there\nan answer to read.\n\nA guess made before,\nby any rule, is right in\nhalf of the runs.", va="center")
a.set_xlim(-.6, 14); a.set_ylim(-.1, 6.1); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/cn1_not_written_yet.png"), dpi=125)
