"""3.3.3.4.16 figure: two pasts that leave one record; a look at the start makes them the same steps."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, GREEN = "#191919", "#666666", "#1f6fc4", "#d9620f", "#4d7d2b"
plt.rcParams.update({"font.size": 12, "text.color": INK}); fig, a = plt.subplots(figsize=(13, 6.6)); t = np.linspace(0, 1, 60)
def record(x, y):
    a.add_patch(Rectangle((x, y - .75), 1.5, 1.5, fc="#f4f4f4", ec=GREY, lw=1.2))
    for i, n in enumerate((1.0, .5, .75)): a.annotate("", (x + .35 + .4 * i, y - .5 + n), (x + .35 + .4 * i, y - .5), arrowprops=dict(arrowstyle="-|>", color=INK, lw=2.6, shrinkA=0, shrinkB=0, mutation_scale=11))
def path(x0, x1, y, h, c, steps):
    xs, ys = x0 + (x1 - x0) * t, y + h * np.sin(np.pi * t); a.plot(xs, ys, color=c, lw=2.6)
    for s, w in steps: a.text(x0 + (x1 - x0) * s, y + h * np.sin(np.pi * s), w, ha="center", va="center", color="white", fontsize=11, bbox=dict(boxstyle="round,pad=.3", fc=c, ec="none"))
def start(y): a.plot(.6, y, "o", ms=16, color=INK); a.text(.6, y - .42, "at rest", ha="center", va="top", color=GREY)
top, low = 4.6, 0
start(top); path(.6, 8, top, 1.25, BLUE, ((.25, "turn"), (.5, "read"), (.75, "turn"))); path(.6, 8, top, -1.25, ORANGE, ((.33, "read"), (.67, "turn"))); record(8.05, top)
a.text(10.1, top, "Two pasts, one record.\nDo they come equally often?", va="center")
start(low); a.plot([.6, 2.6], [low, low], color=INK, lw=2.6); a.plot(2.6, low, "D", ms=25, color=GREEN); a.text(2.6, low + .5, "look:\nstill at rest?", ha="center", va="bottom", color=GREEN); a.text(2.6, low - .5, "always yes", ha="center", va="top", color=GREEN)
path(2.9, 8, low, 1.25, BLUE, ((.25, "turn"), (.5, "read"), (.75, "turn"))); path(2.9, 8, low, -1.25, ORANGE, ((.33, "read"), (.67, "turn"))); record(8.05, low)
a.text(10.1, low, "The look costs no runs. After it,\nboth pasts do the same to any\nrecord at all: they are one and\nthe same steps. So yes.", va="center")
a.set_xlim(-.2, 14.6); a.set_ylim(-1.7, 6.2); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/wr1_look_at_the_start.png"), dpi=125)
