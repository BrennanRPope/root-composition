"""3.3.3.4.9 figure: equal turns, and the heights they reach; shares of yes by height and by arc."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import acos, cos, sin, pi
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, LINE, BLUE, ORANGE = "#191919", "#666666", "#cccccc", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 11, "text.color": INK})
t = acos(4 / 5); K = range(5); fig, (a, b) = plt.subplots(1, 2, figsize=(13, 5.4), gridspec_kw=dict(width_ratios=[1, 1.35]))
a.add_patch(plt.Circle((0, 0), 1, fill=False, ec=LINE, lw=2)); a.plot([-1.75, -1.75], [-1, 1], color=LINE, lw=2)
for k in K:
    x, y = sin(k * t), cos(k * t); a.plot([0, x], [0, y], color=GREY, lw=1); a.plot([x, -1.75], [y, y], color=BLUE, lw=1.2, ls=(0, (4, 3))); a.plot([x], [y], "o", ms=9, color=INK); a.plot([-1.75], [y], "o", ms=9, color=BLUE)
    a.text(1.14 * x + (.02 if k else 0), 1.14 * y, str(k), ha="center", va="center")
a.text(-1.75, -1.2, "height", ha="center", va="top", color=BLUE); a.text(0, -1.2, "a point turning by equal tilts", ha="center", va="top", color=GREY)
a.set_xlim(-2.1, 1.3); a.set_ylim(-1.45, 1.3); a.set_aspect("equal"); a.axis("off")
X = [i / 50 for i in range(201)]; b.plot(X, [(1 + cos(x * t)) / 2 for x in X], color="#bcd4ee", lw=2, zorder=1); b.plot(X, [1 - x * t / pi for x in X], color=ORANGE, lw=2.2)
b.plot(list(K), [(1 + cos(k * t)) / 2 for k in K], "o", ms=10, color=BLUE)
b.text(1.55, .87, "by height: the order never shows", color=BLUE); b.text(.12, .62, "by arc: the order shows", color=ORANGE)
b.set_xticks(list(K)); b.set_yticks([0, .5, 1], ["never", "half", "always"]); b.set_xlabel("tilts between the question here and the strand", color=GREY); b.set_title("How often the answer is yes", fontsize=12, loc="left"); b.set_ylim(-.03, 1.06)
for s in ("top", "right"): b.spines[s].set_visible(False)
for s in ("left", "bottom"): b.spines[s].set_color(LINE)
b.tick_params(colors=GREY, length=0); fig.tight_layout(w_pad=3); save_small(fig, os.path.join(here, "figures/ha1_height.png"), dpi=125)
