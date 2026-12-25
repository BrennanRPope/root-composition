"""3.3.3.4.11 figure: the two halves of the score as the legs of a right triangle in a circle of radius 2."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, LINE, BLUE, ORANGE = "#191919", "#666666", "#bbbbbb", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 11, "text.color": INK})
D = json.load(open(os.path.join(here, "results.json")))["dots"]; fig, a = plt.subplots(figsize=(11.5, 7))
a.add_patch(plt.Circle((0, 0), 2, fc="#eaf2fc", ec=BLUE, lw=2)); a.plot([0, 2, 2], [2, 2, 0], color=LINE, lw=1.5)
r = 2 * 2 ** .5; a.plot([0, 2], [2, 0], color=GREY, lw=1.3, ls=(0, (4, 3))); a.plot([r - 2.13, 2.13], [2.13, r - 2.13], color=GREY, lw=1.3)
for hidden, c, z in ((True, BLUE, 3), (False, None, 2)):
    P = [(x, y) for x, y, same in D if same is hidden and x > 0 and y > 0]
    if hidden: a.plot(*zip(*P), "o", ms=4.5, color=BLUE, zorder=z)
    else:
        out = [p for p in P if p[0] ** 2 + p[1] ** 2 > 4]; ins = [p for p in P if p[0] ** 2 + p[1] ** 2 <= 4]; a.plot(*zip(*out), "o", ms=5.5, color=ORANGE, zorder=4); a.plot(*zip(*ins), "o", ms=3, color=LINE, zorder=2)
q = 239 / 169; a.plot([0, q, q], [q, q, 0], color=INK, lw=1); a.plot([0, q], [0, q], color=INK, lw=1.2); a.plot([q], [q], "o", ms=9, color=INK, zorder=5); a.annotate("quantum theory's pair,\n478/169, about 2.83", (q, q), (2.45, 1.28), va="center", arrowprops=dict(arrowstyle="-", color=INK, lw=1))
a.plot([2], [2], "s", ms=9, color=ORANGE, zorder=5); a.text(2.1, 2.02, "score 4", va="center", color=ORANGE)
a.text(2.45, .86, "inside the circle the order can stay hidden", color=BLUE); a.text(2.45, 1.68, "outside it, the order shows", color=ORANGE); a.text(2.45, .5, "small grey: the order shows here too", color=GREY); a.text(2.45, .14, "dashed: Bell's score of 2", color=GREY)
a.set_xlim(-.05, 4.05); a.set_ylim(-.05, 2.25); a.set_aspect("equal"); a.set_xticks([0, 1, 2]); a.set_yticks([0, 1, 2]); a.set_xlabel("half of the score, first far question", color=GREY, x=.25); a.set_ylabel("the other half", color=GREY)
for s in a.spines.values(): s.set_visible(False)
a.tick_params(colors=GREY, length=0); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/pc1_circle.png"), dpi=125)
