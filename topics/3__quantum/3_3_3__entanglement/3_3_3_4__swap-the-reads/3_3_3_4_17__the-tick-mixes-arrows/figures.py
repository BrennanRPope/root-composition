"""3.3.3.4.17 figure: the tick of two neighbouring cells, read as two hands; what stays, what crosses, and the odds tick after tick."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#d8d8d8"
plt.rcParams.update({"font.size": 12, "text.color": INK, "axes.edgecolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig = plt.figure(figsize=(13, 8)); g = fig.add_gridspec(2, 12, height_ratios=(1.25, 1), hspace=.32, wspace=.6)
def arrow(a, x, y, c, lw=3, **k): a.annotate("", y, x, arrowprops=dict(arrowstyle="-|>", color=c, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=16, **k))
# the tick
a = fig.add_subplot(g[0, :5]); a.set_title("One tick of two neighbouring cells", loc="left", fontsize=13)
x, y = (1.0, 3.2), (1.7, 2.45); z = tuple(2 * y[i] - x[i] + .4 * (y[1 - i] - y[i]) for i in (0, 1))
for i, (c, w) in enumerate(((BLUE, "here"), (ORANGE, "there"))):
    p = 3 * i; a.plot([p, p], [.4, 3.6], color=SOFT, lw=9, solid_capstyle="round", zorder=0)
    for v, n, f in ((x, "before", "white"), (y, "now", c), (z, "next", INK)):
        a.plot(p, v[i], "o", ms=13, mfc=f, mec=c if f != INK else INK, mew=2.4); a.text(p + (-.28 if i == 0 else .28), v[i], n, ha="right" if i == 0 else "left", va="center", color=GREY)
    a.text(p, .02, w, ha="center", va="top", color=c, fontsize=14)
arrow(a, (.35, y[0]), (1.25, y[0] + .32), GREY, 2); arrow(a, (2.65, y[1]), (1.75, y[1] - .32), GREY, 2); a.text(1.5, 2.95, "each is pulled\ntoward the other", ha="center", color=GREY)
a.set_xlim(-1.3, 4.3); a.set_ylim(-.5, 3.8); a.axis("off")
# the hands
a = fig.add_subplot(g[0, 5:]); a.set_title("Read as two hands: a strand that stood here, one tick later (strength 1/5)", loc="left", fontsize=13)
def hand(cx, v, c, name, below):
    a.add_patch(Circle((cx, 0), 1, fc="#f6f6f6", ec=SOFT, lw=1.5)); a.plot([cx - 1, cx + 1], [0, 0], color=SOFT, lw=1); a.plot([cx, cx], [-1, 1], color=SOFT, lw=1)
    if v != (0, 0): arrow(a, (cx, 0), (cx + v[0], v[1]), c, 4)
    else: a.plot(cx, 0, "o", color=c, ms=7)
    a.text(cx, 1.12, name, ha="center", color=c); a.text(cx, -1.15, below, ha="center", va="top", color=INK)
hand(0, (1, 0), BLUE, "here", "all of it"); hand(2.4, (0, 0), ORANGE, "there", "nothing")
hand(6.1, (.8, .4), BLUE, "here", "4/5 stays"); hand(8.5, (.2, -.4), ORANGE, "there", "1/5 crosses")
arrow(a, (3.75, 0), (4.75, 0), INK, 2.4); a.text(4.25, .16, "tick", ha="center")
a.text(4.25, -2.0, "squares of the hands: 4/5 + 1/5 = 1. The crossing share is the pull's strength.", ha="center", color=GREY)
a.set_xlim(-1.2, 9.7); a.set_ylim(-2.2, 1.5); a.set_aspect("equal"); a.axis("off")
# tick after tick
a = fig.add_subplot(g[1, :]); v = [(1, 0), (0, 0)]; hs = []
for T in range(16):
    hs.append(v[0][0] ** 2 + v[0][1] ** 2); (p, q), (r, s) = v
    v = [(.8 * p - .4 * q + .2 * r + .4 * s, .8 * q + .4 * p + .2 * s - .4 * r), (.8 * r - .4 * s + .2 * p + .4 * q, .8 * s + .4 * r + .2 * q - .4 * p)]
a.bar(range(16), hs, .72, color=BLUE, edgecolor="white", linewidth=1.5); a.bar(range(16), [1 - h for h in hs], .72, bottom=hs, color=ORANGE, edgecolor="white", linewidth=1.5)
a.set_title("Tick after tick, unread: the odds swing between the two cells instead of settling at half and half", loc="left", fontsize=13)
a.text(0, .5, "here", color="white", ha="center", va="center"); a.text(3, .5, "there", color="white", ha="center", va="center")
a.set_xlabel("ticks since the strand stood here", color=GREY); a.set_ylabel("odds of finding it", color=GREY); a.set_xticks(range(16)); a.set_yticks([0, .5, 1]); a.set_xlim(-.6, 15.6); a.set_ylim(0, 1)
for s in ("top", "right"): a.spines[s].set_visible(False)
save_small(fig, os.path.join(here, "figures/tm1_two_hands.png"), dpi=115, bbox_inches="tight")
