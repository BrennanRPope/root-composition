"""3.3.3.4.18 figure: the pair's four cells; two ticks apart against one shared tick on the dial; the tie as the two stay together."""
import os, sys, pathlib, math, json
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Wedge
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, GREEN, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#4d7d2b", "#d8d8d8"
plt.rcParams.update({"font.size": 12, "text.color": INK, "axes.edgecolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig = plt.figure(figsize=(13, 8.4)); g = fig.add_gridspec(2, 12, height_ratios=(1.5, 1), hspace=.3, wspace=.5)
a = fig.add_subplot(g[0, :5]); a.set_title("One record: a cell for each way both can stand", loc="left", fontsize=13)
P = {(0, 0): (0, 2), (1, 0): (2.6, 2), (0, 1): (0, 0), (1, 1): (2.6, 0)}; W = ("here", "there")
for p, q, c in (((0, 0), (1, 0), BLUE), ((0, 1), (1, 1), BLUE), ((0, 0), (0, 1), ORANGE), ((1, 0), (1, 1), ORANGE)): a.plot(*zip(P[p], P[q]), color=c, lw=4, zorder=0)
for k, (x, y) in P.items():
    a.add_patch(Circle((x, y), .5, fc="white", ec=GREY, lw=1.6)); a.text(x, y + .16, W[k[0]], ha="center", va="center", color=BLUE, fontsize=11); a.text(x, y - .16, W[k[1]], ha="center", va="center", color=ORANGE, fontsize=11)
a.text(1.3, 1.86, "first strand\nmoves", ha="center", va="top", color=BLUE); a.text(-.14, 1, "second strand\nmoves", ha="right", va="center", color=ORANGE)
a.set_xlim(-1.7, 3.3); a.set_ylim(-.7, 2.75); a.set_aspect("equal"); a.axis("off")
t, s = math.degrees(math.acos(.8)), math.degrees(math.acos(.6))
a = fig.add_subplot(g[0, 5:]); a.set_title("How far the hand for both of them turns, strength 1/10 each", loc="left", fontsize=13)
def ray(cx, d, c, lw=3.4, r=1): a.annotate("", (cx + r * math.cos(math.radians(d)), r * math.sin(math.radians(d))), (cx, 0), arrowprops=dict(arrowstyle="-|>", color=c, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=15))
for cx in (0, 2.1): a.add_patch(Wedge((cx, 0), 1, 0, 90, fc="#f6f6f6", ec=SOFT, lw=1.5))
a.add_patch(Wedge((0, 0), .55, 0, t, fc=BLUE, alpha=.35, ec="none")); a.add_patch(Wedge((0, 0), .55, t, 2 * t, fc=ORANGE, alpha=.35, ec="none")); ray(0, 2 * t, INK)
a.text(.62 * math.cos(math.radians(t / 2)), .62 * math.sin(math.radians(t / 2)), "first", color=BLUE, va="center", fontsize=11); a.text(.62 * math.cos(math.radians(1.5 * t)), .62 * math.sin(math.radians(1.5 * t)), "second", color=ORANGE, va="center", fontsize=11)
[a.text(.38 * math.cos(math.radians(d)), .38 * math.sin(math.radians(d)), "37°", ha="center", va="center", fontsize=11) for d in (t / 2, 1.5 * t)]
a.text(.5, -.1, "two births apart: two ticks,\none turn on top of the other, 74°", ha="center", va="top")
a.add_patch(Wedge((2.1, 0), .97, s, 2 * t, fc=GREEN, alpha=.4, ec="none")); ray(2.1, s, INK); a.plot([2.1, 2.1 + math.cos(math.radians(2 * t))], [0, math.sin(math.radians(2 * t))], color=GREY, ls="--", lw=1.6)
a.text(2.1 + 1.05 * math.cos(math.radians((s + 2 * t) / 2)), 1.05 * math.sin(math.radians((s + 2 * t) / 2)), "the gap is the tie", color=GREEN, fontsize=13)
a.text(2.6, -.1, "one shared birth: one tick\nby both pulls at once, 53°", ha="center", va="top"); a.set_xlim(-.25, 3.7); a.set_ylim(-.5, 1.12); a.set_aspect("equal"); a.axis("off")
a = fig.add_subplot(g[1, :]); r = json.load(open(os.path.join(here, "results.json")))["tie_after_ticks_at_one_tenth"]; n = len(r)
a.bar(range(1, n + 1), r, .72, color=GREEN); a.set_title("The longer the two stay together, the stronger the tie, until it loosens again", loc="left", fontsize=13)
for k in (1, 9): a.text(k, r[k - 1] + .03, f"{r[k-1]:.2f}" if k == 1 else f"{r[k-1]:.3f}", ha="center")
a.set_xlabel("ticks shared, strength 1/10 each", color=GREY); a.set_ylabel("tie, 1 = as tied as can be", color=GREY); a.set_xticks(range(1, n + 1)); a.set_yticks([0, .5, 1]); a.set_ylim(0, 1.13); a.set_xlim(.4, n + .6)
for e in ("top", "right"): a.spines[e].set_visible(False)
save_small(fig, os.path.join(here, "figures/ot1_one_tick_for_two.png"), dpi=115, bbox_inches="tight")
