"""3.3.3.4.32 figures. ms1: one strand more in a cell, and nobody can see it. ms2: motion over the count, if a crowd draws no more and if it doubles. ms3: what comes over between two uneven cells of the page before."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 16, "text.color": INK})
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures")


def save(fig, name):
    assert not (bad := overlapping_words(fig)), bad
    save_small(fig, os.path.join(here, "figures", name), dpi=105)


def bare(ax):
    for side in ("top", "right"): ax.spines[side].set_visible(False)
    for side in ("left", "bottom"): ax.spines[side].set_color(PALE)
    ax.tick_params(length=0, labelcolor=GREY, labelsize=13)


# ms1
fig, ax = plt.subplots(figsize=(10, 6.6)); fig.subplots_adjust(left=.02, right=.98, top=.8, bottom=.02); ax.set_aspect("equal"); ax.axis("off"); t = np.linspace(0, 2 * np.pi, 200)
def cell(x, y, own, angle, extra=False):
    ax.plot(x + np.cos(t), y + np.sin(t), color=PALE, lw=2.5); ax.annotate("", (x + .92 * np.sin(angle), y + .92 * np.cos(angle)), (x, y), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=3, shrinkA=0, shrinkB=0, mutation_scale=16))
    for j in range(own): ax.plot(x - .5 + .33 * j, y - .45, "o", color=INK, ms=10)
    if extra: ax.plot(x - .5 + .33 * own, y - .45, "o", color=BLUE, ms=12)
before, after = (3, 3, 2), (3, 2, 3); angles = (.5, -.2, .9)
for row, (y, extra) in enumerate(((2.9, False), (0, True))):
    for i, x in enumerate((0, 2.35, 4.7)): cell(x, y, before[i], angles[i], extra and i == 0)
    for i, x in enumerate((9.2, 11.55, 13.9)): cell(x, y, after[i], angles[i] + .35, extra and i == 0)
    ax.annotate("", (7.9, y), (6, y), arrowprops=dict(arrowstyle="-|>", color=INK, lw=2.2, mutation_scale=18)); ax.text(6.95, y + .22, "a tick", ha="center", fontsize=14)
    ax.text(2.35, y - 1.45, ("eight strands", "nine: one stands by")[row], ha="center", color=BLUE if row else GREY); ax.text(11.55, y - 1.45, ("eight strands", "nine: so it still stands there")[row], ha="center", color=BLUE if row else GREY)
ax.set_xlim(-1.2, 15.1); ax.set_ylim(-1.8, 4.1); fig.text(.03, .93, "One strand more, and nobody can see it", fontsize=20)
fig.text(.03, .845, "A cell shows its neighbours where its hand stands, and not how many strands are in it. So they do as\nbefore. The total is kept, so the one more is still in its own cell, and it drew nobody along.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "ms1_one_strand_more.png")

# ms2
fig, axes = plt.subplots(1, 2, figsize=(10, 5.8)); fig.subplots_adjust(left=.07, right=.98, top=.69, bottom=.15, wspace=.14)
for ax, stops, words, motion in zip(axes, (list(range(9)), [0, 1, 3, 7]), ("The same gap brings one strand,\nwhoever stands by", "The same gap doubles the crowd,\nand one more"), (lambda n: n, checks["doublings"])):
    n = np.arange(9); m = [motion(int(k)) for k in n]; ax.plot(n, m, "o", color=INK, ms=8, zorder=3, clip_on=False)
    for a, b in zip(stops, stops[1:]): ax.plot([a, b, b], [motion(a), motion(a), motion(b)], color=ORANGE, lw=2.6, zorder=2)
    bare(ax); ax.set_xlim(-.3, 8.3); ax.set_ylim(-.3, 8.4); ax.set_xticks(n); ax.set_yticks([0, 2, 4, 6, 8]); ax.set_title(words, fontsize=15, loc="left", linespacing=1.3); ax.set_xlabel("strands in the cell", color=GREY, fontsize=14)
axes[0].set_ylabel("marks of motion a tick", color=GREY, fontsize=14); fig.text(.03, .935, "The same gap always adds the same motion", fontsize=20)
fig.text(.03, .87, "Orange: one gap, tick after tick. If it brings one strand each time, every strand is one step of motion.", color=GREY, fontsize=14)
save(fig, "ms2_motion_over_the_count.png")

# ms3
fig, ax = plt.subplots(figsize=(8, 6)); fig.subplots_adjust(left=.12, right=.96, top=.77, bottom=.14); u = np.linspace(0, 1, 300)
ax.plot([0, 1], [1, 1], color=GREY, lw=2, ls=(0, (5, 4))); ax.plot(u, np.sqrt(1 - u ** 2), color=PALE, lw=7, solid_capstyle="round"); ax.plot(checks["uneven"], checks["drawn"], "o", color=BLUE, ms=11, clip_on=False, zorder=3)
bare(ax); ax.set_xlim(0, 1.02); ax.set_ylim(0, 1.1); ax.set_xticks([0, .5, 1]); ax.set_xticklabels(["even", "half", "all in one"], va="top"); ax.tick_params(axis="x", pad=12); ax.set_yticks([0, 1]); ax.set_yticklabels(["none", "as if\neven"])
ax.text(.98, 1.03, "a clock whose crowd draws no more", ha="right", color=GREY, fontsize=14); ax.text(.1, .55, "200 strands of the\npage before: a\nquarter circle", color=BLUE, linespacing=1.3); ax.set_xlabel("how uneven the two cells are", color=GREY, fontsize=14)
fig.text(.03, .93, "A slow clock can't tell the difference", fontsize=20); fig.text(.03, .845, "How much one and the same gap brings over. The more uneven the cells,\nthe faster the clock between them runs.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "ms3_uneven_cells.png")
