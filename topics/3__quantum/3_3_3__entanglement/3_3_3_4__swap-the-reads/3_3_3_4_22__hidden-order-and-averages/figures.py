"""3.3.3.4.22 figures. ha1: a run with two possible gaps, on a straight and on a bent pull: the pull of the average against the average of the pulls. ha2: the runs that two far readings leave, as points in the plane of the two gaps."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#e4e4e4"
plt.rcParams.update({"font.size": 16, "text.color": INK})
fig = plt.figure(figsize=(8.6, 10.2)); g = fig.add_gridspec(2, 1, left=.04, right=.97, top=.95, bottom=.03, hspace=.2)
def panel(k, title, pull, color, say):
    a = fig.add_subplot(g[k]); a.set_title(title, loc="left", fontsize=19); t = np.linspace(.4, 5.25, 200); lo, hi, mid = 1, 5, 3; chord = (pull(lo) + pull(hi)) / 2
    a.plot(t, pull(t), color=color, lw=4, zorder=2); a.plot([lo, hi], [pull(lo), pull(hi)], "--", color=GREY, lw=2, zorder=1)
    for x in (lo, mid, hi): a.plot([x, x], [0, pull(x)], color=SOFT, lw=3, zorder=0)
    for x in (lo, hi): a.plot(x, pull(x), "o", ms=13, color=GREY, zorder=4)
    if abs(chord - pull(mid)) > .05: a.plot([mid, mid], [pull(mid), chord], color=ORANGE, lw=9, zorder=3, solid_capstyle="butt"); a.plot(mid, chord, "o", ms=17, color="white", mec=INK, mew=2.5, zorder=5)
    a.plot(mid, pull(mid), "o", ms=17, color=INK, zorder=5)
    for x, n in ((lo, "one gap"), (mid, "average"), (hi, "the other")): a.text(x, -.3, n, ha="center", va="center", color=GREY)
    a.text(5.85, 1.95, say, va="center", linespacing=1.4); a.set_xlim(0, 7.95); a.set_ylim(-.55, 4.1); a.axis("off")
panel(0, "A straight pull: one answer", lambda x: .4 + .6 * x, BLUE, "Average first\nor pull first:\nthe same.")
panel(1, "A bent pull: two answers", lambda x: .12 + .148 * x ** 2, ORANGE, "Filled: pull on\nthe average.\nOpen: average\nthe pulls.")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/ha1_average_first_or_pull_first.png"), dpi=105)

fig = plt.figure(figsize=(8.6, 7.4))
def plane(left, title, say, tied):
    a = fig.add_axes([left, .27, .46, .6]); a.set_title(title, fontsize=17); a.set_aspect("equal")
    a.plot([-1.6, 1.6], [0, 0], color=SOFT, lw=2, zorder=0); a.plot([0, 0], [-1.6, 1.6], color=SOFT, lw=2, zorder=0)
    a.text(0, -1.95, "left gap", ha="center", va="center", color=GREY); a.text(-1.95, 0, "right gap", ha="center", va="center", color=GREY, rotation=90)
    for x, y in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        if tied and x == y: a.plot(x, y, "o", ms=15, color="white", mec=GREY, mew=2, zorder=3)
        else: a.plot(x, y, "o", ms=17, color=BLUE, zorder=3)
    if tied: a.plot([-1, 1], [-1, 1], color=ORANGE, lw=3, zorder=1); a.plot([-.13, .13], [.13, -.13], "o", ms=17, color=ORANGE, zorder=4)
    a.set_xlim(-2.2, 1.8); a.set_ylim(-2.2, 1.8); a.axis("off"); fig.text(left + .24, .15, say, ha="center", va="center", linespacing=1.4)
plane(.02, "Far cell read one way", "Four runs, each with\ndefinite neighbours", False)
plane(.51, "Far cell read the other way", "Two runs keep two\npossibilities; their average\nis in the middle", True)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/ha2_what_a_far_reading_leaves.png"), dpi=105)
