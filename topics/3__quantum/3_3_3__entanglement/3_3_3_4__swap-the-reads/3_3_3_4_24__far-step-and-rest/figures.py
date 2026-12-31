"""3.3.3.4.24 figures. fr1: one result with two halves, each far step drawn with its weights and what it leaves of a rest. fr2: what rests on 2.11 by itself, and on the one result under 2.11 and 2.16, for relativity and for quantum theory. fr3: which amounts of two far pages the reading *a far step that adds* allows, before Dec 31, 2026 and since."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#eef2f7"
plt.rcParams.update({"font.size": 16, "text.color": INK})


def arrow(ax, p, q, c, lw=4): ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=c, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=24), zorder=3)
def words(ax, x, y, s, **k): ax.text(x, y, s, va="center", **{"ha": "center", **k})


# fr1: the two halves over the one result
fig = plt.figure(figsize=(8.4, 13)); g = fig.add_gridspec(3, 1, height_ratios=(1, 1, .62), left=.03, right=.97, top=.965, bottom=.015, hspace=.13)
a, b, c = (fig.add_subplot(g[i]) for i in range(3))
for ax, t, h in ((a, "The readings half: a far clock coasts", 5.6), (b, "The arrows half: two far pages are added", 5.6), (c, "The one result under both", 3.5)):
    ax.set_xlim(0, 10); ax.set_ylim(0, h); ax.axis("off"); ax.set_title(t, loc="left", fontsize=20)
a.plot([.6, 9.4], [3.4, 3.4], color=GREY, lw=2, zorder=1)
for x, s in ((1.5, "before"), (4.5, "now"), (7.5, "next")):
    a.plot(x, 3.4, "o", ms=20, color=BLUE, zorder=4); words(a, x, 2.7, s)
arrow(a, (1.7, 4.0), (4.3, 4.0), BLUE); arrow(a, (4.7, 4.0), (7.3, 4.0), BLUE); words(a, 4.5, 4.7, "the same step again", color=BLUE)
words(a, .4, 1.6, "next is 2 parts now, less 1 part before:  2 \u2212 1 = 1", ha="left")
words(a, .4, .8, "The parts make one whole. A rest may stay.", ha="left", color=ORANGE, fontweight="bold")
arrow(b, (.8, 3.0), (2.3, 4.6), BLUE); words(b, 3.1, 3.7, "+", fontsize=26); arrow(b, (3.8, 4.1), (5.3, 3.3), GREY); words(b, 6.1, 3.7, "=", fontsize=26); arrow(b, (6.6, 3.3), (9.6, 4.1), INK, 5)
words(b, .4, 1.6, "the sum is 1 part of each page:  1 + 1 = 2", ha="left")
words(b, .4, .8, "The parts make two. A rest would show twice.", ha="left", color=ORANGE, fontweight="bold")
c.add_patch(FancyBboxPatch((.3, .35), 9.4, 2.7, boxstyle="round,pad=.05,rounding_size=.25", fc=SOFT, ec=BLUE, lw=2))
words(c, 5, 2.35, "Nobody can tell which end went first:"); words(c, 5, 1.65, "the rule here is a rest plus fixed shares,"); words(c, 5, .95, "and the rest needs parts that make one whole")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "fr1_one_result_two_halves.png"), dpi=105); plt.close(fig)

# fr2: the pier and its two banks, for 2.11 by itself and for the one result
fig, axes = plt.subplots(2, 1, figsize=(8.4, 9.2)); fig.subplots_adjust(left=.02, right=.98, top=.93, bottom=.02, hspace=.2)
for ax, title, pier, left, right in ((axes[0], "2.11 by itself", "2.11", ("Relativity", "how the clocks' gap moves"), None), (axes[1], "The one result under 2.11 and 2.16", "the one\nresult", ("Relativity", "how the clocks' gap moves"), ("Quantum", "steps keep right angles"))):
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.6); ax.axis("off"); ax.set_title(title, loc="left", fontsize=20)
    ax.add_patch(FancyBboxPatch((3.9, .5), 2.2, 1.9, boxstyle="round,pad=.05,rounding_size=.15", fc=SOFT, ec=INK, lw=2)); words(ax, 5, 1.45, pier, fontsize=22)
    ax.plot([.2, 5], [2.75, 2.75], color=BLUE, lw=8, solid_capstyle="butt"); words(ax, .2, 3.85, left[0], ha="left", fontweight="bold", color=BLUE); words(ax, .2, 3.25, left[1], ha="left")
    if right:
        ax.plot([5, 9.8], [2.75, 2.75], color=ORANGE, lw=8, solid_capstyle="butt"); words(ax, 9.8, 3.85, right[0], ha="right", fontweight="bold", color=ORANGE); words(ax, 9.8, 3.25, right[1], ha="right")
    else:
        ax.plot([5, 9.8], [2.75, 2.75], color=GREY, lw=3, ls=(0, (2, 2))); words(ax, 9.8, 3.85, "Quantum", ha="right", fontweight="bold", color=GREY); words(ax, 9.8, 3.25, "nothing rests on it yet", ha="right", color=GREY)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "fr2_a_road_from_each_bank.png"), dpi=105); plt.close(fig)

# fr3: the amounts a far step may take, before Dec 31, 2026 and since
fig, axes = plt.subplots(2, 1, figsize=(8.4, 15.6)); fig.subplots_adjust(left=.13, right=.97, top=.965, bottom=.13, hspace=.2)
for ax, title, allowed in ((axes[0], "Until Dec 31, 2026: the sum and the difference", lambda m, n: (m, n) in ((1, 1), (1, -1))), (axes[1], "Since then: any true mix", lambda m, n: m != 0 and n != 0 and m + n != 1)):
    for m in range(-4, 5):
        for n in range(-4, 5): ax.plot(m, n, "o", ms=17 if allowed(m, n) else 8, color=BLUE if allowed(m, n) else "#bdbdbd")
    ax.set(xlim=(-4.6, 4.6), ylim=(-4.6, 4.6), aspect="equal", xticks=(-4, 0, 4), yticks=(-4, 0, 4)); ax.set_title(title, loc="left", fontsize=20, pad=12); ax.tick_params(length=0, colors=GREY)
    for side in ax.spines.values(): side.set_visible(False)
    ax.set_xlabel("how much of page one", color=GREY); ax.set_ylabel("how much of page two", color=GREY)
axes[1].plot(2, -1, "o", ms=24, mfc="none", mec=ORANGE, mew=3)
fig.text(.04, .06, "Blue: what the reading allows. Small: what it leaves out,"); fig.text(.04, .042, "since then only one page alone or exactly one whole.")
fig.text(.04, .018, "Ringed: a clock that coasts, 2 and \u22121, one whole.", color=ORANGE, fontweight="bold")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "fr3_any_true_mix.png"), dpi=90)
