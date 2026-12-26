"""3.3.3.4.33 figures. sf1: a crowd's average hand and the ring it can't leave, tick by tick. sf2: the limit against the runs, from an upright start and from one radian. sf3: how many strands the limit asks for, and how many are enough."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 16, "text.color": INK})
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures"); crowd_run, tick_by_tick, limit = checks["crowd_run"], checks["tick_by_tick"], checks["limit"]


def save(fig, name):
    assert not (bad := overlapping_words(fig)), bad
    save_small(fig, os.path.join(here, "figures", name), dpi=105)


def bare(ax):
    for side in ("top", "right"): ax.spines[side].set_visible(False)
    for side in ("left", "bottom"): ax.spines[side].set_color(PALE)
    ax.tick_params(length=0, labelcolor=GREY, labelsize=13)


# sf1: the clock's own hands, worked out again for the drawing
STRENGTH, RATE, STRANDS, START = .04, .6, 2000, 2.
off, miss, turned, long = crowd_run(STRANDS, STRENGTH, RATE, 6, START); reach = tick_by_tick(STRANDS, STRENGTH, RATE, 6); gap, pace, gaps = START, 0., []
for _ in range(7): gaps.append(gap); pace -= STRENGTH * np.sin(gap); gap += pace
fig, axes = plt.subplots(1, 4, figsize=(12, 4.6)); fig.subplots_adjust(left=.01, right=.99, top=.74, bottom=.02, wspace=.02); t = np.linspace(0, 2 * np.pi, 200)
for ax, tick in zip(axes, (0, 2, 4, 6)):
    a = gaps[tick]; tip = np.array([np.sin(a), np.cos(a)]); ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.45, 1.75); ax.set_ylim(-1.35, 1.25)
    ax.plot(np.cos(t), np.sin(t), color=PALE, lw=2); ax.fill(tip[0] + reach[tick] * np.cos(t), tip[1] + reach[tick] * np.sin(t), color=ORANGE, alpha=.16, lw=0); ax.plot(tip[0] + reach[tick] * np.cos(t), tip[1] + reach[tick] * np.sin(t), color=ORANGE, lw=2)
    mean = long[tick] * np.array([np.sin(a - turned[tick]), np.cos(a - turned[tick])]); ax.plot([0, tip[0]], [0, tip[1]], color=GREY, lw=6, solid_capstyle="round", alpha=.55); ax.annotate("", mean, (0, 0), arrowprops=dict(arrowstyle="-|>", color=BLUE, lw=2.6, shrinkA=0, shrinkB=0, mutation_scale=17))
    ax.text(.15, -1.33, "start" if tick == 0 else f"after {tick} ticks", ha="center", color=GREY)
fig.text(.03, .91, "A crowd's hand can't leave the ring", fontsize=20); fig.text(.03, .79, f"Grey: the clock's hand. Blue: the average hand of {STRANDS} strands. Orange: the limit, proved for any\nnumber of strands, any rate and any number of ticks. It grows at each tick.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "sf1_the_ring.png")

# sf2
fig, axes = plt.subplots(1, 2, figsize=(11, 6), sharey=True); fig.subplots_adjust(left=.09, right=.98, top=.72, bottom=.13, wspace=.08); ticks = np.arange(13); lines = [limit(2000, .04, 1., i) for i in ticks]; steps = tick_by_tick(2000, .04, 1., 12)
for ax, angle, words in zip(axes, (np.pi, 1.), ("The clock starts upright", "The clock starts one radian over, and swings")):
    run = crowd_run(2000, .04, 1., 12, angle); ax.plot(ticks, lines, color=ORANGE, lw=2.6); ax.plot(ticks, steps, color=ORANGE, lw=2.6, ls=(0, (4, 3))); ax.plot(ticks, run[0], "o-", color=BLUE, lw=2.2, ms=7)
    ax.set_yscale("log"); bare(ax); ax.set_ylim(.015, 4); ax.set_xticks([0, 4, 8, 12]); ax.set_xlabel("ticks", color=GREY, fontsize=14); ax.set_title(words, fontsize=15, loc="left"); ax.set_yticks([.1, 1]); ax.set_yticklabels(["a tenth", "as long as\nthe hand"]); ax.minorticks_off()
for ax in axes: ax.text(.2, 1.35, "the limit in one line\n(dashed: tick by tick)", color=ORANGE, fontsize=14, linespacing=1.3); ax.text(6.3, .1, "2000 strands", color=BLUE, fontsize=14)
fig.text(.03, .93, "Sharp for one start, loose for the other", fontsize=20); fig.text(.03, .845, "How far the pages are from the clock's hand. One limit has to serve both starts. Upright, everything small\ngrows, and the crowd stays close under it. A clock that swings takes most of the growth back.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "sf2_two_starts.png")

# sf3
fig, ax = plt.subplots(figsize=(9, 6)); fig.subplots_adjust(left=.17, right=.95, top=.76, bottom=.14); t = list(checks["asked"])
ax.plot(t, list(checks["asked"].values()), "o-", color=ORANGE, lw=2.6, ms=9); ax.plot(t, list(checks["enough"].values()), "o-", color=BLUE, lw=2.6, ms=9); ax.axvline(32, color=PALE, lw=2, zorder=0)
ax.set_yscale("log"); bare(ax); ax.minorticks_off(); ax.set_yticks([10, 1e6, 1e12, 1e18]); ax.set_yticklabels(["ten", "a million", "a million\nmillion", "a million\nmillion million"]); ax.set_ylim(2, 1e21); ax.set_xlim(0, 63); ax.set_xticks(t); ax.set_xlabel("ticks", color=GREY, fontsize=14)
ax.text(38, 1e10, "what the limit\nasks for", color=ORANGE, linespacing=1.3); ax.text(38, 400, "enough in the runs", color=BLUE); ax.text(31, 1.5e19, "one full swing", color=GREY, fontsize=14, ha="right")
fig.text(.03, .93, "For a clock that swings, the limit asks for far too many", fontsize=20); fig.text(.03, .85, "How many strands keep the average hand within a quarter radian of the clock's.\nStrength 0.04, from one radian apart, each point at its best rate.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "sf3_how_many_strands.png")
