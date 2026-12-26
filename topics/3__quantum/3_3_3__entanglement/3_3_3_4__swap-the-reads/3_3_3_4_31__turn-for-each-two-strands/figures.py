"""3.3.3.4.31 figures. tt1: the marks over the count, for a meeting, for pairs and for items of the record. tt2: two crowds and one turn for each pick. tt3: strands standing by set a clock going, and nothing else. tt4: which rule gives the clock net."""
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


def arrow(ax, a, b, color, lw=3): ax.annotate("", (b.real, b.imag), (a.real, a.imag), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=16))


# tt1
fig, axes = plt.subplots(1, 3, figsize=(10, 5.4)); fig.subplots_adjust(left=.03, right=.98, top=.7, bottom=.19, wspace=.12); n = np.arange(7)
for ax, y, name, words in zip(axes, (2 * n, n * (n - 1) / 2, np.array([checks["items"](1, int(j)) for j in n]) / 4), ("Strands that only meet", "A turn for each pair", "A turn for each item"), ("a straight line:\nno turn for two", "one bend everywhere:\nthe same for each two", "a bend that doubles\n(a quarter as high here)")):
    ax.plot(n, y, color=PALE, lw=2, zorder=1); ax.vlines(n, 0, y, color=PALE, lw=2); ax.plot(n, y, "o", color=BLUE if "pair" in name else INK, ms=9, zorder=2, clip_on=False)
    for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
    ax.set_ylim(0, 16.5); ax.set_xlim(-.4, 6.4); ax.set_yticks([]); ax.set_xticks(n); ax.tick_params(length=0, labelcolor=GREY, labelsize=13); ax.set_title(name, fontsize=16, loc="left"); ax.text(0, 15.8, words, color=GREY, fontsize=13.5, va="top", linespacing=1.3)
axes[1].set_xlabel("strands in the cell", color=GREY); fig.text(.03, .925, "The turn for two is the bend", fontsize=20)
fig.text(.03, .835, "How far a page is turned at each tick, over how many strands stand in the cell. A cell's own zero can lift\nand tilt the line. It can't bend it.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "tt1_the_bend.png")

# tt2
fig, ax = plt.subplots(figsize=(8, 5.6)); fig.subplots_adjust(left=.02, right=.98, top=.8, bottom=.02); ax.set_aspect("equal"); ax.axis("off")
for i in range(4): ax.plot(i, 3.2, "o", color=INK, ms=17)
for j in range(3): ax.plot(-1.15, 2 - j, "o", color=BLUE, ms=17)
for i in range(4):
    for j in range(3): ax.add_patch(plt.Rectangle((i - .4, 2 - j - .4), .8, .8, color=ORANGE, alpha=.85, lw=0))
ax.text(4.1, 3.2, "four strands were here", va="center"); ax.text(4.1, 1, "twelve picks of one\nfrom either: one small\nturn for each", va="center", color=ORANGE, linespacing=1.35); ax.text(-1.3, -.95, "three come in", color=BLUE, va="center")
ax.set_xlim(-1.6, 8.2); ax.set_ylim(-1.3, 3.7); fig.text(.03, .925, "One turn for each pair pick", fontsize=20); fig.text(.03, .85, "What two crowds get together beyond what each had alone.", color=GREY, fontsize=14)
save(fig, "tt2_pair_picks.png")

# tt3
fig, axes = plt.subplots(2, 4, figsize=(10, 6)); fig.subplots_adjust(left=.02, right=.98, top=.78, bottom=.12, hspace=.08, wspace=.05); t = np.linspace(0, 2 * np.pi, 200)
for by, (top, low) in enumerate(axes.T):
    top.set_aspect("equal"); top.axis("off"); low.set_aspect("equal"); low.axis("off"); top.plot(np.cos(t), np.sin(t), color=PALE, lw=2)
    for j in range(3): top.plot(-.55 + .55 * j, .35, "o", color=INK, ms=11)
    for j in range(by): top.plot(-.55 + .55 * j, -.35, "o", color=BLUE, ms=11)
    low.plot(np.cos(t), np.sin(t), color=PALE, lw=2); arrow(low, 0j, 1j, GREY, 2.2); rate = np.radians(32) * by
    arrow(low, 0j, 1j * np.exp(-1j * rate), BLUE, 3.6)
    if by: s = np.linspace(0, rate, 60); low.plot(.5 * np.sin(s), .5 * np.cos(s), color=ORANGE, lw=2.6)
    for ax in (top, low): ax.set_xlim(-1.5, 1.5); ax.set_ylim(-1.15, 1.15)
    low.text(0, -1.4, ("none stand by", "one stands by", "two", "three")[by], ha="center", clip_on=False)
fig.text(.03, .935, "Strands that stand by set the clock's own zero going", fontsize=20)
fig.text(.03, .855, "Blue: strands that stand by. The clock runs on by one more step a tick for each, and nothing else shows.", color=GREY, fontsize=14)
save(fig, "tt3_standing_by.png")

# tt4
fig, axes = plt.subplots(3, 1, figsize=(8, 9.2), sharex=True); fig.subplots_adjust(left=.03, right=.95, top=.83, bottom=.07, hspace=.3); net = checks["net"](checks["pull"], checks["ticks"], 1.)
for ax, name, words in zip(axes, ("pairs", "alone", "items"), ("a turn for each pair", "a turn for each strand alone", "a turn for each item of the record")):
    ax.plot(net, color=PALE, lw=7, solid_capstyle="round"); ax.plot(np.unwrap(np.angle(checks["runs"][name])), color=BLUE, lw=2.2); ax.set_title(words, loc="left", fontsize=15, color=GREY)
    ax.set_yticks([]); ax.tick_params(length=0, labelcolor=GREY); ax.set_xlim(0, 60)
    for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
axes[-1].set_xlabel("ticks", color=GREY); fig.text(.03, .955, "Which turn gives the clock net?", fontsize=20)
fig.text(.03, .9, "The gap between two cells with 320 strands. Grey: the clock net.\nBlue: the average hand.", color=GREY, fontsize=14, va="center", linespacing=1.3)
save(fig, "tt4_which_turn.png")
