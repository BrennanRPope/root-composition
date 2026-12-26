"""3.3.3.4.29 figures. ax1: with no gap a clock goes on turning, an adding arrow goes straight, a strand's hand stands still. ax2: the lengths wander while the total stays. ax3: the area a hand sweeps changes by the sideways pulls, at every tick."""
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


def hand(ax, z, color, lw=3.5, alpha=1): ax.annotate("", (z.real, z.imag), (0, 0), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, alpha=alpha, shrinkA=0, shrinkB=0, mutation_scale=18))


# ax1: five more ticks from the same two hands, an eighth of a turn apart less a little
rate = np.radians(36); before, now = np.exp(-1j * rate), 1 + 0j
clock = [np.exp(1j * rate * n) for n in range(6)]; straight = [now + n * (now - before) for n in range(6)]
fig, axes = plt.subplots(3, 1, figsize=(8, 12.6), gridspec_kw=dict(height_ratios=(1.25, 1.75, 1.25))); fig.subplots_adjust(left=.02, right=.98, top=.87, bottom=.01, hspace=.08)
for ax, tips, color, name, words in zip(axes, (clock, straight, [now]), (BLUE, ORANGE, INK), ("A clock", "An arrow that adds", "A strand with no mass"), ("goes on turning,\nand keeps its length", "goes on straight,\nand gets longer", "stands still, whatever\nstands across")):
    ax.set_aspect("equal"); ax.axis("off"); t = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(t), np.sin(t), color=PALE, lw=2)
    for n, z in enumerate(tips): hand(ax, z, color, alpha=.35 + .65 * (n + 1) / len(tips))
    if name != "A strand with no mass": hand(ax, before, GREY, 2.5); ax.text(before.real + .06, before.imag - .1, "before", color=GREY, va="top")
    ax.text(3.0, .55, name, fontsize=19, va="bottom"); ax.text(3.0, .42, words, color=GREY, va="top", linespacing=1.35)
    ax.set_xlim(-1.15, 5.6); ax.set_ylim(-1.1, 3.1 if name == "An arrow that adds" else 1.1)
fig.text(.03, .965, "No gap to any neighbour: who goes on turning?", fontsize=20); fig.text(.03, .915, "Five ticks on. The clock and the arrow start with the\nsame two hands.", color=GREY, va="center", linespacing=1.3)
save(fig, "ax1_who_goes_on_turning.png")

# ax2
lengths, totals = checks["lengths"], checks["totals"]; n = np.arange(301)
fig, ax = plt.subplots(figsize=(8, 6.4)); fig.subplots_adjust(left=.1, right=.8, top=.8, bottom=.13)
for j in range(12): ax.plot(n, lengths[:301, j], color=PALE, lw=1.2)
ax.plot(n, lengths[:301, 3], color=BLUE, lw=2.4); ax.plot(n, np.sqrt(totals[:301] / 12), color=INK, lw=3)
ax.set_ylim(.6, 1.35); ax.set_xlim(0, 300); ax.set_yticks((.8, 1, 1.2)); ax.set_xticks((0, 100, 200, 300)); ax.tick_params(length=0, labelcolor=GREY); ax.set_xlabel("ticks", color=GREY)
for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
ax.text(308, 1, "all twelve\ntogether", va="center", linespacing=1.3); ax.text(150, .64, "blue: one hand's length; grey: the other eleven", ha="center", color=GREY, fontsize=14)
fig.text(.03, .93, "The total is held. No clock's length is", fontsize=20); fig.text(.03, .855, "A ring of twelve hands, each with an across part, ticked as a strand.", color=GREY, fontsize=15)
save(fig, "ax2_the_total_is_held.png")

# ax3
x, y = np.concatenate([a[::3, ::3].ravel() for a in checks["sines"][::25]]), np.concatenate([a[::3, ::3].ravel() for a in checks["changes"][::25]])
fig, ax = plt.subplots(figsize=(8, 7.6)); fig.subplots_adjust(left=.06, right=.97, top=.8, bottom=.1); r = 1.05 * np.abs(x).max()
ax.plot((-r, r), (-r, r), color=PALE, lw=2); ax.plot(x, y, "o", color=ORANGE, ms=8, mec="white", mew=.8); ax.axhline(0, color=PALE, lw=1); ax.axvline(0, color=PALE, lw=1)
for side in ax.spines.values(): side.set_visible(False)
ax.set_xticks([]); ax.set_yticks([]); ax.set_aspect("equal"); ax.set_xlabel("the neighbours' sideways pull, added up", color=GREY); ax.set_ylabel("how the swept area changed", color=GREY)
fig.text(.03, .94, "The swept area changes by the sideways pull", fontsize=19); fig.text(.03, .865, "Nine cells of a grid, four neighbours each, at forty of a thousand ticks.\nFor hands of one length the sideways pull is the sine of the gap.", color=GREY, fontsize=15, va="center", linespacing=1.3)
save(fig, "ax3_the_sine_is_felt.png")
