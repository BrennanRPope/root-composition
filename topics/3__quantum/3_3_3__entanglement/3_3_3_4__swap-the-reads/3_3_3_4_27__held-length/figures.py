"""3.3.3.4.27 figures. hl1: a step that reads one hand keeps one length, a step that adds two hands doesn't. hl2: a strand's tick keeps the total of the squares while each cell's share comes and goes. hl3: on a dial only whole slopes close up."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from fractions import Fraction
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE, GREEN = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f", "#1d8a5b"
plt.rcParams.update({"font.size": 16, "text.color": INK})
face = np.array(sorted(((x, y) for x in range(-5, 6) for y in range(-5, 6) if x * x + y * y == 25), key=lambda p: np.arctan2(p[1], p[0])))


def save(fig, name):
    assert not (bad := overlapping_words(fig)), bad
    save_small(fig, os.path.join(here, "figures", name), dpi=105)


def circle(ax, r, **style):
    t = np.linspace(0, 2 * np.pi, 200); ax.plot(r * np.cos(t), r * np.sin(t), **style)


# hl1
fig, axes = plt.subplots(3, 1, figsize=(8, 15), gridspec_kw={"height_ratios": [1, 1, 1]}); fig.subplots_adjust(left=.02, right=.98, top=.96, bottom=.02, hspace=.13)
turned = np.stack([.6 * face[:, 0] - .8 * face[:, 1], .8 * face[:, 0] + .6 * face[:, 1]], 1)
added = (face[:, None] + face[None]).reshape(-1, 2)
for ax, title, words, points, color, r in ((axes[0], "The hands: twelve marks", "Whole-number arrows,\nall of length five.", face, INK, 5), (axes[1], "Read one hand, and turn it", "Twelve answers,\nstill one length.", turned, BLUE, 5), (axes[2], "Read two hands, and add them", "Every pair of hands,\nand the length is\nanything from nought\nto ten.", added, ORANGE, 10)):
    ax.set_aspect("equal"); ax.axis("off"); ax.set_title(title, loc="left", fontsize=20)
    circle(ax, r, color=PALE, lw=1.4)
    if r == 10: circle(ax, 5, color=PALE, lw=1.4)
    for x, y in points: ax.plot((0, x), (0, y), color=color, lw=2 if r == 5 else .6, alpha=1 if r == 5 else .5)
    ax.plot(points[:, 0], points[:, 1], "o", color=color, ms=9 if r == 5 else 6)
    ax.set_xlim(-1.1 * r, 3.1 * r); ax.set_ylim(-1.1 * r, 1.1 * r); ax.text(1.3 * r, .5 * r, words, va="top", linespacing=1.4)
save(fig, "hl1_one_hand_or_two.png")

# hl2
rows = np.array([[float(Fraction(v)) for v in r] for r in json.load(open(os.path.join(here, "results.json")))["cells of W5, tick by tick"]])
shades = ("#1f6fc4", "#a9cbee") * 4
fig, ax = plt.subplots(figsize=(8, 8.6)); fig.subplots_adjust(left=.05, right=.97, top=.86, bottom=.1)
left = np.zeros(len(rows))
for j in range(rows.shape[1]):
    color = ORANGE if j == 2 else shades[j]
    ax.barh(range(len(rows)), rows[:, j], left=left, color=color, height=.7, edgecolor="white", lw=2); left += rows[:, j]
ax.set_yticks(range(len(rows)), [("at first" if t == 0 else f"tick {t}") for t in range(len(rows))]); ax.invert_yaxis(); ax.tick_params(axis="y", length=0); ax.set_xticks([])
for side in ("top", "right", "bottom", "left"): ax.spines[side].set_visible(False)
ax.axvline(200, color=INK, lw=2, ymin=-.02, ymax=1.02, clip_on=False); fig.subplots_adjust(left=.14)
fig.text(.03, .95, "Eight cells share one total", fontsize=20); fig.text(.03, .905, "Each block is one cell's arrow, squared. One cell in orange.", color=GREY)
fig.text(.03, .035, "The end never moves. The blocks do.")
save(fig, "hl2_the_total_is_held.png")

# hl3
fig, axes = plt.subplots(2, 1, figsize=(8, 12.6)); fig.subplots_adjust(left=.14, right=.93, top=.95, bottom=.07, hspace=.24)
for ax, title, slope, color in ((axes[0], "Two marks for each mark: it closes", 2, GREEN), (axes[1], "Half a mark for each mark: it doesn't", .5, ORANGE)):
    x = np.linspace(0, 6, 1201); y = (slope * x) % 6; y[:-1][np.abs(np.diff(y)) > 3] = np.nan
    if slope == 2: y[-1] = np.nan
    ax.plot(x, y, color=color, lw=4); ax.set_title(title, loc="left", fontsize=20); ax.set_xlim(0, 6); ax.set_ylim(-.15, 6.15)
    ax.set_xticks(range(7), [0, 1, 2, 3, 4, 5, "6 = 0"]); ax.set_yticks(range(7), [0, 1, 2, 3, 4, 5, "6 = 0"]); ax.grid(color=PALE, lw=.8); ax.set_ylabel("the pull, in marks"); ax.set_xlabel("the gap, in marks")
    for side in ("top", "right"): ax.spines[side].set_visible(False)
    start, end = (0, 0), (6, (slope * 6) % 6)
    ax.plot(*start, "o", color=color, ms=13, clip_on=False, zorder=5); ax.plot(*((6, 0) if slope == 2 else end), "o", color=color, ms=13, clip_on=False, zorder=5)
axes[1].annotate("Six marks round is no gap\nat all, yet the pull is three.", (5.9, 3.05), (.5, 5.3), va="top", bbox=dict(fc="white", ec="none"), arrowprops=dict(arrowstyle="-", color=GREY), linespacing=1.4)
save(fig, "hl3_only_whole_slopes_close.png")
