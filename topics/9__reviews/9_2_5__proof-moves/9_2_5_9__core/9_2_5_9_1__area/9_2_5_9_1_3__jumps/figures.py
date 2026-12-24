"""Page 9.2.5.9.1.3: curves with jumps. Run: python3 figures.py (writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import Polygon, Rectangle

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#1f2933", "#5b6770"
BLUE, GREEN, AMBER, PURPLE = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0"
LBLUE, LGREEN, LAMBER, LPURPLE = "#d6e6f7", "#cdebdc", "#f3cf86", "#e6d6f5"


def save(fig, name):
    save_small(fig, os.path.join(here, "figures", name), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)


def arrow(ax, p, q, col, lw=2.8, z=5):
    ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=18), zorder=z)


# 1. A jump becomes a link: the clock stands still while the walk crosses
n = 40
before = [(3 * s / n, 1.2 + 0.7 * (s / n) ** 2) for s in range(n + 1)]
after = [(3 + 3.4 * s / n, 4.6 + 0.8 * (s / n) * (1.6 - s / n)) for s in range(n + 1)]
fig, axs = plt.subplots(1, 2, figsize=(13, 5.4))
for ax, title in zip(axs, ["The heights alone: a gap at one time", "The walk: the gap is one more link"]):
    ax.set_title(title, fontsize=15, weight="bold", color=INK, pad=12)
    ax.set_xlim(-0.7, 7.4); ax.set_ylim(-1.35, 6.2); ax.axis("off")
    arrow(ax, (-0.2, 0), (7, 0), GREY, 1.4, 1)
    ax.text(7, -0.28, "clock", fontsize=12, color=GREY, ha="right", va="top")
a, b = axs
for ax in axs:
    ax.plot(*zip(*before), color=BLUE, lw=3.4, zorder=4); ax.plot(*zip(*after), color=GREEN, lw=3.4, zorder=4)
a.plot(*before[-1], "o", mfc="white", mec=BLUE, mew=2.4, ms=10, zorder=6); a.plot(*after[0], "o", color=GREEN, ms=10, zorder=6)
a.text(3.25, 3.2, "how did it get\nfrom here to there?", fontsize=13, color=GREY, va="center")
b.add_patch(Polygon([(0, 0)] + before + [(3, 0)], fc=LBLUE, ec="none")); b.add_patch(Polygon([(3, 0)] + after + [(6.4, 0)], fc=LGREEN, ec="none"))
arrow(b, before[-1], after[0], AMBER, 4)
b.text(2.8, 3.4, "the crossing:\nthe clock stands still", fontsize=13, color=AMBER, ha="right", va="center", weight="bold")
b.text(1.5, 0.55, "area before", fontsize=12.5, color=BLUE, ha="center"); b.text(4.8, 2.1, "area after", fontsize=12.5, color=GREEN, ha="center")
b.text(3.2, -0.95, "layer aggregates  =  before  ∘₁  crossing  ∘₁  after", fontsize=13.5, color=INK, ha="center", va="center")
a.text(3.2, -0.95, "no top speed fits here", fontsize=13.5, color=INK, ha="center", va="center")
save(fig, "crossing.png")

# 2. The jump against itself: one step, two, four, straight across
fig, axs = plt.subplots(1, 4, figsize=(14, 4.7))
for ax, m, title, note in zip(axs, [1, 2, 4, 0], ["In one step", "In two", "In four", "Straight across"],
                              ["all of it uncovered", "a half uncovered", "a quarter uncovered", "nothing uncovered"]):
    ax.set_title(title, fontsize=14.5, weight="bold", color=INK, pad=8); ax.axis("off"); ax.set_aspect("equal")
    ax.set_xlim(-0.3, 4.3); ax.set_ylim(-0.75, 4.3)
    ax.add_patch(Polygon([(0, 0), (4, 0), (4, 4)], fc=LBLUE, ec="none")); ax.add_patch(Polygon([(0, 0), (0, 4), (4, 4)], fc=LGREEN, ec="none"))
    for s in range(m):
        h = 4 / m; ax.add_patch(Rectangle((s * h, s * h), h, h, fc=LAMBER, ec=AMBER, lw=1.6))
    ax.add_patch(Rectangle((0, 0), 4, 4, fc="none", ec=GREY, lw=1.6))
    if m == 0: ax.plot([0, 4], [0, 4], color=AMBER, lw=3.4)
    ax.text(2, -0.42, note, fontsize=12.5, color=AMBER if m else INK, ha="center", va="center")
fig.suptitle("One jump, measured against itself: the square of its height, and what the walk leaves uncovered", fontsize=15, color=INK, y=1.02)
save(fig, "against-itself.png")

# 3. One direction has one crossing; two directions have many
fig, axs = plt.subplots(1, 3, figsize=(13.5, 5))
S, E = (0, 0), (5, 4)
paths = [([S, E], "Straight"), ([S, (5, 0), E], "One, then the other"),
         ([S, (0.1, 3.0), (2.4, 5.1), E], "Any way round")]
for ax, (p, title) in zip(axs, paths):
    ax.set_title(title, fontsize=14.5, weight="bold", color=INK, pad=8); ax.axis("off"); ax.set_aspect("equal")
    ax.set_xlim(-0.6, 5.8); ax.set_ylim(-0.9, 5.4)
    ax.add_patch(Polygon(p, fc=LPURPLE, ec="none"))
    ax.plot([0, 5], [0, 4], color=GREY, lw=1.4, ls="--", zorder=2)
    for q, r in zip(p, p[1:]): arrow(ax, q, r, AMBER, 3.2)
    ax.plot(*zip(S, E), "o", color=INK, ms=9, zorder=7)
axs[0].text(2.6, -0.55, "no area of its own", fontsize=12, color=GREY, ha="center", va="center")
axs[1].text(2.6, -0.55, "a triangle", fontsize=12, color=GREY, ha="center", va="center")
axs[2].text(2.6, -0.55, "any area at all", fontsize=12, color=GREY, ha="center", va="center")
fig.suptitle("Two heights jump together: same two ends, and the shaded loop is what you have to say", fontsize=15, color=INK, y=1.0)
save(fig, "crossings-differ-by-a-loop.png")
