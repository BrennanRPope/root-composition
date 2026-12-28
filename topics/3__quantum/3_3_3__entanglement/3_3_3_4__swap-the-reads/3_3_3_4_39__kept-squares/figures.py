"""The picture of 3.3.3.4.39: a straight pull keeps two clocks on one oval, and a bent pull leaves it."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 5, "tools"))
from figure_save import overlapping_words, save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

INK, SOFT, GRID, BLUE, ORANGE = "#1f2430", "#5d6472", "#9aa0ad", "#2a78d6", "#eb6834"
C = 1.2   # next gap = 1.2 x gap now - gap before: strength two fifths between two clocks
fig, axes = plt.subplots(1, 2, figsize=(12, 6.4))
u = np.linspace(-4, 4, 500); X, Y = np.meshgrid(u, u)
for ax, step, title, color in ((axes[0], lambda g: C * g, "A straight pull stays on its oval", BLUE), (axes[1], lambda g: C * g - .09 * g ** 3, "A bent pull leaves it", ORANGE)):
    before, now = 2.0, 2.0
    ax.contour(X, Y, X * X + Y * Y - C * X * Y, [before ** 2 + now ** 2 - C * before * now], colors=GRID, linewidths=2)
    dots = []
    for _ in range(60): dots.append((before, now)); before, now = now, step(now) - before
    ax.plot(*zip(*dots), "o", color=color, ms=6.5)
    ax.set_title(title, fontsize=17, color=INK, loc="left", pad=12)
    ax.set_xlim(-3.3, 3.3); ax.set_ylim(-3.3, 3.3); ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
    ax.set_xlabel("gap before", fontsize=14, color=SOFT); ax.set_ylabel("gap now", fontsize=14, color=SOFT)
    for side in ax.spines.values(): side.set_color(GRID)
fig.tight_layout()
assert not overlapping_words(fig)
save_small(fig, os.path.join(HERE, "figures", "ks1_kept_squares.png"), dpi=110)
