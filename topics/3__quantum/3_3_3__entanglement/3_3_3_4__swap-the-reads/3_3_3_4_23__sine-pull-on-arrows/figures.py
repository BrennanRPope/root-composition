"""3.3.3.4.23 figures. sp1: the pull toward a neighbour's arrow, split into a sideways part (the sine) and a part along the arrow, and the next arrow, shorter than one. sp2: a ring of 8 clocks before and after 20 straight ticks."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#e4e4e4"
plt.rcParams.update({"font.size": 16, "text.color": INK})
def arrow(a, p, q, color, lw=4): a.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=min(24, 7 * lw)), zorder=4)
fig = plt.figure(figsize=(8.6, 12.2)); g = fig.add_gridspec(2, 1, left=.03, right=.97, top=.955, bottom=.02, hspace=.1)
t = np.linspace(-.12, 1.75, 120); G = np.radians(58); w = np.array([np.cos(G), np.sin(G)])
def stage(k, title):
    a = fig.add_subplot(g[k]); a.set_title(title, loc="left", fontsize=19); a.set_aspect("equal"); a.set_xlim(-.12, 1.98); a.set_ylim(-.22, 1.12); a.axis("off")
    a.plot(np.cos(t), np.sin(t), color=SOFT, lw=4, zorder=0); a.plot(0, 0, "o", ms=9, color=INK, zorder=5); return a
a = stage(0, "The pull toward a neighbour is straight")
arrow(a, (0, 0), (1, 0), INK); arrow(a, (0, 0), w, GREY)
a.plot([1, w[0]], [0, w[1]], color=BLUE, lw=3, ls="--", zorder=2)
arrow(a, (1, 0), (1, w[1]), ORANGE, 5); arrow(a, (1, w[1]), w, BLUE, 3)
a.text(.45, -.1, "my arrow", ha="center", va="center"); a.text(.13, .55, "neighbour's", ha="center", va="center", color=GREY)
a.text(1.08, .42, "sideways part:\nthe sine of the gap", va="center", color=INK, linespacing=1.4); a.text(1.08, .93, "part along my arrow", va="center", color=INK)
a = stage(1, "But the next arrow isn't on the circle")
n = .5 * (np.array([1, 0]) + w)
arrow(a, (0, 0), (1, 0), INK); a.plot([1, w[0]], [0, w[1]], color=BLUE, lw=3, ls="--", zorder=2); arrow(a, (0, 0), n, ORANGE); held = n / np.hypot(*n)
a.plot(*held, "o", ms=17, color="white", mec=INK, mew=2.5, zorder=5)
a.text(.45, -.1, "now", ha="center", va="center"); a.text(.26, .33, "next:\ntoo short", ha="center", va="center", linespacing=1.3)
a.annotate("putting the length\nback is a second step,\nand it isn't straight", held, (1.08, .75), va="center", linespacing=1.4, arrowprops=dict(arrowstyle="-", color=GREY, lw=1.6, shrinkB=9))
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/sp1_sine_is_the_sideways_part.png"), dpi=105)

rng = np.random.default_rng(5); start = np.exp(1j * np.cumsum(rng.uniform(-.9, 1.3, 8))); x, step = start, lambda b, u: u + .5 * (np.roll(u, 1) + np.roll(u, -1)) - b
y = step(x, x)
for _ in range(19): x, y = y, step(x, y)
fig = plt.figure(figsize=(8.6, 5.6)); c = 3.3 * np.exp(1j * (np.pi / 2 - 2 * np.pi * np.arange(8) / 8))
for left, z, title, say in ((.0, start, "At the start", "Every arrow has length one"), (.5, y, "Twenty straight ticks later", "One total is kept,\neach length is not")):
    a = fig.add_axes([left, .16, .5, .7]); a.set_aspect("equal"); a.set_xlim(-5.3, 5.3); a.set_ylim(-5.3, 5.3); a.axis("off"); fig.text(left + .25, .92, title, ha="center", va="center", fontsize=18); fig.text(left + .25, .09, say, ha="center", va="center", linespacing=1.4)
    for p, v in zip(c, z):
        a.add_patch(plt.Circle((p.real, p.imag), 1.1, fill=False, color=SOFT, lw=2.5)); q = p + 1.1 * v; arrow(a, (p.real, p.imag), (q.real, q.imag), BLUE if left == 0 else ORANGE, 2.6)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/sp2_lengths_drift.png"), dpi=105)
