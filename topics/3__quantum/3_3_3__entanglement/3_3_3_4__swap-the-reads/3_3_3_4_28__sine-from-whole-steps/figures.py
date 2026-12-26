"""3.3.3.4.28 figures. ws1: a share of whole pulls lands on the chord, as high as the share of the sine. ws2: tick after tick the crowd's average hands shrink. ws3: what a crowd loses, a strand keeps across."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE, GREEN = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f", "#1d8a5b"
plt.rcParams.update({"font.size": 16, "text.color": INK})


def save(fig, name):
    assert not (bad := overlapping_words(fig)), bad
    save_small(fig, os.path.join(here, "figures", name), dpi=105)


def hand(ax, x, y, color, lw=4, z=3): ax.annotate("", (x, y), (0, 0), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=22), zorder=z)


# ws1
fig, ax = plt.subplots(figsize=(8, 8.4)); fig.subplots_adjust(left=.02, right=.98, top=.9, bottom=.05); ax.set_aspect("equal"); ax.axis("off")
g, share = np.radians(75), .25; t = np.linspace(-.25, np.radians(105), 200); ax.plot(np.cos(t), np.sin(t), color=PALE, lw=2)
end, m = np.array([np.cos(g), np.sin(g)]), np.array([1 - share + share * np.cos(g), share * np.sin(g)])
ax.plot((1, end[0]), (0, end[1]), color=GREY, lw=2, ls=(0, (4, 4))); hand(ax, 1, 0, INK); hand(ax, *end, BLUE); hand(ax, *m, ORANGE, 5)
ax.plot((m[0], m[0]), (0, m[1]), color=ORANGE, lw=2); ax.plot((end[0], end[0]), (0, end[1]), color=BLUE, lw=2, alpha=.6)
ax.text(.5, -.08, "three in four:\nnot pulled", va="top", ha="center", linespacing=1.3); ax.text(end[0] - .02, end[1] + .05, "one in four:\npulled the whole gap", va="bottom", ha="center", color=INK, linespacing=1.3)
ax.text(1.03, .27, "all together", color=INK); ax.plot((m[0] + .01, 1.02), (m[1] + .01, .28), color=GREY, lw=1)
ax.text(end[0] + .02, .5, "the sine", va="center"); ax.set_xlim(-.2, 1.42); ax.set_ylim(-.3, 1.22)
fig.text(.03, .945, "A quarter of the pulls, a quarter of the sine", fontsize=20)
save(fig, "ws1_a_quarter_of_the_sine.png")

# ws2
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures"); many, held = checks["many"], checks["held"]
fig, axes = plt.subplots(2, 2, figsize=(8, 9)); fig.subplots_adjust(left=.02, right=.98, top=.8, bottom=.02, hspace=.16, wspace=.04)
for ax, tick in zip(axes.flat, (0, 4, 8, 12)):
    ax.set_aspect("equal"); ax.axis("off"); a = np.linspace(0, 2 * np.pi, 200); ax.plot(np.cos(a), np.sin(a), color=PALE, lw=1.6)
    for z in held[tick]: ax.plot((0, z.real), (0, z.imag), color=PALE, lw=3)
    for z in many[tick]: ax.plot((0, z.real), (0, z.imag), color=ORANGE, lw=3); ax.plot(z.real, z.imag, "o", color=ORANGE, ms=8)
    ax.set_xlim(-1.1, 1.1); ax.set_ylim(-1.1, 1.1); ax.set_title("at first" if tick == 0 else f"{tick} ticks", fontsize=17)
fig.text(.03, .95, "The crowd's average fades", fontsize=20); fig.text(.03, .885, "Twelve clocks. Orange: the average hand of 20000\nhistories. Grey: the clock net's hands, held at full length.", color=GREY, va="center", linespacing=1.3)
save(fig, "ws2_the_average_fades.png")

# ws3: k = m = 1, a cell showing 3 and the next -1: 2 * (9 + 1) = 20, the mix 3 - 1 = 2, across 1 * (-1 - 3) = -4
fig, ax = plt.subplots(figsize=(8, 5.6)); fig.subplots_adjust(left=.03, right=.97, top=.8, bottom=.1); ax.axis("off")
for y, name, second, color, style in ((1, "A crowd of clocks", "lost: 16", "white", dict(edgecolor=GREY, ls=(0, (4, 3)), lw=2)), (0, "A strand", "kept across: 16", BLUE, dict(edgecolor=BLUE, lw=2))):
    ax.barh(y, 4, color=ORANGE, height=.42, edgecolor=ORANGE, lw=2); ax.barh(y, 15.8, left=4.2, color=color, height=.42, **style)
    ax.text(0, y + .27, name, va="bottom", fontsize=17); ax.text(2, y, "4", ha="center", va="center", color="white"); ax.text(12.1, y, second, ha="center", va="center", color="white" if y == 0 else INK)
ax.set_xlim(-.1, 20.2); ax.set_ylim(-.3, 1.6)
fig.text(.03, .91, "Same mix. The strand keeps the rest", fontsize=20); fig.text(.03, .845, "Orange: the square of the mix, for a cell with 3 and its neighbour with −1.", color=GREY, fontsize=15)
save(fig, "ws3_a_strand_keeps_the_rest.png")
