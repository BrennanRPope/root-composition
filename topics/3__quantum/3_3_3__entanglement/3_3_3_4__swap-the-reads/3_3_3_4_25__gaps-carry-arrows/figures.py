"""3.3.3.4.25 figures. gc1: gaps round a ring of clocks as stairs, closed before a look and open after it. gc2: what a far gap that ticks and a far look leave of a rule here."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE = "#191919", "#666666", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 16, "text.color": INK})
N = 8


def at(turn, height): return 2.3 * np.cos(turn), .62 * np.sin(turn) + height


def tread(ax, j, height):
    """The step of clock j, a piece of the ring. Returns its two ends, its middle and whether it is in front."""
    start = -np.pi / 2 + 2 * np.pi * j / N; turn = np.linspace(start, start + 2 * np.pi / N, 20); x, y = at(turn, height); front = np.sin(turn.mean()) < .1
    ax.plot(x, y, color=BLUE, lw=5 if front else 3.4, alpha=1 if front else .5, solid_capstyle="round", zorder=3 if front else 1)
    return (x[0], y[0]), (x[-1], y[-1]), at(turn.mean(), height), front


def riser(ax, p, q, color=GREY, lw=2.2): ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, zorder=2)


def clock(ax, middle, front, hand):
    x, y = middle; r, ink, lw = (.16, INK, 1.8) if front else (.12, GREY, 1.1)
    ax.add_patch(plt.Circle((x, y + r + .05), r, fc="white", ec=ink, lw=lw, zorder=5))
    ax.plot([x, x + .75 * r * np.sin(hand)], [y + r + .05, y + r + .05 + .75 * r * np.cos(hand)], color=ink, lw=lw, zorder=6)


# gc1: the stairs
fig, (a, b) = plt.subplots(2, 1, figsize=(8.4, 9.4)); fig.subplots_adjust(left=.03, right=.99, top=.95, bottom=.01, hspace=.12)
a.set_title("Before a look: the stairs close", loc="left", fontsize=20); b.set_title("After a look: one step is left", loc="left", fontsize=20)
heights = [0, .28, .52, .4, .12, -.12, -.3, -.16]
steps = [tread(a, j, h) for j, h in enumerate(heights)]
for j, h in enumerate(heights): riser(a, steps[j - 1][1], steps[j][0]); clock(a, *steps[j][2:], 2.2 * h)
a.text(2.85, .1, "Each clock has a value.\nA step is the gap to the\nclock beside it. Go once\nround, and you are back\nwhere you began.", va="center", linespacing=1.4)
steps = [tread(b, j, 0) for j in range(N)]
for s in steps: clock(b, *s[2:], 0)
top = [tread(b, j, .95) for j in (0, 1)]; riser(b, steps[-1][1], top[0][0], ORANGE, 6)
turn = np.linspace(-np.pi / 2 + 2 * np.pi * 2 / N, -np.pi / 2 + 2 * np.pi * 2.9 / N, 20); b.plot(*at(turn, .95), color=BLUE, lw=3, ls=(0, (1, 1.6)), zorder=1)
b.text(2.85, .45, "Only the strand's own step\nstays. Go once round, and\nyou are one floor up. No\nvalue for each clock does\nthat. But the step can\nstill be read.", va="center", linespacing=1.4)
for ax, low, high in ((a, -1.15, 1.45), (b, -.85, 1.75)): ax.set_xlim(-2.6, 5.9); ax.set_ylim(low, high); ax.set_aspect("equal"); ax.axis("off")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "gc1_stairs_and_a_look.png"), dpi=105); plt.close(fig)

# gc2: the far look takes the rest
fig, axes = plt.subplots(2, 1, figsize=(8.4, 8)); fig.subplots_adjust(left=.03, right=.97, top=.93, bottom=.02, hspace=.22)
for ax, title, color, far, words, rest in ((axes[0], "Far away, a gap ticks", BLUE, ["old gap", "+ one motion", "\u2212 the other"], "1 + 1 \u2212 1: the parts make one whole.", "Left here: fixed shares, and any rest"),
                                           (axes[1], "Far away, a gap ticks, and someone may look", ORANGE, ["wiped", "wiped", "wiped"], "On a wiped page, nothing may be written.", "Left here: fixed shares, no rest")):
    ax.set_xlim(0, 10); ax.set_ylim(0, 4.6); ax.axis("off"); ax.set_title(title, loc="left", fontsize=20)
    for x, w in zip((.1, 3.45, 6.8), far):
        ax.add_patch(FancyBboxPatch((x + .05, 2.75), 2.95, 1.45, boxstyle="round,pad=.05,rounding_size=.15", fc="white" if color == ORANGE else "#eef2f7", ec=color, lw=2.4, ls="-" if color == BLUE else (0, (4, 3))))
        ax.text(x + 1.52, 3.47, w, ha="center", va="center", color=INK if color == BLUE else GREY)
    ax.text(.1, 1.75, words, va="center"); ax.text(.1, .85, rest, va="center", color=color, fontweight="bold")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "gc2_a_far_look_takes_the_rest.png"), dpi=105)
