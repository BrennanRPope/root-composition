"""Page 9.2.5.9.1.5: the full structure a chain builds. Run: python3 figures.py (writes figures/, 256 colours)."""
import itertools
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import FancyArrowPatch, Polygon

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#1f2933", "#5b6770"
BLUE, GREEN, AMBER, PURPLE = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0"
SHADES = {BLUE: ("#a9cbee", "#6fa3da", "#4c87c6"), AMBER: ("#f3d79c", "#dfae58", "#c98f33"),
          GREEN: ("#a9dcc2", "#63b78f", "#3f9d72"), GREY: ("#f1f3f5", "#dde1e5", "#cbd1d7"), "red": ("#f7c9c4", "#e59a92", "#d17a70")}


def canvas(w, h, xmax, ymax):
    fig, ax = plt.subplots(figsize=(w, h))
    ax.set_xlim(0, xmax); ax.set_ylim(0, ymax); ax.set_aspect("equal"); ax.axis("off")
    return fig, ax


def say(ax, x, y, s, size=11, color=INK, **kw):
    ax.text(x, y, s, fontsize=size, color=color, **{"ha": "left", "va": "center", "linespacing": 1.45, "zorder": 50, **kw})


def arrow(ax, p, q, color, lw=2.2, **kw):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=13, color=color, lw=lw, shrinkA=0, shrinkB=0, zorder=40, **kw))


def at(o, s, x, y, z):
    """Where the point (x, y, z) of a block is drawn: x to the lower right, y to the lower left, z up."""
    return (o[0] + s * 0.866 * (x - y), o[1] + s * (z - 0.42 * (x + y)))


def box(ax, o, s, lo, hi, color, z=1, alpha=1.0):
    (a, b, c), (d, e, f) = lo, hi
    top, right, left = SHADES[color]
    p = lambda *t: at(o, s, *t)
    for pts, face in [([p(a, b, f), p(d, b, f), p(d, e, f), p(a, e, f)], top),
                      ([p(d, b, c), p(d, e, c), p(d, e, f), p(d, b, f)], right),
                      ([p(a, e, c), p(d, e, c), p(d, e, f), p(a, e, f)], left)]:
        ax.add_patch(Polygon(pts, closed=True, fc=face, ec="white", lw=1.3, zorder=z, alpha=alpha, joinstyle="round"))


STEPS, COLORS = (2, 3, 5), (BLUE, AMBER, GREEN)


def block(ax, o, s, sides, gap=(0, 0, 0), label=None, size=11, pick=None):
    """The block with sides 1 + a, cut one unit in along every axis: one cell for each choice of steps."""
    cells = []
    for on in itertools.product((0, 1), repeat=3):
        if any(k and i >= len(sides) for i, k in enumerate(on)) or (pick and not pick(on)):
            continue
        lo = [k * (1 + g) for k, g in zip(on, gap)]
        hi = [lo[i] + (sides[i] if k else 1) for i, k in enumerate(on)]
        color = COLORS[max(i for i, k in enumerate(on) if k)] if any(on) else GREY
        cells.append(((on[2], lo[0] + lo[1]), on, lo, hi, color))
    for z, (_, on, lo, hi, color) in enumerate(sorted(cells, key=lambda c: c[0])):
        box(ax, o, s, lo, hi, color, z=2 + z)
        if label and label(on):
            ax.text(*at(o, s, (lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2]), label(on), fontsize=size, ha="center", va="center",
                    color=INK, weight="bold", zorder=2 + z + 0.5)


def product(on):
    n = 1
    for i, k in enumerate(on):
        n *= STEPS[i] if k else 1
    return str(n)


# 1. The definition: every choice of steps is one piece
fig, ax = canvas(11.6, 6.6, 116, 66)
say(ax, 1, 63.4, "One piece for every choice of steps", 17, weight="bold")
say(ax, 1, 59, "Steps 2, 3 and 5. Each gets an axis of its own, so every length, rectangle and box has its own place.", 11, GREY)
block(ax, (30, 19), 3.3, STEPS, gap=(0.6, 0.6, 3.6), label=product)
say(ax, 28, 2.6, "All at once: the block, pulled apart into its pieces.\nGrey is the 1 it grew from. It isn't counted.", 10.5, GREY, ha="center")
x0 = 62
say(ax, x0, 52, "Step by step: what each step built", 13, weight="bold")
rows = [(BLUE, "2", ["2"], "2"), (AMBER, "3", ["3", "2·3"], "3 + 6 = 9"), (GREEN, "5", ["5", "2·5", "3·5", "2·3·5"], "5 + 10 + 15 + 30 = 60")]
for r, (c, step, pieces, total) in enumerate(rows):
    y = 44 - 10.5 * r
    say(ax, x0, y, f"step {step}", 12, c, weight="bold")
    x = x0 + 10
    for t in pieces:
        w = 3.6 + 1.55 * len(t)
        ax.add_patch(Polygon([(x, y - 2.3), (x + w, y - 2.3), (x + w, y + 2.3), (x, y + 2.3)], closed=True, fc=SHADES[c][0], ec=c, lw=1.2, zorder=2))
        say(ax, x + w / 2, y, t, 12, ha="center"); x += w + 1.6
    say(ax, x0 + 10, y - 4.8, total, 11, GREY)
say(ax, x0, 12.5, "7 pieces, 71 in all, the same as composing 2, 3 and 5 on dial 1.", 11.5)
say(ax, x0, 7.6, "Totals:  lengths 10  ·  rectangles 31  ·  box 30", 11.5)
save_small(fig, os.path.join(here, "figures", "pieces.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 2. By step: each step's own lines, planes and volumes
fig, ax = canvas(11.6, 7.4, 116, 74)
say(ax, 1, 71.4, "Each step keeps the lines, planes and volumes it made", 17, weight="bold")
say(ax, 1, 67, "A step makes a line. It also sweeps every line already there into a plane, and every plane into a volume.", 11, GREY)
for x, head in [(18, "lines"), (47, "planes"), (90, "volumes")]:
    say(ax, x, 61.5, head, 13, weight="bold")
u = 2.6


def rect(x, y, w, h, c, text):
    ax.add_patch(Polygon([(x, y), (x + w * u, y), (x + w * u, y + h * u), (x, y + h * u)], closed=True, fc=SHADES[c][0], ec=c, lw=1.3, zorder=2))
    say(ax, x + w * u / 2, y - 2.4, text, 11, ha="center")


for y, c, n in [(52, BLUE, 2), (38, AMBER, 3), (12, GREEN, 5)]:
    say(ax, 1, y + 3, f"step {n}", 13, c, weight="bold")
    arrow(ax, (18, y + 3), (18 + n * u, y + 3), c, 3)
    say(ax, 18 + n * u / 2, y + 5.6, str(n), 12, ha="center")
rect(47, 37, 2, 3, AMBER, "2 by 3")
rect(47, 9, 2, 5, GREEN, "2 by 5"); rect(60, 9, 3, 5, GREEN, "3 by 5")
box(ax, (97, 14.5), 2.5, (0, 0, 0), STEPS, GREEN, z=3)
say(ax, 96, 6.6, "2 by 3 by 5", 11, ha="center")
for y, line, plane, volume, total in [(48.6, "2", "", "", "adds 2"), (31, "3", "6", "", "adds 9"), (2.2, "5", "10 + 15 = 25", "30", "adds 60")]:
    for x, text in [(1, total), (18, line), (47, plane), (94.5, volume)]:
        say(ax, x, y, text, 11, GREY)
save_small(fig, os.path.join(here, "figures", "by-step.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 3. Over time: the finished block holds every earlier moment and every stretch
fig, ax = canvas(11.6, 4.7, 116, 47)
say(ax, 1, 44.6, "The finished block holds every moment", 17, weight="bold")
say(ax, 1, 40.4, "Growing, then finished. Any earlier block, or what any stretch of steps built alone, is still inside it.", 11, GREY)
s = 2.7
block(ax, (12, 14), s, STEPS[:1]); block(ax, (31, 14), s, STEPS[:2]); block(ax, (55, 14), s, STEPS)
for x, t in [(10, "after step 2"), (31, "after step 3"), (54, "after step 5")]:
    say(ax, x, 1.4, t, 11, ha="center")


def ghost(o, keep):
    """The finished block with only the wanted cells in colour."""
    cells = sorted((((on[2], on[0] + on[1]), on) for on in itertools.product((0, 1), repeat=3)))
    for z, (_, on) in enumerate(cells):
        lo = list(on); hi = [lo[i] + (STEPS[i] if k else 1) for i, k in enumerate(on)]
        solid = keep(on)
        box(ax, o, s, lo, hi, COLORS[max(i for i, k in enumerate(on) if k)] if solid and any(on) else GREY, z=2 + z + (10 if solid else 0), alpha=1 if solid else 0.32)


ghost((79, 14), lambda on: on[2] == 0)
ghost((104, 14), lambda on: on[0] == 0)
say(ax, 78, 1.4, "the moment after step 3,\nfound in the finished block", 10.5, ha="center"); say(ax, 103, 1.4, "steps 3 and 5 alone:\n3, 5 and 3 by 5", 10.5, ha="center")
save_small(fig, os.path.join(here, "figures", "over-time.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 4. Folding: 2 right, 3 up, 5 right
fig, ax = canvas(11.6, 6.4, 116, 64)
say(ax, 1, 61.4, "The layer record folds axes that share a direction", 17, weight="bold")
say(ax, 1, 57, "The walk goes 2 right, 3 up, 5 right. Each piece goes to the entry named by its sides' directions, and each entry adds up its pieces.", 11, GREY)
u = 2.5
arrow(ax, (4, 24), (4 + 2 * u, 24), BLUE, 3); arrow(ax, (4 + 2 * u, 24), (4 + 2 * u, 24 + 3 * u), AMBER, 3); arrow(ax, (4 + 2 * u, 24 + 3 * u), (4 + 7 * u, 24 + 3 * u), GREEN, 3)
say(ax, 4 + u, 21.5, "2", 12, BLUE, ha="center"); say(ax, 10.6, 28, "3", 12, AMBER); say(ax, 4 + 4.5 * u, 33.8, "5", 12, GREEN, ha="center")
say(ax, 4, 16.5, "the walk", 11, GREY)
rows = [("right", [("2", BLUE), ("5", GREEN)], "7"), ("up", [("3", AMBER)], "3"), ("right, up", [("2·3", AMBER)], "6"), ("up, right", [("3·5", GREEN)], "15"),
        ("right, right", [("2·5", GREEN)], "10"), ("right, up, right", [("2·3·5", GREEN)], "30")]
say(ax, 36, 51, "entry of the layer record", 12, weight="bold"); say(ax, 66, 51, "pieces folded into it", 12, weight="bold"); say(ax, 96, 51, "sum, dial 1", 12, weight="bold")
for r, (name, pieces, total) in enumerate(rows):
    y = 45 - 6.6 * r
    say(ax, 36, y, name, 12)
    x = 66
    for t, c in pieces:
        w = 3.6 + 1.55 * len(t)
        ax.add_patch(Polygon([(x, y - 2.1), (x + w, y - 2.1), (x + w, y + 2.1), (x, y + 2.1)], closed=True, fc=SHADES[c][0], ec=c, lw=1.2, zorder=2))
        say(ax, x + w / 2, y, t, 11.5, ha="center"); x += w + 1.6
    say(ax, 96, y, total, 12, weight="bold")
say(ax, 36, 4, "Only the first entry has two pieces in it. The 2 and the 5 can still be told apart, from 6 and 15.", 11, GREY)
save_small(fig, os.path.join(here, "figures", "folding.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 5. The block on other dials, for two steps
fig, ax = canvas(11.6, 5.2, 116, 52)
say(ax, 1, 49.4, "Turn the dial and the same pieces change size", 17, weight="bold")
say(ax, 1, 45, "On dial k draw each step k times as long, then divide what was added by k.", 11, GREY)


def slab(x, y, u, a, b, ca=BLUE, cb=AMBER):
    for (p, q, w, h, c) in [(0, 0, 1, 1, GREY), (1, 0, a, 1, ca), (0, 1, 1, b, cb), (1, 1, a, b, cb)]:
        ax.add_patch(Polygon([(x + p * u, y + q * u), (x + (p + w) * u, y + q * u), (x + (p + w) * u, y + (q + h) * u), (x + p * u, y + (q + h) * u)], closed=True, fc=SHADES[c][1 if c == GREY else 0], ec="white", lw=1.5, zorder=2))


arrow(ax, (3, 24), (3 + 2 * 3.2, 24), BLUE, 4); arrow(ax, (3 + 2 * 3.2, 24), (3 + 5 * 3.2, 24), AMBER, 4)
slab(33, 14, 3.2, 2, 3); slab(56, 11, 3.2, 4, 6)
v = 22
ax.add_patch(Polygon([(88, 13), (88 + v, 13), (88 + v, 13 + v), (88, 13 + v)], closed=True, fc=SHADES[GREY][0], ec=GREY, lw=1, zorder=1))
ax.add_patch(Polygon([(88 + v * 0.75, 13), (88 + v, 13), (88 + v, 13 + v), (88 + v * 0.75, 13 + v)], closed=True, fc=SHADES[BLUE][0], ec="white", lw=1.5, zorder=2))
ax.add_patch(Polygon([(88, 13 + v * 0.6), (88 + v * 0.75, 13 + v * 0.6), (88 + v * 0.75, 13 + v), (88, 13 + v)], closed=True, fc=SHADES[AMBER][0], ec="white", lw=1.5, zorder=2))
for x, a, b in [(3, "dial 0", "2 + 3 = 5\nonly the lines are left"), (33, "dial 1", "2 + 3 + 6 = 11"), (56, "dial 2", "(4 + 6 + 24) ÷ 2 = 17"), (88, "dial −1", "steps ¼ and ⅖ cut away\nslabs instead of adding")]:
    say(ax, x, 39.6, a, 13, weight="bold"); say(ax, x, 5, b, 10.5, GREY)
save_small(fig, os.path.join(here, "figures", "dials.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)
