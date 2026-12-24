"""Page 9.2.5.9: the core of the language, the expressions underneath and the moves on them. Run: python3 figures.py
(writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

here = os.path.dirname(os.path.abspath(__file__))
INK, GREY, BLUE = "#1f2933", "#5b6770", "#2b6cb0"
GREEN, AMBER, PURPLE = "#1f8a5b", "#b7791f", "#7b3fb0"
fig, ax = plt.subplots(figsize=(10, 9.6))
ax.set_xlim(-0.6, 100.6); ax.set_ylim(0, 96); ax.set_aspect("equal"); ax.axis("off")


def box(x, y, w, h, edge, face, lw=1.8):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=1.4", fc=face, ec=edge, lw=lw))


def say(x, y, s, size=10, color=INK, **kw):
    ax.text(x, y, s, fontsize=size, color=color, **{"ha": "left", "va": "center", **kw})


def dot(x, y, color, full=True, r=1.25):
    ax.add_patch(Circle((x, y), r, fc=color if full else "white", ec=color, lw=1.6, zorder=3))


def line(xs, ys, color, **kw):
    ax.plot(xs, ys, color=color, **{"lw": 1.6, "zorder": 2, "solid_capstyle": "round", **kw})


def arrow(p, q, color, **kw):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=12, color=color, lw=1.6, zorder=2, **kw))


say(0, 94, "What you show rests on what you build", 17, weight="bold")

# The proof language: three moves on a chain
say(0, 88.6, "PROOF LANGUAGE  three moves on a chain, any dial", 10.5, GREY)
W, G, Y, H = 32, 2, 51, 35
for i, (name, color, face, what) in enumerate([
        ("Regroup", GREEN, "#e8f5ee", "Cut, reorder or nest the\nchain any way you like:\nsame aggregate."),
        ("Carry", AMBER, "#fdf3e0", "True of every link and\nkept by one composition:\ntrue of the aggregate."),
        ("Collapse", PURPLE, "#f3eafa", "Steps from place to place\ncompose to one step, from\nthe first place to the last.")]):
    x = i * (W + G)
    box(x, Y, W, H, color, face)
    say(x + 2.2, Y + H - 4, name, 14, color, weight="bold")
    say(x + 2.2, Y + 6.2, what, 10.3, linespacing=1.45)
# regroup: three rings round six links, and the aggregates they close to
for (a, n), full in zip([(3.6, 3), (15.6, 1), (20.8, 2)], [True, False, True]):
    ax.add_patch(FancyBboxPatch((a - 0.1, 72.6), 3.7 * n + 0.6, 5, boxstyle="round,pad=0,rounding_size=2.2", fc="none", ec=GREEN, lw=1.4, ls="--"))
    for j in range(n):
        dot(a + 2.1 + 3.7 * j, 75.1, GREEN, full)
    mid = a + 0.2 + 3.7 * n / 2
    arrow((mid, 72.2), (mid, 67.8), GREEN)
    dot(mid, 66.2, GREEN, full)
line([9.35, 24.7], [66.2, 66.2], GREEN)
# carry: two chains, a rung at every link, so a rung at the aggregates
for j in range(4):
    x = 38.5 + 5.4 * j
    dot(x, 74.6, AMBER); dot(x, 66.6, AMBER, False)
    line([x, x], [73.2, 68], AMBER, lw=1.2, ls=":")
line([38.5, 54.7], [74.6, 74.6], AMBER); line([38.5, 54.7], [66.6, 66.6], AMBER)
say(57.2, 74.6, "=", 13, AMBER, ha="center"); say(57.2, 66.6, "=", 13, AMBER, ha="center")
dot(61.2, 74.6, AMBER, r=1.9); dot(61.2, 66.6, AMBER, False, r=1.9)
line([61.2, 61.2], [72.5, 68.7], AMBER, lw=2.6)
# collapse: a staircase and the one step that replaces it
xs, ys = [71.5], [65.4]
for j in range(4):
    xs += [71.5 + 5.6 * (j + 1)] * 2; ys += [65.4 + 2.6 * j, 65.4 + 2.6 * (j + 1)]
line(xs, ys, PURPLE)
dot(71.5, 65.4, PURPLE); dot(xs[-1], ys[-1], PURPLE)
arrow((71.8, 67.0), (xs[-1] - 1.4, ys[-1] + 0.5), PURPLE, connectionstyle="arc3,rad=-0.32")

for x in (16, 50, 84):
    arrow((x, 46.6), (x, 50.6), GREY)

# The expression language: what there is to build
B = 1.5
box(0, B, 100, 45, BLUE, "#e9f1fb")
say(2.2, 43, "EXPRESSION LANGUAGE  what you can build", 10.5, BLUE)
# the chain, centre stage
for j in range(6):
    dot(14 + 6 * j, 36.8, BLUE, r=1.7)
line([14, 44], [36.8, 36.8], BLUE, lw=2)
say(29, 31.9, "chain", 14, BLUE, ha="center", weight="bold")
say(29, 28.5, "links composed in order, each still there", 10, ha="center")
arrow((49, 36.8), (68, 36.8), BLUE)
say(58.5, 39.1, "compose them all", 9, GREY, ha="center")
dot(77, 36.8, BLUE, r=2.7)
say(77, 31.9, "aggregate", 14, BLUE, ha="center", weight="bold")
say(77, 28.5, "the one number; on dial 0, the sum", 10, ha="center")
line([2.2, 97.8], [25.4, 25.4], "#b9cfe8", lw=1)
COLS = [12, 31, 50, 69, 88]
for x, name, what in zip(COLS, ["composition", "undo", "affine map", "pieces", "limit"],
                         ["a ∘ b = a + b + k·a·b", "b with a ∘ b = 0", "y = (1 + k·a)·x + a", "cut by a key,\nglue it back", "fractions closing\non a number"]):
    say(x, 9.6, name, 11.5, BLUE, ha="center", weight="bold")
    say(x, 5.6, what, 9, ha="center", linespacing=1.3)
dot(9, 17.5, BLUE, r=1.7); dot(15, 17.5, BLUE, r=1.7); line([9, 15], [17.5, 17.5], BLUE, lw=2)
arrow((26.5, 16.4), (35.5, 16.4), BLUE, connectionstyle="arc3,rad=-0.45")
arrow((35.5, 15.6), (26.5, 15.6), BLUE, connectionstyle="arc3,rad=-0.45")
line([44.5, 55.5], [14.6, 14.6], "#8fa9c4", lw=1); line([48, 48], [12.4, 22.4], "#8fa9c4", lw=1)
line([45, 55], [14, 22], BLUE, lw=2.2); dot(48, 16.4, BLUE, r=0.8)
for j, full in enumerate([True, True, False]):
    for b in (15.2, 19.4):
        dot(64.2 + 4.8 * j, b, BLUE, full, r=1.3)
line([71.4, 71.4], [12.8, 21.8], BLUE, ls="--", lw=1.2)
for j, half in enumerate([5.4, 3.3, 1.8, 0.8]):
    line([88 - half, 88 + half * 0.8], [21.4 - 2.3 * j] * 2, BLUE, lw=2.2)
line([88, 88], [12.6, 22.6], "#8fa9c4", lw=1)

os.makedirs(os.path.join(here, "figures"), exist_ok=True)
out = os.path.join(here, "figures", "core.png")
save_small(fig, out, dpi=130, bbox_inches="tight", facecolor="white")
print("wrote", out)
