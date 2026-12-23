"""Page 9.2.5.9.1: area and volume as layers of a composition. Run: python3 figures.py (writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import FancyArrowPatch, Polygon, Rectangle

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#1f2933", "#5b6770"
BLUE, GREEN, AMBER, PURPLE = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0"
LBLUE, LGREEN, LAMBER, LPURPLE = "#d6e6f7", "#cdebdc", "#f8e3b8", "#e6d6f5"


def canvas(w, h, xmax, ymax):
    fig, ax = plt.subplots(figsize=(w, h))
    ax.set_xlim(0, xmax); ax.set_ylim(0, ymax); ax.set_aspect("equal"); ax.axis("off")
    return fig, ax


def say(ax, x, y, s, size=11, color=INK, **kw):
    ax.text(x, y, s, fontsize=size, color=color, **{"ha": "left", "va": "center", "linespacing": 1.4, **kw})


def arrow(ax, p, q, color, lw=2.6, **kw):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=15, color=color, lw=lw, shrinkA=0, shrinkB=0, zorder=5, **kw))


def fill(ax, pts, face, edge=None, **kw):
    ax.add_patch(Polygon(pts, closed=True, fc=face, ec=edge or "none", **{"lw": 1.2, "zorder": 1, **kw}))


# 1. Grow: a step, two steps, three steps
fig, ax = canvas(11, 5.6, 110, 56)
say(ax, 1, 53, "Composing steps makes area, then volume", 17, weight="bold")
arrow(ax, (6, 21), (24, 21), BLUE)
say(ax, 15, 17.5, "a", 13, BLUE, ha="center")
fill(ax, [(42, 21), (60, 21), (60, 33), (42, 33)], LGREEN)
arrow(ax, (42, 21), (60, 21), BLUE); arrow(ax, (60, 21), (60, 33), GREEN)
say(ax, 51, 17.5, "a", 13, BLUE, ha="center"); say(ax, 62, 27, "b", 13, GREEN); say(ax, 51, 27, "a·b", 14, GREEN, ha="center")
dx, dy = 8, 6
o = (78, 19)
A, B = 18, 12
fill(ax, [o, (o[0] + A, o[1]), (o[0] + A, o[1] + B), (o[0], o[1] + B)], LPURPLE, PURPLE)
fill(ax, [(o[0], o[1] + B), (o[0] + A, o[1] + B), (o[0] + A + dx, o[1] + B + dy), (o[0] + dx, o[1] + B + dy)], "#f1e8fa", PURPLE)
fill(ax, [(o[0] + A, o[1]), (o[0] + A + dx, o[1] + dy), (o[0] + A + dx, o[1] + B + dy), (o[0] + A, o[1] + B)], "#d5bdee", PURPLE)
arrow(ax, o, (o[0] + A, o[1]), BLUE); arrow(ax, (o[0] + A, o[1]), (o[0] + A, o[1] + B), GREEN)
arrow(ax, (o[0] + A, o[1] + B), (o[0] + A + dx, o[1] + B + dy), AMBER)
say(ax, 87, 15.5, "a", 13, BLUE, ha="center"); say(ax, 93, 25, "b", 13, GREEN); say(ax, 101.5, 32.5, "c", 13, AMBER)
say(ax, 85, 25, "a·b·c", 13, PURPLE, ha="center")
for x, head, line in [(15, "one step", "length a, no area"), (51, "two steps", "a + b, and k·a·b"), (91, "three steps", "lengths, three faces,\nand k²·a·b·c")]:
    say(ax, x, 45.5, head, 13, ha="center", weight="bold")
    say(ax, x, 9.5, line, 11.5, GREY, ha="center", va="center")
say(ax, 1, 2, "The dial k is counted once each time two pieces are composed: none for length, one for area, two for volume.", 10.5, GREY)
save_small(fig, os.path.join(here, "figures", "grow.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 2. Fill and turn
fig, ax = canvas(11, 6.2, 110, 62)
say(ax, 1, 58.5, "Two facts about a walk with two directions", 17, weight="bold")
say(ax, 1, 51.5, "Fill", 14, AMBER, weight="bold"); say(ax, 9, 51.5, "the two regions beside a walk fill its rectangle", 11.5)
steps = [("x", 7), ("y", 6), ("x", 12), ("y", 12), ("x", 13), ("y", 8), ("x", 10)]
x, y = 4, 13
pts = [(x, y)]
for d, s in steps:
    x, y = (x + s, y) if d == "x" else (x, y + s)
    pts.append((x, y))
fill(ax, pts + [(x, 13)], LBLUE); fill(ax, pts + [(4, y)], LAMBER)
ax.add_patch(Rectangle((4, 13), x - 4, y - 13, fc="none", ec=GREY, lw=1.2, zorder=2))
ax.plot(*zip(*pts), color=INK, lw=2.6, zorder=4, solid_joinstyle="miter")
say(ax, 34.5, 18, "up first, across later", 11, BLUE, ha="center"); say(ax, 14, 33, "across first,\nup later", 11, AMBER, ha="center")
say(ax, 25, 7.5, "face(up, across) + face(across, up) = k · width · height", 10.8, GREY, ha="center")
say(ax, 60, 51.5, "Turn", 14, PURPLE, weight="bold"); say(ax, 70, 51.5, "swap the order: signed area is left", 11.5)
p0, a, b = (64, 13), (24, 5), (8, 22)
q1, q2 = (p0[0] + a[0], p0[1] + a[1]), (p0[0] + b[0], p0[1] + b[1])
end = (q1[0] + b[0], q1[1] + b[1])
fill(ax, [p0, q1, end, q2], LPURPLE)
arrow(ax, p0, q1, BLUE); arrow(ax, q1, end, GREEN); arrow(ax, p0, q2, GREEN); arrow(ax, q2, end, BLUE)
say(ax, 77, 12, "a", 13, BLUE); say(ax, 94.5, 28, "b", 13, GREEN); say(ax, 64.5, 25, "b", 13, GREEN); say(ax, 82, 40.5, "a", 13, BLUE)
say(ax, 80, 26.5, "a₁b₂ − a₂b₁", 13, PURPLE, ha="center")
say(ax, 84, 7.5, "(a ∘ b) and (b ∘ a) end at one place; their faces differ by k · this", 10.8, GREY, ha="center")
save_small(fig, os.path.join(here, "figures", "fill-and-turn.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)

# 3. The area under the line y = x, by filling the square
fig, ax = canvas(11, 5.2, 110, 52)
say(ax, 1, 49, "The area under y = x is half the square, with nothing guessed", 17, weight="bold")
for ox, n in [(3, 4), (39, 8), (75, 16)]:
    S = 30; w = S / n; oy = 9
    for t in range(n):
        ax.add_patch(Rectangle((ox + t * w, oy), w, t * w, fc=LBLUE, ec="#9dbfe3", lw=0.7))
        ax.add_patch(Rectangle((ox, oy + t * w), t * w, w, fc=LAMBER, ec="#e3c684", lw=0.7))
        ax.add_patch(Rectangle((ox + t * w, oy + t * w), w, w, fc="#6b7680", ec="white", lw=0.7))
    ax.plot([ox, ox + S], [oy, oy + S], color=INK, lw=1.8)
    say(ax, ox + S / 2, 42.5, f"{n} steps", 12, ha="center", weight="bold")
say(ax, 1, 4.5, "Blue boxes = amber boxes, since every step goes as far up as across. Blue + amber + grey = 1, and grey is one box width.", 10.8, GREY)
say(ax, 1, 1, "So blue = (1 − width) / 2 at every step, and the width halves away.", 10.8, GREY)
save_small(fig, os.path.join(here, "figures", "half-square.png"), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)
print("wrote grow.png, fill-and-turn.png, half-square.png")
