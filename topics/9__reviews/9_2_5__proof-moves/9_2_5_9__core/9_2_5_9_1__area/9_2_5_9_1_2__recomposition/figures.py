"""Page 9.2.5.9.1.2: integrals as recomposed steps. Run: python3 figures.py (writes figures/, 256 colours)."""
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


def arrow(ax, p, q, col, lw=2.6, z=5):
    ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=16), zorder=z)


def walk(k, start, steps):
    g = [start]
    for d in steps:
        g.append(d + g[-1] + k * d * g[-1])
    return g


# 1. Known steps, unknown start
fig, axs = plt.subplots(1, 2, figsize=(12.5, 5.2))
for ax, k, steps, starts, title, note in [
    (axs[0], 0, [2, -1, 2, 1.5, -0.8], [0, 1.6, 3.2], "Dial 0: plus C", "same steps, so the walks stay the same distance apart"),
    (axs[1], 1, [0.5, -0.4, 0.8, -1, 0.7], [0, 0.8, 1.6], "Dial 1: composed with C", "each step also scales the gap, and the wall closes it")]:
    for c, col in zip(starts, [BLUE, GREEN, AMBER]):
        g = walk(k, c, steps)
        ax.plot(range(len(g)), g, "-o", color=col, lw=2.8, ms=7, zorder=4)
        ax.text(-0.18, c, f"C = {c:g}", color=col, fontsize=12, ha="right", va="center")
    ax.set_title(title, fontsize=16, weight="bold", color=INK, pad=12)
    ax.text(2.4, -0.13, note, fontsize=12, color=GREY, ha="center", transform=ax.get_xaxis_transform())
    ax.set_xlim(-1.15, 5.4); ax.axis("off")
axs[1].axhline(-1, color=PURPLE, lw=1.6, ls="--", zorder=1)
axs[1].text(-1.1, -0.93, "the wall", color=PURPLE, fontsize=12, va="bottom")
axs[1].annotate("a step at the wall:\nevery start lands here", (4, -1), (3.85, 1.9), fontsize=12, color=PURPLE, ha="left", va="center",
                arrowprops=dict(arrowstyle="->", color=PURPLE, lw=1.4))
save(fig, "known-steps.png")

# 2. Slope and area are one composition read two ways
fig, (top, bot) = plt.subplots(2, 1, figsize=(10.5, 7.4), height_ratios=[1, 1.45])
hs, ws, cols, inks = [2, 3, 1.5, 2.5], [1.2, 1, 1.6, 1.2], [LBLUE, LGREEN, LAMBER, LPURPLE], [BLUE, GREEN, AMBER, PURPLE]
x, y, C = 0, 1.5, 1.5
bot.plot([0, 5.2], [0, 0], color=GREY, lw=1); top.plot([0, 5.2], [0, 0], color=INK, lw=1.2)
bot.plot([0, 5.2], [C, C], color=GREY, lw=1, ls=":")
bot.annotate("", (-0.12, C), (-0.12, 0), arrowprops=dict(arrowstyle="<->", color=GREY, lw=1.4))
bot.text(-0.2, C / 2, "start,\nunknown", fontsize=11.5, color=GREY, ha="right", va="center")
for h, w, c, e in zip(hs, ws, cols, inks):
    top.add_patch(Rectangle((x, 0), w, h, fc=c, ec=e, lw=1.8))
    top.text(x + w / 2, h / 2, f"{h:g} × {w:g}", fontsize=12, color=e, ha="center", va="center")
    bot.add_patch(Polygon([(x, y), (x + w, y), (x + w, y + h * w)], fc=c, ec="none"))
    bot.plot([x + w] * 2, [y, y + h * w], color=e, lw=5, solid_capstyle="butt", zorder=4)
    bot.plot([x, x + w], [y, y + h * w], color=e, lw=2.8, zorder=5)
    bot.text(x + w - 0.07, y + h * w * 0.3, f"{h * w:g}", fontsize=12, color=e, ha="right", va="center", zorder=6)
    x, y = x + w, y + h * w
top.text(5.2, 2.6, "height i", fontsize=13, color=INK, weight="bold", va="center")
top.text(5.2, 1.7, "each step adds one\nrectangle, down to\nthe axis", fontsize=11.5, color=GREY, va="center", linespacing=1.4)
bot.text(5.2, 9.7, "place y", fontsize=13, color=INK, weight="bold", va="center")
bot.text(5.2, 6.2, "climbs by that\nrectangle's area;\nits slope is the\nheight above it", fontsize=11.5, color=GREY, va="center", linespacing=1.4)
for ax, t in ((top, 3.3), (bot, 13)):
    ax.set_xlim(-1.1, 6.9); ax.set_ylim(-0.25, t); ax.axis("off")
fig.suptitle("One composition: read it across for area, step by step for slope", fontsize=16, weight="bold", color=INK, y=0.95)
save(fig, "slope-and-area.png")

# 3. What was not recorded, and the shape of what is missing
fig, axs = plt.subplots(1, 3, figsize=(13.5, 5))
for ax, t in zip(axs, ["A layer: any closed loop", "An order: a parallelogram", "A direction: one number a step"]):
    ax.set_title(t, fontsize=14.5, weight="bold", color=INK, pad=10); ax.axis("off"); ax.set_aspect("equal")
    ax.set_xlim(-0.8, 8.4); ax.set_ylim(-1.9, 6.2)
a = axs[0]
a.add_patch(Rectangle((5, 3), 2.6, 1.9, fc=LAMBER, ec=AMBER, lw=2.4))
for p, q in (((0, 0), (2.5, 1)), ((2.5, 1), (5, 3))): arrow(a, p, q, BLUE)
a.plot([5], [3], "o", color=INK, ms=8, zorder=6)
a.text(6.3, 3.95, "+ C", fontsize=16, color=AMBER, ha="center", va="center", weight="bold")
a.text(3.8, -1.2, "same start, same end, same lengths;\nthe area can be anything", fontsize=11.5, color=GREY, ha="center", va="center")
b = axs[1]
u, v = (4.6, 0.9), (1.8, 3.6)
b.add_patch(Polygon([(0, 0), u, (u[0] + v[0], u[1] + v[1]), v], fc=LPURPLE, ec="none"))
arrow(b, (0, 0), u, BLUE); arrow(b, u, (u[0] + v[0], u[1] + v[1]), GREEN)
arrow(b, (0, 0), v, GREEN); arrow(b, v, (u[0] + v[0], u[1] + v[1]), BLUE)
b.text(3.2, 2.3, "difference\nin area", fontsize=12.5, color=PURPLE, ha="center", va="center")
b.text(3.8, -1.2, "same steps in the other order:\nthe area moves by their cross product", fontsize=11.5, color=GREY, ha="center", va="center")
c = axs[2]
for ys, col in (([1, 1.8, 1.2, 2.4, 2.0], BLUE), ([2.6, 2.4, 4.2, 3.2, 4.4], GREEN), ([4.4, 5.4, 4.9, 5.2, 5.6], AMBER)):
    c.plot([0.4, 2.2, 4, 5.8, 7.6], ys, "-o", color=col, lw=2.6, ms=6)
for x in (0.4, 2.2, 4, 5.8, 7.6): c.plot([x, x], [0, 5.9], color=GREY, lw=0.7, ls=":", zorder=0)
c.plot([0.4, 7.6], [0, 0], "-o", color=INK, lw=2.6, ms=6)
c.text(3.8, -1.2, "every height over the known walk fits;\na rule for the climb leaves only the start", fontsize=11.5, color=GREY, ha="center", va="center")
save(fig, "not-recorded.png")
