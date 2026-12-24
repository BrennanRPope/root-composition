"""Page 9.2.5.9.1.1: area under a curved edge. Run: python3 figures.py (writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import FancyArrowPatch, Rectangle

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#1f2933", "#5b6770"
BLUE, GREEN, AMBER, PURPLE = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0"
LBLUE, LGREEN, LAMBER, LPURPLE = "#d6e6f7", "#cdebdc", "#f3cf86", "#e6d6f5"


def save(fig, name):
    save_small(fig, os.path.join(here, "figures", name), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)


def clean(ax, x0, x1, y0, y1):
    ax.set_xlim(x0, x1); ax.set_ylim(y0, y1); ax.set_aspect("equal"); ax.axis("off")


def height(t):
    return 0.12 * t + 0.88 * t ** 2.2


def stairs(ax, cuts, S, column=None, label=False):
    """The curve on a square of side S, its stairs, the corner boxes, and the same boxes slid into a column at x = column."""
    ts = [i / 200 for i in range(201)]
    for u, v in zip(cuts, cuts[1:]):
        a, b, lo, hi = u * S, v * S, height(u) * S, height(v) * S
        ax.add_patch(Rectangle((a, 0), b - a, lo, fc=LGREEN, ec="white", lw=1))
        ax.add_patch(Rectangle((a, lo), b - a, hi - lo, fc=LAMBER, ec=AMBER, lw=1.2, zorder=3))
        if column is not None:
            ax.plot([b, column], [hi, hi], color=GREY, lw=0.7, ls=":", zorder=1)
            ax.add_patch(Rectangle((column, lo), b - a, hi - lo, fc=LAMBER, ec=AMBER, lw=1.2, zorder=3))
    ax.plot([t * S for t in ts], [height(t) * S for t in ts], color=BLUE, lw=3, zorder=5)
    ax.plot([0, S], [0, 0], color=INK, lw=1.2)
    if column is not None:
        w = max(v - u for u, v in zip(cuts, cuts[1:])) * S
        ax.add_patch(Rectangle((column, 0), w, S, fc="none", ec=PURPLE, lw=2.2, zorder=6))
        return w


# 1. The corners slide into one column
fig, ax = plt.subplots(figsize=(11, 6.6))
clean(ax, -2, 108, -14, 62)
S, col = 44, 58
cuts = [0, 0.2, 0.36, 0.46, 0.64, 0.8, 0.9, 1.0]
w = stairs(ax, cuts, S, col)
ax.text(-1, 58, "Slide every corner sideways into one column", fontsize=17, weight="bold", color=INK, va="center")
ax.text(S / 2, -3.5, "the curve, its stairs, and one corner per step", fontsize=12, color=GREY, ha="center", va="center")
ax.annotate("", (col + w, -2.5), (col, -2.5), arrowprops=dict(arrowstyle="<->", color=PURPLE, lw=1.6))
ax.text(col + w / 2, -6, "widest step", fontsize=12, color=PURPLE, ha="center", va="center")
ax.annotate("", (col + w + 3, S), (col + w + 3, 0), arrowprops=dict(arrowstyle="<->", color=PURPLE, lw=1.6))
ax.text(col + w + 5, S / 2, "total rise", fontsize=12, color=PURPLE, va="center")
ax.text(col + w + 5, S - 4, "The corners stack\nwithout overlap, so\nthey all fit in this box.", fontsize=11.5, color=INK, va="center", linespacing=1.4)
ax.text(-1, -11.5, "Finer steps make the column thinner, never taller. No formula for the curve is used, and the steps can be uneven.", fontsize=11.5, color=GREY, va="center")
save(fig, "one-column.png")

# 2. The column thins out
fig, axs = plt.subplots(1, 3, figsize=(12, 4.6))
for ax, n in zip(axs, [4, 8, 16]):
    clean(ax, -1, 62, -9, 50)
    stairs(ax, [i / n for i in range(n + 1)], 40, 47)
    ax.text(24, -5, f"{n} steps", fontsize=13, ha="center", va="center", color=INK, weight="bold")
fig.suptitle("Twice the steps, half the column: the corners vanish together", fontsize=16, weight="bold", color=INK, x=0.5, y=0.99)
save(fig, "thinning.png")

# 3. Composing two curves composes their layer aggregates
fig, ax = plt.subplots(figsize=(11, 6.2))
clean(ax, -4, 106, -16, 60)
ts = [i / 200 for i in range(201)]
f = lambda t: 6 + 40 * height(t)
W, bx = 60, 0.55
def region(t0, t1, base, col, z):
    xs = [t * W for t in ts if t0 <= t <= t1]
    ax.fill_between(xs, [base] * len(xs), [f(x / W) for x in xs], color=col, zorder=z, lw=0)
region(0, bx, f(0), LGREEN, 2)
region(bx, 1, f(bx), LBLUE, 2)
ax.add_patch(Rectangle((bx * W, f(0)), W - bx * W, f(bx) - f(0), fc=LPURPLE, ec=PURPLE, lw=2, zorder=3))
ax.plot([t * W for t in ts], [f(t) for t in ts], color=BLUE, lw=3, zorder=5)
ax.plot([0, W], [f(0)] * 2, color=INK, lw=1.2)
ax.plot([bx * W], [f(bx)], "o", color=INK, ms=7, zorder=6)
ax.text(bx * W - 2, f(bx) + 3, "b", fontsize=14, ha="right", color=INK)
ax.text(-1, f(0) - 4, "a", fontsize=14, color=INK, ha="center"); ax.text(W, f(0) - 4, "c", fontsize=14, color=INK, ha="center")
ax.text(27.2, f(0) + 2, "first area", fontsize=9.5, color=GREEN, ha="center", va="center", zorder=7)
ax.text((bx + 1) / 2 * W, f(0) + (f(bx) - f(0)) / 2, "rise × width", fontsize=11.5, color=PURPLE, ha="center", va="center", zorder=7)
ax.text(0.89 * W, f(bx) + 6, "second\narea", fontsize=11.5, color=BLUE, ha="center", va="center", zorder=7)
ax.text(-3, 56, "Join two curves and their layer aggregates compose", fontsize=17, weight="bold", color=INK, va="center")
ax.text(66, 40, "layer aggregates (a to c)\n   = (a to b) ∘₁ (b to c)", fontsize=12.5, color=INK, va="center", linespacing=1.6)
ax.text(66, 22, "lengths add\nfaces add, plus one rectangle\nboxes add, plus two slabs", fontsize=12, color=GREY, va="center", linespacing=1.8)
ax.text(-3, -10, "Areas are measured from the starting height. The rectangle is the cross term of the operation, so the split at b is exact.", fontsize=11, color=GREY, va="center")
save(fig, "compose.png")
