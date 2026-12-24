"""Figures for page 0.1.8.1 (the sign-symmetric composition).

Run: python3 figures.py  (writes figures/two-rulers.png, figures/slope.png and figures/two-books.png, 256 colours)
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from fractions import Fraction as F
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

OUT = pathlib.Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)
BLUE, ORANGE, INK, SOFT, GRID = "#257de0", "#f47230", "#191919", "#666666", "#dddddd"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": GRID, "axes.labelcolor": SOFT,
                     "xtick.color": SOFT, "ytick.color": SOFT, "axes.spines.top": False, "axes.spines.right": False})
MINUS = "\u2212"


def show(x):
    return str(x).replace("-", MINUS)


def mirrored(slope):
    """The sign-symmetric number of a change by this factor: over the smaller end."""
    return (slope - 1) / min(slope, F(1))


# ---------------------------------------------------------------- 1. the same steps on two rulers
steps = [(F(1, 4), "a quarter"), (F(1, 2), "half"), (F(1), "same"), (F(2), "double"), (F(4), "four times")]
fig, ax = plt.subplots(figsize=(13, 4.4))
lo, hi, top, bot = -4.1, 3.3, 1.0, 0.0
ax.add_patch(Rectangle((lo, top - 0.09), -1 - lo, 0.18, color="#e4e4e4", lw=0))
ax.plot([-1, hi], [top, top], color=INK, lw=1.4)
ax.plot([lo, hi], [bot, bot], color=INK, lw=1.4)
ax.plot([lo], [bot], "<", color=INK, ms=8)
ax.plot([-1, -1], [top - 0.14, top + 0.14], color=INK, lw=3)
ax.text((lo - 1) / 2, top, "past the wall: slopes below 0", ha="center", va="center", color="#555555", fontsize=10)
ax.text(-1.05, top + 0.17, f"the wall, {MINUS}1", ha="right", va="bottom", fontsize=11, weight="bold")
ax.text(lo, bot + 0.09, "no wall", ha="left", va="bottom", color=SOFT, fontsize=10)
for s, name in steps:
    a, b = s - 1, mirrored(s)
    c = INK if s == 1 else (BLUE if s > 1 else ORANGE)
    ax.plot([a, b], [top, bot], color=c, lw=2, zorder=2)
    ax.plot([a, b], [top, bot], "o", color=c, ms=8, mec="white", mew=1.5, zorder=3)
    lift = 0.36 if s == F(1, 4) else 0.13                       # -3/4 and -1/2 sit close together
    if s == F(1, 4):
        ax.plot([a, a], [top + 0.06, top + lift - 0.01], color=SOFT, lw=0.8)
    ax.text(a, top + lift, show(a), ha="center", va="bottom", fontsize=11)
    ax.text(b, bot - 0.12, f"{show(b)}\n{name}", ha="center", va="top", fontsize=11)
ax.text(hi + 0.15, top, "Today's number:\nchange over the start", va="center", fontsize=11)
ax.text(hi + 0.15, bot, "Mirrored number:\nchange over the smaller end", va="center", fontsize=11)
ax.set_xlim(lo - 0.2, hi + 2.3); ax.set_ylim(-0.5, 1.6); ax.axis("off")
save_small(fig, OUT / "two-rulers.png", dpi=130, bbox_inches="tight"); plt.close(fig)

# ---------------------------------------------------------------- 2. the slope each number stands for
fig, ax = plt.subplots(figsize=(8.2, 4.8))
n = 400
left = [-5 + 5 * i / n for i in range(n + 1)]
ax.axhspan(-1.6, 0, color="#eeeeee", lw=0)
ax.axhline(0, color=INK, lw=1); ax.axvline(0, color=GRID, lw=1)
ax.plot([-2.6, 3], [-1.6, 4], color=BLUE, lw=2, zorder=3)
ax.plot(left, [1 / (1 - x) for x in left], color=ORANGE, lw=2, zorder=4)
ax.plot([0, 3], [1, 4], color=ORANGE, lw=2, ls=(0, (5, 5)), zorder=5)
ax.plot([-1], [0], "o", color=BLUE, ms=9, mec="white", mew=1.5, zorder=6)
ax.plot([0], [1], "o", color=INK, ms=8, mec="white", mew=1.5, zorder=6)
ax.annotate("wall: the line goes flat", xy=(-1, 0), xytext=(-0.55, -0.62), arrowprops=dict(arrowstyle="-", color=SOFT), color=INK)
ax.annotate("seam at 0: the two meet with the same tilt,\nthen bend apart", xy=(0, 1), xytext=(0.35, 0.5), color=INK, va="center",
            arrowprops=dict(arrowstyle="-", color=SOFT))
ax.text(-4.9, 0.55, "mirrored: 1/(1 + size), never reaches 0", color=INK)
ax.text(-4.9, -0.8, "slopes below 0: only today's\noperation gets here", color=SOFT, va="center")
ax.text(1.75, 3.35, "gains: the same line", ha="right", color=INK)
ax.text(-2.32, -1.25, "today", ha="right", color=INK)
ax.set_xlim(-5, 3); ax.set_ylim(-1.6, 4); ax.set_xlabel("the number x"); ax.set_ylabel("the slope it stands for")
save_small(fig, OUT / "slope.png", dpi=130, bbox_inches="tight"); plt.close(fig)

# ---------------------------------------------------------------- 3. two books, read against the smaller


def book(ax, x0, y0, w, h, colour, label):
    """A (1 + a) by (1 + b) block of cells; the first cell is the 'nothing yet' corner."""
    for i in range(w):
        for j in range(h):
            first = i == j == 0
            ax.add_patch(Rectangle((x0 + i + 0.04, y0 + j + 0.04), 0.92, 0.92, lw=1.5, ec=colour,
                                   fc="white" if first else colour, alpha=1))
    ax.text(x0, y0 + h + 0.15, label, ha="left", va="bottom", fontsize=11)


fig, axes = plt.subplots(1, 2, figsize=(13, 3.9), gridspec_kw={"width_ratios": [8.8, 12.4]})
ax = axes[0]
ax.set_title(f"3 with {MINUS}2", loc="left", fontsize=13)
book(ax, 0, 2.6, 4, 1, BLUE, "gains: 1 + 3 = 4")
book(ax, 0, 0.2, 3, 1, ORANGE, "losses: 1 + 2 = 3")
ax.plot([3, 3], [1.35, 2.55], color=INK, lw=1.2, ls=":")
ax.text(4.35, 1.9, f"gains are ahead by 1 cell\nthe smaller book has 3\n\nanswer: 1/3", va="center", fontsize=11.5)
ax = axes[1]
ax.set_title(f"{MINUS}2 with {MINUS}3", loc="left", fontsize=13)
book(ax, 0, 2.6, 1, 1, BLUE, "gains: 1, nothing yet")
book(ax, 4.2, 0.3, 3, 4, ORANGE, "losses: 3 by 4 = 12")
ax.text(7.6, 1.9, f"losses are ahead by 11 cells\nthe smaller book has 1\n\nanswer: {MINUS}11", va="center", fontsize=11.5)
for ax, w in zip(axes, (8.8, 12.4)):
    ax.set_xlim(-0.1, w); ax.set_ylim(0, 5.1); ax.set_aspect("equal"); ax.axis("off")
save_small(fig, OUT / "two-books.png", dpi=130, bbox_inches="tight"); plt.close(fig)
print("wrote", ", ".join(sorted(p.name for p in OUT.glob("*.png"))))
