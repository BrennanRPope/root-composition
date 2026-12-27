"""Pictures for 4.1.7.2 (the straight path has the most ticks). Run by hand: python3 figures.py (needs matplotlib)."""
import math, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from checks import BENT, end
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY, SAND = "#1f5fa8", "#c8640f", "#5b6470", "#e9e3c9"


def marks(ax, a, b, count, color, size):
    dx, dy = b[0] - a[0], b[1] - a[1]; r = size / math.hypot(dx, dy)
    for i in range(1, count): x, y = a[0] + dx * i / count, a[1] + dy * i / count; ax.plot([x + dy * r, x - dy * r], [y - dx * r, y + dx * r], color=color, lw=2.2)


def rectangles():
    (s1, n1), (s2, n2) = BENT; mid, stop = tuple(map(float, s1)), tuple(map(float, end(BENT)))
    fig, (left, right) = plt.subplots(1, 2, figsize=(12.2, 5.2), gridspec_kw=dict(width_ratios=[1, 1.35]))
    left.plot([0, stop[0]], [0, stop[1]], color=BLUE, lw=3); marks(left, (0, 0), stop, 10, BLUE, .22)
    left.plot([0, mid[0], stop[0]], [0, mid[1], stop[1]], color=ORANGE, lw=3); marks(left, (0, 0), mid, 4, ORANGE, .22); marks(left, mid, stop, 4, ORANGE, .22)
    for p in ((0, 0), stop): left.plot(*p, "o", color="black", ms=12, zorder=5)
    left.text(8.4, 1.3, "straight: 10 ticks", color=BLUE, fontsize=13.5, ha="center", weight="bold"); left.text(2.4, 5.2, "bent: 8 ticks", color=ORANGE, fontsize=13.5, ha="center", weight="bold")
    left.annotate("", (11, -1.3), (0, -1.3), arrowprops=dict(arrowstyle="->", color=GREY)); left.text(5.5, -2.0, "time", color=GREY, fontsize=12, ha="center")
    left.annotate("", (-1.0, 5.4), (-1.0, -.4), arrowprops=dict(arrowstyle="->", color=GREY)); left.text(-1.35, 2.5, "space", color=GREY, fontsize=12, rotation=90, ha="right", va="center")
    left.set_xlim(-2.2, 11.8); left.set_ylim(-2.4, 6.3); left.set_aspect("equal"); left.axis("off"); left.set_title("Two ways from one point to another", fontsize=13.5)
    u1, v1, u2, v2 = 12, 4 / 3, 3, 16 / 3
    right.add_patch(plt.Rectangle((0, 0), u1 + u2, v1 + v2, fc=SAND, ec=BLUE, lw=3))
    for x, y, w, h in ((0, 0, u1, v1), (u1, v1, u2, v2)): right.add_patch(plt.Rectangle((x, y), w, h, fc="#f3b27a", ec=ORANGE, lw=2.4))
    right.plot([0, u1, u1 + u2], [0, v1, v1 + v2], color=ORANGE, lw=3); right.plot([0, u1 + u2], [0, v1 + v2], color=BLUE, lw=3)
    for p in ((0, 0), (u1 + u2, v1 + v2)): right.plot(*p, "o", color="black", ms=11, zorder=5)
    right.text(7.6, .42, "4 × 4", fontsize=14, color="black", ha="center", va="center"); right.text(13.5, 2.7, "4 × 4", fontsize=14, color="black", ha="center", va="center")
    right.text(4.6, 5.0, "the whole: 10 × 10", fontsize=14.5, color=BLUE, ha="center", weight="bold"); right.text(4.6, 4.2, "the ticks: (4 + 4) × (4 + 4)", fontsize=12.5, color=ORANGE, ha="center"); right.text(4.6, 3.5, "lost by the bend: 36", fontsize=12.5, color=GREY, ha="center")
    right.text(7.5, -.65, "time and place, added", fontsize=12, color=GREY, ha="center"); right.text(-.35, 3.3, "time less place", fontsize=12, color=GREY, rotation=90, ha="right", va="center")
    right.set_xlim(-1.3, 15.4); right.set_ylim(-1.2, 7.1); right.set_aspect("equal"); right.axis("off"); right.set_title("The same two, drawn by their two light readings", fontsize=13.5)
    save_small(fig, HERE / "sp1_rectangles.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def flat_at_the_top():
    fig, ax = plt.subplots(figsize=(11.4, 5.4)); count = lambda y: 2 * math.sqrt(25 - y * y); turn = 2.6
    ys = [i / 50 for i in range(-240, 241)]; ax.plot(ys, [count(y) for y in ys], color=ORANGE, lw=3); ax.plot(0, 10, "o", color=BLUE, ms=12, zorder=5)
    ax.text(0, 10.55, "straight: the most ticks, and flat there", color=BLUE, fontsize=13.5, ha="center", weight="bold")
    for i in range(-9, 10):
        y = i / 2; a = turn * (count(y) - 10); near = abs(y) <= 1; color = BLUE if near else GREY
        ax.annotate("", (y + .2 * math.sin(a), 1.4 + .75 * math.cos(a)), (y - .2 * math.sin(a), 1.4 - .75 * math.cos(a)), arrowprops=dict(arrowstyle="-|>", color=color, lw=2.6 if near else 1.8, mutation_scale=14))
    ax.text(0, 2.75, "these nearly agree", color=BLUE, fontsize=12.5, ha="center"); ax.text(2.95, 2.75, "these point every which way", color=GREY, fontsize=12.5, ha="center"); ax.text(-2.95, 2.75, "these point every which way", color=GREY, fontsize=12.5, ha="center")
    ax.text(0, .0, "how far to the side the path bends", color=GREY, fontsize=12.5, ha="center"); ax.text(-5.35, 7, "ticks", color=ORANGE, fontsize=13, rotation=90, va="center")
    for v in (4, 6, 8, 10): ax.text(-5.0, v, str(v), color=GREY, fontsize=11, ha="right", va="center"); ax.plot([-4.9, 4.9], [v, v], color="#dfe3e8", lw=1, zorder=0)
    ax.set_xlim(-5.6, 5.2); ax.set_ylim(-.4, 11.2); ax.axis("off")
    save_small(fig, HERE / "sp2_flat_at_the_top.png", dpi=110, bbox_inches="tight"); plt.close(fig)


if __name__ == "__main__":
    rectangles(); flat_at_the_top()
