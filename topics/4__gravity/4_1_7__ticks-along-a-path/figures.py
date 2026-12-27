"""Pictures for 4.1.7 (the ticks along a path). Run by hand: python3 figures.py (needs matplotlib)."""
import math, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY, FAINT = "#1f5fa8", "#c8640f", "#5b6470", "#c9ced6"
TURN = 2 * math.pi / 8


def counter(ax, x, y, count, name, color):
    ax.add_patch(plt.Rectangle((x, y), 2.5, 1.5, fc="white", ec=color, lw=2.5)); ax.text(x + 1.25, y + .75, str(count), fontsize=30, color=color, ha="center", va="center", weight="bold")
    ax.text(x + 1.25, y - .32, name, fontsize=12, color=color, ha="center", va="center")


def step_counters():
    fig, ax = plt.subplots(figsize=(10.4, 6.6))
    for n in range(1, 6):
        xs = [i / 40 for i in range(-40, 181)]; ax.plot(xs, [math.sqrt(n * n + x * x) for x in xs], color=FAINT, lw=1.3, zorder=0)
    ax.plot([0, 0], [0, 5], color=BLUE, lw=3); ax.plot([0, 3], [0, 5], color=ORANGE, lw=3)
    ax.plot([0, 5.6], [0, 5.6], color=GREY, lw=1, ls=":"); ax.text(4.95, 4.45, "light", color=GREY, fontsize=12)
    for n in range(1, 6): ax.plot(0, n, "o", color=BLUE, ms=9); ax.text(-.28, n, str(n), color=BLUE, fontsize=14, ha="right", va="center")
    for n in range(1, 5): ax.plot(3 * n / 4, 5 * n / 4, "o", color=ORANGE, ms=9); ax.text(3 * n / 4 + .26, 5 * n / 4 - .1, str(n), color=ORANGE, fontsize=14, ha="left", va="center")
    ax.plot([-.1, 3.1], [5, 5], color=GREY, lw=1, ls="--"); ax.text(1.5, 5.26, "", color=GREY)
    ax.text(0, -.3, "they part", color=GREY, fontsize=12, ha="center")
    counter(ax, 6.6, 3.7, 5, "stayed", BLUE); counter(ax, 6.6, 1.2, 4, "went straight on, fast", ORANGE)
    ax.annotate("", (-1.25, 4.3), (-1.25, 1.2), arrowprops=dict(arrowstyle="->", color=GREY)); ax.text(-1.45, 2.7, "time", color=GREY, fontsize=12, rotation=90, ha="right", va="center")
    ax.text(3.0, -.3, "a grey curve joins equal counts", color=GREY, fontsize=12, ha="center")
    ax.set_xlim(-1.9, 9.7); ax.set_ylim(-.6, 6); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("Two step counters: when the one that stayed shows 5, the other shows 4", fontsize=14)
    save_small(fig, HERE / "tp1_two_step_counters.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def two_arrows():
    fig, axes = plt.subplots(1, 6, figsize=(12.4, 3.7)); step = math.atan2(3, 4)
    for d, ax in enumerate(axes):
        end = (1 + math.cos(d * step), math.sin(d * step)); size = end[0] ** 2 + end[1] ** 2
        for a, b, c in (((0, 0), (1, 0), BLUE), ((1, 0), end, ORANGE)): ax.annotate("", b, a, arrowprops=dict(arrowstyle="-|>", color=c, lw=2.6, shrinkA=0, shrinkB=0, mutation_scale=15))
        ax.plot([0, end[0]], [0, end[1]], color=GREY, lw=1.6, ls="--"); ax.set_xlim(-.25, 2.2); ax.set_ylim(-.3, 1.25); ax.set_aspect("equal"); ax.axis("off")
        ax.add_patch(plt.Rectangle((.35, -1.25), 1.25, .6, fc=str(size / 4), ec=GREY, lw=1.2, clip_on=False))
        ax.text(.97, 1.42, ["same count", "1 tick more"][d] if d < 2 else f"{d} ticks more", ha="center", fontsize=12); ax.text(.97, -1.6, f"{size:.2f}", ha="center", fontsize=12, color=GREY)
    fig.suptitle("Two arrows add. Bright or dark goes by the difference in ticks, and by nothing else", fontsize=14, y=.84)
    save_small(fig, HERE / "tp2_only_the_difference_shows.png", dpi=110, bbox_inches="tight"); plt.close(fig)


if __name__ == "__main__":
    step_counters(); two_arrows()
