"""Pictures for 4.1.7.1 (the ticks along a bent path). Run by hand: python3 figures.py (needs matplotlib)."""
import math, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from checks import WAVE, corner, ticks, turns
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY = "#1f5fa8", "#c8640f", "#5b6470"


def places(path):
    at = [(0.0, 0.0)]
    for (t, x), _ in path: at.append((at[-1][0] + float(t), at[-1][1] + float(x)))
    return at


def straight_and_wavy():
    wave = places(WAVE); ink = sum(math.dist(a, b) for a, b in zip(wave, wave[1:]))
    fig, ax = plt.subplots(figsize=(11.6, 5.6))
    ax.plot([0, 18], [0, 0], color=BLUE, lw=3); ax.plot(range(1, 18), [0] * 17, "|", color=BLUE, ms=15, mew=2.4)
    ax.plot(*zip(*wave), color=ORANGE, lw=3, solid_joinstyle="round")
    for a, b, c in zip(wave, wave[1:], wave[2:]):
        dx, dy = c[0] - a[0], c[1] - a[1]; r = .33 / math.hypot(dx, dy); ax.plot([b[0] + dy * r, b[0] - dy * r], [b[1] - dx * r, b[1] + dx * r], color=ORANGE, lw=2.4)
    for x in (0, 18): ax.plot(x, 0, "o", color="black", ms=15, zorder=5)
    ax.text(-.2, -.95, "they part", ha="center", fontsize=12.5, color=GREY); ax.text(18.9, -.95, "they meet", ha="center", fontsize=12.5, color=GREY)
    ax.text(4.6, .45, "stays: 18 ticks", color=BLUE, fontsize=15, ha="center", weight="bold")
    ax.text(11.5, 2.9, f"wanders: {ticks(WAVE)} ticks", color=ORANGE, fontsize=15, ha="center", weight="bold")
    ax.text(11.5, 2.2, f"on a line {ink / 18 - 1:.0%} longer", color=ORANGE, fontsize=12.5, ha="center")
    ax.annotate("", (18, -4.6), (0, -4.6), arrowprops=dict(arrowstyle="->", color=GREY, lw=1.4)); ax.text(9, -5.25, "time", color=GREY, fontsize=12.5, ha="center")
    ax.annotate("", (-1.5, 3), (-1.5, -3), arrowprops=dict(arrowstyle="<->", color=GREY, lw=1.4)); ax.text(-1.85, 0, "space", color=GREY, fontsize=12.5, rotation=90, ha="center", va="center")
    ax.set_xlim(-2.4, 19.6); ax.set_ylim(-5.6, 4.3); ax.set_aspect("equal"); ax.axis("off"); ax.set_title("More ink, fewer ticks (each mark across a line is one tick)", fontsize=15)
    save_small(fig, HERE / "bp1_straight_and_wavy.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def what_a_turn_costs():
    fig, (left, right) = plt.subplots(1, 2, figsize=(11.6, 4.3), gridspec_kw=dict(width_ratios=[1.15, 1]))
    left.plot([0, 5, 10], [0, 3, 0], color=ORANGE, lw=4); left.plot(5, 3, "o", color="white", mec="black", mew=2, ms=15, zorder=5)
    for f in (.25, .5, .75):
        for a, b, s in (((0, 0), (5, 3), 1), ((5, 3), (10, 0), -1)):
            x, y = a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1]); left.plot([x - s * .17, x + s * .17], [y + .28, y - .28], color=ORANGE, lw=2.6)
    left.text(1.7, 1.95, "4 ticks", fontsize=14, color=ORANGE, ha="center"); left.text(8.3, 1.95, "4 ticks", fontsize=14, color=ORANGE, ha="center")
    left.text(5, 3.6, "the instant of turning: nothing", fontsize=14, ha="center"); left.text(5, .55, "travel costs time", fontsize=13, color=GREY, ha="center")
    left.set_xlim(-.4, 10.4); left.set_ylim(-.6, 4.5); left.set_aspect("equal"); left.axis("off")
    rows = [("stays", 18, BLUE), ("wavy line, turns free", ticks(WAVE), ORANGE), ("wavy line, a tick for each corner", int(ticks(WAVE) + turns(WAVE, corner)), GREY)]
    for i, (name, value, color) in enumerate(rows):
        right.barh(-i, value, color=color, height=.42); right.text(value + .5, -i, str(value), va="center", fontsize=14, color=color, weight="bold"); right.text(0, -i + .33, name, fontsize=12.5, color=color, bbox=dict(fc="white", ec="none", pad=1.5))
    right.axvline(18, color=BLUE, lw=1.2, ls="--"); right.set_xlim(0, 30); right.set_ylim(-2.45, .75); right.axis("off")
    fig.suptitle("Travel costs ticks, turns don't. If turns did, wiggling would beat the clock that stays", fontsize=14, y=.99)
    save_small(fig, HERE / "bp2_what_a_turn_costs.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def two_ways_round():
    fig, axes = plt.subplots(1, 2, figsize=(11.6, 4.2)); step = math.atan2(3, 4)
    for ax, field in zip(axes, (False, True)):
        if field: ax.fill([0, 5, 10, 5], [0, 3, 0, -3], color="#e9e3c9", zorder=0)
        for side, color in ((1, BLUE), (-1, ORANGE)):
            ax.plot([0, 5, 10], [0, 3 * side, 0], color=color, lw=3); ax.text(5, 3.4 * side, "8 ticks", color=color, fontsize=13, ha="center", va="center" if side < 0 else "bottom")
            turn = 8 * step + (side * math.pi / 2 if field else 0); at = (12.7, 1.6 * side)
            ax.annotate("", (at[0] + 1.3 * math.cos(turn), at[1] + 1.3 * math.sin(turn)), (at[0] - 1.3 * math.cos(turn), at[1] - 1.3 * math.sin(turn)), arrowprops=dict(arrowstyle="-|>", color=color, lw=3, mutation_scale=18))
        for x in (0, 10): ax.plot(x, 0, "o", color="black", ms=11, zorder=5)
        ax.set_xlim(-.6, 14.6); ax.set_ylim(-4.2, 4.3); ax.set_aspect("equal"); ax.axis("off")
        ax.set_title("the area between them turns it too" if field else "the arrow goes only by the count", fontsize=13.5)
    fig.suptitle("Two ways round, the same eight ticks: do the arrows agree when they meet?", fontsize=14, y=1.03)
    save_small(fig, HERE / "bp3_two_ways_round.png", dpi=110, bbox_inches="tight"); plt.close(fig)


if __name__ == "__main__":
    straight_and_wavy(); what_a_turn_costs(); two_ways_round()
