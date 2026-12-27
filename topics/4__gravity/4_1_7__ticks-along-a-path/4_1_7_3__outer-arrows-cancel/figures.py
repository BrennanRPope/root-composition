"""Pictures for 4.1.7.3 (the outer arrows cancel). Run by hand: python3 figures.py (needs matplotlib)."""
import math, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from checks import to_the_side, turn_time, turns_in_three_ways, ways
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY, SAND = "#1f5fa8", "#c8640f", "#5b6470", "#e9e3c9"


def where_to_turn(home=12, shown=(4, 5)):
    fig, ax = plt.subplots(figsize=(11.4, 5.9)); place = lambda a, b: (float(turn_time(home, a, b)), math.sqrt(to_the_side(home, a, b)))
    ax.plot([0, home / 2, home, home / 2, 0], [0, home / 2, 0, -home / 2, 0], color="#c9ced6", lw=1.4, ls="--")
    for a, b in ways(home):
        t, y = place(a, b); lost = home - a - b; shade = plt.cm.YlOrBr(.95 - .75 * (lost - 1) / (home - 3))
        for side in (1, -1): ax.plot(t, side * y, "o", color=shade, ms=8.5, mec="white", mew=.6, zorder=3)
    t, y = place(*shown); ax.plot([0, t, home], [0, y, 0], color=ORANGE, lw=3, zorder=2); ax.plot(t, y, "o", color=ORANGE, ms=13, mec="black", zorder=5)
    ax.plot([0, home], [0, 0], color=BLUE, lw=3.4); [ax.plot([i, i], [-.13, .13], color=BLUE, lw=2.2) for i in range(1, home)]
    for x in (0, home): ax.plot(x, 0, "o", color="black", ms=10, zorder=6)
    ax.text(home + .3, 0, f"stays: {home} ticks", color=BLUE, fontsize=13, va="center"); ax.text(8.4, 4.4, f"out {shown[0]}, back {shown[1]}:\n{home - sum(shown)} ticks lost", color=ORANGE, fontsize=13)
    ax.text(3.1, 4.4, "as fast as light", color=GREY, fontsize=11.5, rotation=45, ha="center", va="center"); ax.text(home / 2, -6.7, "time, for the one that stays", color=GREY, fontsize=12.5, ha="center")
    ax.set_xlim(-.6, 14.8); ax.set_ylim(-7, 6.3); ax.set_aspect("equal"); ax.axis("off"); save_small(fig, HERE / "oc1_where_to_turn.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def end_to_end(home=70, each=2 * math.pi / 13):
    fig, ax = plt.subplots(figsize=(8.8, 8.8)); x = y = 0.0; points = [(x, y)]
    for lost in range(1, home - 1): x += (home - lost - 1) * math.cos(-each * lost); y += (home - lost - 1) * math.sin(-each * lost); points.append((x, y))
    for i, (p, r) in enumerate(zip(points, points[1:])): ax.annotate("", r, p, arrowprops=dict(arrowstyle="-|>", color=plt.cm.YlOrBr(.95 - .7 * i / len(points)), lw=2.2, mutation_scale=11, shrinkA=0, shrinkB=0))
    ax.plot([p[0] for p in points], [p[1] for p in points], alpha=0)
    ax.plot(0, 0, "o", color="black", ms=10, zorder=5); ax.plot(x, y, "o", color=BLUE, ms=11, zorder=6); ax.annotate("", (x, y), (0, 0), arrowprops=dict(arrowstyle="-|>", color=BLUE, lw=3.2, mutation_scale=20), zorder=5)
    many = (home - 1) * (home - 2) // 2; ax.text(.5, 1.02, f"{many:,} arrows, laid end to end, come to {math.hypot(x, y):.0f} arrow lengths", fontsize=13.5, color=BLUE, weight="bold", ha="center", transform=ax.transAxes)
    ax.text(-6, 5, "start: the paths that\nlose one tick", fontsize=12, color="black", ha="right"); ax.set_aspect("equal"); ax.axis("off"); ax.margins(.08)
    save_small(fig, HERE / "oc2_end_to_end.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def how_many(home=20):
    fig, (left, right) = plt.subplots(1, 2, figsize=(11.8, 4.4)); one = {lost: home - lost - 1 for lost in range(1, home - 1)}; many = turns_in_three_ways(home)
    left.bar(list(one), list(one.values()), color=ORANGE, width=.72); right.bar(list(many), list(many.values()), color=ORANGE, width=.6)
    for lost, n in many.items(): right.text(lost, n + 9e4, f"{n:,}", ha="center", fontsize=11, color="black")
    for ax, title in ((left, "One turn: fewer ways to lose more"), (right, "Any number of turns: more ways, at first")): ax.set_title(title, fontsize=13); ax.set_xlabel("ticks lost", fontsize=12, color=GREY); ax.spines[["top", "right", "left"]].set_visible(False); ax.set_yticks([])
    left.text(1, home - 1.6, str(home - 2), ha="center", fontsize=11); left.text(home - 2, 1.35, "1", ha="center", fontsize=11); left.set_xticks([1, 5, 10, 15, 18]); right.set_xticks(list(many)); left.set_ylabel("how many paths", fontsize=12, color=GREY)
    fig.tight_layout(); save_small(fig, HERE / "oc3_how_many.png", dpi=110, bbox_inches="tight"); plt.close(fig)


if __name__ == "__main__":
    where_to_turn(); end_to_end(); how_many()
