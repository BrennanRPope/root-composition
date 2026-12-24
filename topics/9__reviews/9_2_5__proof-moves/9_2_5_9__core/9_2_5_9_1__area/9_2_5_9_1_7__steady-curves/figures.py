"""Page 9.2.5.9.1.7: a curve that never stops is never read as rest.
Run: python3 figures.py (writes figures/, 256 colours). Needles and readings are worked out by needle.py."""
import os
from math import exp, cos, sin
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from needle import needle, bend, loop, out_and_back, corner, there_and_back, by_clock

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE = "#1f2933", "#5b6770", "#d5dade"
BLUE, GREEN, AMBER, PURPLE, RED = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0", "#b83232"


def save(fig, name):
    save_small(fig, os.path.join(here, "figures", name), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)


def arrow(ax, p, q, col, lw=2.8, undone=False, size=17, z=5):
    ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, ls=(0, (3, 1.6)) if undone else "-", shrinkA=0, shrinkB=0, mutation_scale=size), zorder=z)


def bare(ax):
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values(): s.set_visible(False)


# 1. The trade sweeps nothing on balance, and shows in the layer aggregates from the second stride on
fig, (l, r) = plt.subplots(1, 2, figsize=(12, 5.2))
a, b, c = (1.8, .68), (.6, 1.4), (-.4, 2.0)
plus = lambda p, q, s=1: (p[0] + s * q[0], p[1] + s * q[1])
one = [(0, 0), a, plus(a, b, -1), plus(plus(a, b, -1), c)]
two = [(0, 0), c, plus(c, b, -1), plus(plus(c, b, -1), a)]


def meet(p, q, u, v):
    d, e = plus(q, p, -1), plus(v, u, -1); w = plus(u, p, -1)
    t = (w[0] * e[1] - w[1] * e[0]) / (d[0] * e[1] - d[1] * e[0]); return plus(p, d, t)


low, high = meet(one[0], one[1], one[2], one[3]), meet(two[0], two[1], two[2], two[3])
l.add_patch(Polygon([one[0], low, one[3], high], color="#fce2c4", zorder=1))
l.add_patch(Polygon([low, one[1], one[2]], color="#cddef3", zorder=1)); l.add_patch(Polygon([high, two[1], two[2]], color="#cddef3", zorder=1))
for w, cols in ((one, (AMBER, GREY, BLUE)), (two, (BLUE, GREY, AMBER))):
    for i in range(3): arrow(l, w[i], w[i + 1], cols[i], undone=(i == 1))
for (x, y), t, col in (((.75, .16), "a", AMBER), ((1.86, .02), "undo b", GREY), ((1.02, .72), "c", BLUE), ((-.32, 1.02), "c", BLUE), ((-1.06, 1.34), "undo b", GREY), ((-.45, .68), "a", AMBER)):
    l.text(x, y, t, color=col, fontsize=13, fontweight="bold", ha="center", va="center")
for p, t, dy in ((one[0], "start", -.15), (one[3], "end", .13)): l.plot(*p, "o", color=INK, ms=8, zorder=6); l.text(p[0], p[1] + dy, t, ha="center", va="center", fontsize=12)
l.set_aspect("equal"); bare(l); l.set_title("The trade sweeps nothing on balance:\nthe two shaded kinds of area cancel", fontsize=13, loc="left")
for n, col, lab in ((1, INK, "1 stride"), (2, GREEN, "2 strides"), (4, BLUE, "4 strides"), (0, RED, "a curve")):
    k = (1 - (1 / n if n else 0)) / 2; xs = [i / 50 for i in range(101)]
    r.plot(xs, [k * x * x for x in xs], color=col, lw=2.6)
    if n != 1: r.plot([0, 2], [0, 4 * k], color=col, lw=1.3, ls="--")
    r.plot([0, 1, 2], [0, k, 4 * k], "o", color=col, ms=8); r.text(2.08, 4 * k, lab, color=col, fontsize=12, fontweight="bold", va="center")
for x, t in ((0, "b"), (1, "c"), (2, "a")): r.text(x, -.16, t, ha="center", va="center", fontsize=14, fontweight="bold")
r.set_xlim(-.1, 2.75); r.set_ylim(-.3, 2.15); bare(r); r.set_ylabel("second layer of the step", fontsize=11, color=GREY)
r.set_title("Cut each step finer and the tips leave their line:\nno straight line meets a bent one three times", fontsize=13, loc="left")
save(fig, "the-trade-shows.png")

# 2. The needle follows a gentle turn, and gets stuck only at straight back
fig, (l, r) = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw=dict(width_ratios=(1.15, 1)))
T, n = 4.0, 8000; path = [(0.0, 0.0)]
for i in range(n): u = bend((i + .5) * T / n); path.append((path[-1][0] + u[0] * T / n, path[-1][1] + u[1] * T / n))
l.plot(*zip(*path), color=PALE, lw=7, solid_capstyle="round", zorder=1)
for lam, col, w in ((2, AMBER, 2.2), (12, BLUE, 2.2)):
    o = needle(bend, T, lam, n)
    for i in range(400, n + 1, 950): z = o[i][0]; arrow(l, path[i], (path[i][0] + .42 * z[0], path[i][1] + .42 * z[1]), col, lw=w, size=13)
    l.plot([], [], color=col, lw=3, label=f"needle at strength {lam}")
l.plot(0, 0, "o", color=INK, ms=7); l.text(0, -.14, "start", ha="center", fontsize=11)
l.set_aspect("equal"); bare(l); l.legend(frameon=False, fontsize=11, loc="lower right"); l.set_title("The needle follows the curve,\ncloser when it is read more strongly", fontsize=13, loc="left")
for deg, col in ((60, GREEN), (120, BLUE), (170, AMBER), (180, RED)):
    o = needle(corner(deg), 2.0, 6, 8000); xs, ps = [], []
    for i in range(0, 8001, 8):
        t = i / 4000; u = corner(deg)(t + 1e-9); xs.append(t); ps.append(u[0] * o[i][0][0] + u[1] * o[i][0][1])
    r.plot(xs, ps, color=col, lw=2.6, label=f"turn of {deg}°" if deg < 180 else "straight back")
r.axhline(1, color=PALE, lw=1.4, zorder=0); r.axhline(-1, color=RED, lw=1.2, ls=":", zorder=0); r.text(.02, -.96, "the wall: straight back", color=RED, fontsize=11, va="bottom")
r.set_xlabel("time walked (the corner is at 1)", fontsize=11); r.set_ylabel("pull of the needle along the walk", fontsize=11); r.legend(frameon=False, fontsize=10.5, loc="center left", bbox_to_anchor=(.01, .4))
for s in ("top", "right"): r.spines[s].set_visible(False)
r.set_title("After a corner the pull climbs back to 1,\nunless the turn is straight back", fontsize=13, loc="left")
save(fig, "the-needle.png")

# 3. What the reading says
fig, (l, r) = plt.subplots(1, 2, figsize=(12, 4.4), gridspec_kw=dict(width_ratios=(1, 1.25)))


def draw(ax, u, T, at, col, shift=0.0):
    p = [at]
    for i in range(800): v = u((i + .5) * T / 800); p.append((p[-1][0] + v[0] * T / 800, p[-1][1] + v[1] * T / 800))
    if shift: p = [(x, y + shift * i / 800) for i, (x, y) in enumerate(p)]
    ax.plot(*zip(*p), color=col, lw=3); ax.plot(*at, "o", color=INK, ms=8, zorder=5); return p


long_loop = lambda t: loop(t / 4)
draw(l, long_loop, 4, (0, 0), BLUE); l.text(0, .64, "a loop\nof length 4", ha="center", va="center", color=BLUE, fontsize=12, fontweight="bold")
draw(l, out_and_back, 4, (1.3, .35), RED, shift=.09); l.text(2.05, .1, "walked and walked back,\nlength 4", ha="center", va="top", color=RED, fontsize=12, fontweight="bold")
l.set_aspect("equal"); l.set_xlim(-.9, 3.2); bare(l); l.set_title("Both end where they started", fontsize=13, loc="left")
lams = [.25 * i for i in range(25)]                                     # past 6, rounding pushes the red walk off its wall
r.plot(lams, [4 * x for x in lams], color=PALE, lw=5, label="strength times length"); r.plot(lams, [needle(long_loop, 4, x, 8000)[-1][1] for x in lams], color=BLUE, lw=2.8, label="the loop")
r.plot(lams, [needle(out_and_back, 4, x, 8000)[-1][1] for x in lams], color=RED, lw=2.8, label="walked and walked back")
r.set_xlabel("strength of the reading", fontsize=11); r.set_ylabel("logarithm of the reading", fontsize=11); r.legend(frameon=False, fontsize=11)
for s in ("top", "right"): r.spines[s].set_visible(False)
r.set_title("One reading grows with the length,\nthe other stays at rest", fontsize=13, loc="left")
save(fig, "loop-or-back.png")

# 4. There and back: one curve by two clocks, or two curves
fig, (l, r) = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw=dict(width_ratios=(1, 1.2)))
first = lambda t: bend(t); second = lambda t: (cos(1.5 * sin(t) - .9 * sin(t) ** 2), sin(1.5 * sin(t) - .9 * sin(t) ** 2))


def places(u, T, n=1200):
    p = [(0.0, 0.0)]
    for i in range(n): v = u((i + .5) * T / n); p.append((p[-1][0] + v[0] * T / n, p[-1][1] + v[1] * T / n))
    return p


for u, col, name in ((first, BLUE, "the first curve"), (second, AMBER, "a different curve")):
    p = places(u, 3.0); l.plot(*zip(*p), color=col, lw=3, label=name)
    q, e = p[400], p[402]; arrow(l, q, e, col, size=22); l.plot(*p[-1], "o", color=col, ms=8, zorder=6)
l.plot(0, 0, "o", color=INK, ms=8, zorder=6); l.text(0, -.12, "start", ha="center", fontsize=11)
l.set_aspect("equal"); bare(l); l.legend(frameon=False, fontsize=11, loc="lower right"); l.set_title("Walk along one curve,\nthen back along the other", fontsize=13, loc="left")
one = by_clock(first, 3.0, lambda x: 3 * x, 1500); clock = by_clock(first, 3.0, lambda x: 3 * x * (1 + x) / 2, 1500); other = by_clock(second, 3.0, lambda x: 3 * x, 1500)
ws = [-20 + .5 * i for i in range(61)]
r.plot(ws, [there_and_back(one, other, w, 1500) for w in ws], color=AMBER, lw=2.8, label="a different curve")
r.plot(ws, [there_and_back(one, clock, w, 1500) for w in ws], color=BLUE, lw=2.8, label="the same curve, another clock")
r.axvline(0, color=PALE, lw=1.4, zorder=0); r.set_ylim(-1.5, 12)
r.text(-19.5, 2.2, "below 0 every\nreading only turns", color=GREY, fontsize=11, va="bottom"); r.text(1.9, 6.0, "above 0 a reading\ngrows, unless there\nand back is rest", color=GREY, fontsize=11, va="bottom")
r.set_xlabel("square of the strength", fontsize=11); r.set_ylabel("reading of there and back", fontsize=11); r.legend(frameon=False, fontsize=10.5, loc="upper left")
for s in ("top", "right"): r.spines[s].set_visible(False)
r.set_title("Bounded on both sides means it never leaves 1", fontsize=13, loc="left")
save(fig, "there-and-back.png")
