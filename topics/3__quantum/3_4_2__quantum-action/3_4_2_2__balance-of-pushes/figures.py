"""The pictures of 3.4.2.2: refraction and three mirrors; the four pushes at an event, and a balance as the middle of a mirror."""
import cmath, math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 4, "tools"))
from figure_save import overlapping_words, save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, GREY, BLUE, ORANGE, GOLD, WATER = "#191919", "#666666", "#1f6fc4", "#d9620f", "#b98a00", "#e3eef8"
plt.rcParams.update({"font.size": 15, "text.color": INK})
fig, (a, b) = plt.subplots(1, 2, figsize=(14, 9.2), gridspec_kw=dict(width_ratios=[1.25, 1]))
fig.subplots_adjust(left=.01, right=.99, top=.99, bottom=.01, wspace=.03)
def arrow(ax, p, q, c, w=4): ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=c, lw=w, mutation_scale=24, shrinkA=0, shrinkB=0), zorder=6)
for ax in (a, b): ax.axis("off"); ax.set_aspect("equal", anchor="N")
# left: air to water, to scale
a.set_xlim(-1.3, 9.5); a.set_ylim(-7.7, 6.0)
a.text(-1.1, 5.35, "Light into water: the pushes match", fontsize=20)
a.text(-1.1, 4.05, "The surface is the same all along, so it can't take\na push along itself. That alone fixes the angle.", color=GREY, linespacing=1.3)
a.fill_between([-1.1, 9.2], -4.6, 0, color=WATER, lw=0); a.plot([-1.1, 9.2], [0, 0], color=GREY, lw=2)
for x in (2, 6): a.plot([0, x, 7], [3, 0, -4], color=GREY, lw=1.6, ls=(0, (5, 4)), alpha=.8)
a.plot([0, 4], [3, 0], color=BLUE, lw=5, zorder=4); a.plot([4, 7], [0, -4], color=ORANGE, lw=5, zorder=4)
for p in ((0, 3), (4, 0), (7, -4)): a.scatter(*p, s=130, color=INK, zorder=7)
arrow(a, (4.1, .42), (6.5, .42), BLUE); arrow(a, (4.1, -.42), (6.5, -.42), ORANGE)
a.text(6.7, .42, "push along, before", va="center", color=BLUE, fontsize=13); a.text(6.7, -.42, "the same, after", va="center", color=ORANGE, fontsize=13)
a.text(-1.0, .3, "air", color=GREY); a.text(-1.0, -.7, "water", color=GREY)
a.text(4.35, 2.0, "cost of this route: 35\nof the dashed ones: over 36", fontsize=14, color=INK, linespacing=1.3)
L = lambda x: 3*math.hypot(3, x) + 4*math.hypot(4, 7-x)
for j in range(0, 17):
    x = j/2; z = .3*cmath.exp(2j*math.pi*.55*(L(x)-35)); near = abs(x-4) <= 1
    arrow(a, (x-z.real, -5.45-z.imag), (x+z.real, -5.45+z.imag), INK if near else "#9a9a9a", 2.6 if near else 1.8)
a.text(-1.1, -7.25, "An arrow for each crossing, turned by its cost.\nThey line up only near the balanced one.", color=GREY, linespacing=1.3)
# right: three mirrors through one point
b.set_xlim(-5.2, 5.2); b.set_ylim(-8.0, 5.95)
b.text(-5.0, 5.35, "Three mirrors, one balance", fontsize=20)
b.text(-5.0, 4.05, "They touch at one point, where the\npushes along the mirror match.", color=GREY, linespacing=1.3)
b.plot([-4.6, 4.6], [3, 3], color=BLUE, lw=3.5)
t = [math.pi*k/200 for k in range(-90, 91)]
b.plot([5*math.sin(s) for s in t], [3*math.cos(s) for s in t], color=GOLD, lw=3.5)
b.plot([4*math.sin(s) for s in t], [-1+4*math.cos(s) for s in t], color=ORANGE, lw=3.5)
b.plot([-4, 0, 4], [0, 3, 0], color=INK, lw=3, zorder=5)
for p in ((-4, 0), (0, 3), (4, 0)): b.scatter(*p, s=130, color=INK, zorder=7)
b.text(-4, -.75, "from", ha="center", color=GREY); b.text(4, -.75, "to", ha="center", color=GREY)
for y, c, n, w in ((-2.2, BLUE, "Flat:", "shortest of the routes nearby"), (-3.3, GOLD, "Oval:", "all routes the same length"), (-4.4, ORANGE, "Tight:", "longest of the routes nearby")):
    b.plot([-4.9, -4.2], [y+.12, y+.12], color=c, lw=5); b.text(-3.95, y, n, weight="bold"); b.text(-2.35, y, w)
b.text(-5.0, -7.25, "So balance is the rule.\nSmallest or largest is decided by the bend.", linespacing=1.35)
assert not overlapping_words(fig)
save_small(fig, os.path.join(HERE, "figures", "bp1_refraction.png"), dpi=100)

# bp2: the middle clock of three in a line, strength one. It showed 1, shows 4, and will show 6; its neighbours show 2 and 5 now.
fig, (a, b) = plt.subplots(1, 2, figsize=(14, 7.4)); fig.subplots_adjust(left=.02, right=.98, top=.98, bottom=.02, wspace=.05)
a.axis("off"); a.set_xlim(-5.4, 5.4); a.set_ylim(-5.6, 5.8); a.set_aspect("equal", anchor="N")
a.text(-5.3, 5.1, "Four pushes at one event", fontsize=20)
for p, q in (((0, 0), (0, 3)), ((0, 0), (0, -3))): a.plot(*zip(p, q), color=BLUE, lw=4, zorder=1)
for p, q in (((0, 0), (-3.4, 0)), ((0, 0), (3.4, 0))): a.plot(*zip(p, q), color=ORANGE, lw=4, zorder=1)
for (x, y), value, c in (((0, 0), 4, INK), ((0, 3), 6, BLUE), ((0, -3), 1, BLUE), ((-3.4, 0), 2, ORANGE), ((3.4, 0), 5, ORANGE)):
    a.scatter([x], [y], s=1300, color=c, zorder=3); a.text(x, y - .03, str(value), color="white", ha="center", va="center", weight="bold", fontsize=18, zorder=4)
a.text(.75, 3, "itself, next: 6 − 4 = +2", va="center", color=BLUE); a.text(.75, -3, "itself, before: 1 − 4 = −3", va="center", color=BLUE)
a.text(-3.4, 1.0, "neighbour:\n4 − 2 = +2", ha="center", color=ORANGE, linespacing=1.25); a.text(3.4, 1.0, "neighbour:\n4 − 5 = −1", ha="center", color=ORANGE, linespacing=1.25)
a.text(-5.3, -5.1, "+2 − 3 + 2 − 1 = 0. That is the clock's tick:\n6 = 2 · 4 − 1 + (2 − 4) + (5 − 4).", linespacing=1.35)
b.axis("off"); b.set_xlim(-4.6, 4.6); b.set_ylim(-4.9, 5.1)
b.text(-4.5, 4.45, "Balanced is the middle of a mirror", fontsize=20)
b.text(-4.5, 3.25, "A change and its opposite cost the same.\nWhich way it bends is another matter.", color=GREY, linespacing=1.3)
xs = [-3 + .05 * k for k in range(121)]
for c, bend, name, at in ((BLUE, .2, "least", 2.0), (ORANGE, -.2, "most", -2.2)):
    b.plot(xs, [bend * x * x for x in xs], color=c, lw=4)
    b.scatter([-2, 2], [bend * 4] * 2, s=150, color=c, zorder=3); b.plot([-2, 2], [bend * 4] * 2, color=c, lw=1.6, ls=(0, (5, 4))); b.text(3.15, at, name, color=c, va="center")
b.plot(xs, [0 for _ in xs], color="#b98a00", lw=4); b.text(3.15, 0, "all equal", color="#8a6800", va="center"); b.scatter([0], [0], s=170, color=INK, zorder=4)
for x, t in ((-2, "the opposite"), (2, "a change")): b.plot([x, x], [-3.0, 1.5], color=GREY, lw=1, ls=(0, (2, 4))); b.text(x, -3.45, t, ha="center", color=GREY)
b.text(0, -3.45, "history", ha="center", color=INK); b.plot([0, 0], [-3.0, -.25], color=GREY, lw=1, ls=(0, (2, 4)))
assert not overlapping_words(fig)
save_small(fig, os.path.join(HERE, "figures", "bp2_four_pushes.png"), dpi=100)
