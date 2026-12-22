"""Figures for page 0.1.9 (the aggregate), each a 256-colour palette PNG beside this script:

- aggregate.png: the grain of each dial, the aggregate as a carried pair, and the pole it steps over;
- record-ladder.png: bag, list, tree, what each record lets you take out;
- geometry.png: compose, undo, aggregate and decompose, each as turns of a point beside its equation;
- core.png: panel 1 of geometry.png drawn large;
- generalized-polar.png: generalized polar coordinates read on log rulers, the operations as adding arrows of turn amount and log size, with each slice's read-back (opens the README);
- slices.png: the same compose in the complex, split, dual and own-rule planes, and in quaternion space;
- grids.png: the same compose in Cartesian coordinates, as what composing with a does to a whole square grid.

Run: python3 figures.py
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

HERE = pathlib.Path(__file__).resolve().parent

fig = plt.figure(figsize=(15, 5.4))

# Panel 1: the grain table as a picture. One dot per dial, in the column of what one value attaches to.
ax = fig.add_axes([0.03, 0.08, 0.34, 0.80])
cols = ["the law\n(one per system)", "an element\nor piece", "a swapped\npair", "a group\n(a result)"]
rows = [("k  trace dial", 0), ("d  determinant dial", 0), ("s  height (row grain)", 0), ("p  roundness (group grain)", 0),
        ("t  odds", 1), ("r  ratio", 1), ("q  commutation", 2), ("D  zoom", 3)]
X = [0, 1.45, 2.9, 4.35]
for j, c in enumerate(cols):
    ax.text(X[j], len(rows) - 0.2, c, ha="center", va="bottom", fontsize=9)
    ax.axvline(X[j], color="#dddddd", lw=1, zorder=0)
colour = ["#1f4e9c", "#2e8b57", "#c0392b", "#8e44ad"]
for i, (name, j) in enumerate(rows):
    y = len(rows) - 1 - i
    ax.text(-0.6, y, name, ha="right", va="center", fontsize=10)
    ax.scatter([X[j]], [y], s=170, color=colour[j], zorder=3)
ax.axvspan(-0.6, 0.6, color="#eaf0fb", zorder=-1)
ax.text(0, -0.9, "inside the\noperation", ha="center", va="top", fontsize=9, color=colour[0])
ax.text(2.175, -0.9, "the columns the\naggregate runs over", ha="center", va="top", fontsize=9, color="#555555")
ax.text(4.35, -0.9, "what it\nhands back", ha="center", va="top", fontsize=9, color=colour[3])
ax.set_xlim(-3.4, 5.0)
ax.set_ylim(-1.9, len(rows) + 0.6)
ax.axis("off")
ax.set_title("1. The grain: what one value of each dial attaches to", fontsize=11, loc="left")

# Panel 2: the aggregate carries a pair and divides once at the end, and splits anywhere.
ax = fig.add_axes([0.39, 0.08, 0.31, 0.80])


def box(x, y, w, h, text, fc):
    ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h, boxstyle="round,pad=0.02", fc=fc, ec="#333333"))
    ax.text(x, y, text, ha="center", va="center", fontsize=9)


xs = ["x₁", "x₂", "x₃", "x₄", "x₅"]
for i, x in enumerate(xs):
    box(i * 1.0, 4.0, 0.8, 0.5, x, "#ffffff")
    box(i * 1.0, 3.0, 0.8, 0.5, "1+" + x + "ε", "#eaf0fb")
    ax.annotate("", (i, 3.27), (i, 3.73), arrowprops=dict(arrowstyle="->", color="#555555"))
box(0.5, 1.8, 1.7, 0.55, "(re, im)\ngroup A", "#fdebd0")
box(3.0, 1.8, 2.6, 0.55, "(re, im)\ngroup B", "#fdebd0")
for i in range(5):
    tx = 0.5 if i < 2 else 3.0
    ax.annotate("", (tx, 2.08), (i, 2.73), arrowprops=dict(arrowstyle="->", color="#999999"))
box(1.75, 0.6, 2.2, 0.55, "(re, im)  the product", "#d5f5e3")
ax.annotate("", (1.5, 0.88), (0.5, 1.52), arrowprops=dict(arrowstyle="->", color="#555555"))
ax.annotate("", (2.0, 0.88), (3.0, 1.52), arrowprops=dict(arrowstyle="->", color="#555555"))
box(1.75, -0.5, 2.2, 0.55, "value = im / re\n(one division)", "#e8daef")
ax.annotate("", (1.75, -0.22), (1.75, 0.32), arrowprops=dict(arrowstyle="->", color="#555555"))
ax.text(4.55, 3.0, "ε² = k·ε − d", fontsize=9, ha="left", va="center")
ax.text(4.55, 1.8, "multiply:\nany order,\nany split", fontsize=9, ha="left", va="center")
ax.text(4.55, -0.5, "d = 0: re stays 1,\nno division at all", fontsize=9, ha="left", va="center")
ax.set_xlim(-0.6, 6.0)
ax.set_ylim(-1.0, 4.6)
ax.axis("off")
ax.set_title("2. The aggregate: carry a pair, divide once", fontsize=11, loc="left")

# Panel 3: on (k, d) = (0, 1) the pair is a vector and the value is its slope. 1 o 1 lands on the vertical (no
# value), yet the state is fine, and o (-1) brings it back to slope 1.
ax = fig.add_axes([0.73, 0.10, 0.25, 0.76])
path = [(1, 0), (1, 1), (0, 2), (2, 2)]
labels = ["start (1, 0)", "× (1 + ε): slope 1", "× (1 + ε): re = 0,\nno value here", "× (1 − ε): slope 1"]
cols3 = ["#888888", "#1f4e9c", "#c0392b", "#2e8b57"]
offs = [(0.08, 0.05), (0.12, -0.25), (0.08, 0.05), (0.08, 0.05)]
for (x, y), lab, c, (ox, oy), z, w in zip(path, labels, cols3, offs, [2, 4, 2, 1], [2, 2.5, 2, 5]):
    ax.annotate("", (x, y), (0, 0), arrowprops=dict(arrowstyle="-|>", color=c, lw=w), zorder=z)
    ax.text(x + ox, y + oy, lab, fontsize=8.5, color=c, va="bottom")
ax.axvline(0, color="#c0392b", ls=":", lw=1)
ax.set_xlim(-0.3, 3.4)
ax.set_ylim(-0.3, 2.9)
ax.set_aspect("equal")
ax.set_xlabel("re")
ax.set_ylabel("im")
ax.set_title("3. A pole on the way, a value at the end\n(k, d) = (0, 1): 1 ∘ 1 ∘ (−1) = 1", fontsize=10, loc="left")

save_small(fig, HERE / "aggregate.png", dpi=110, bbox_inches="tight")


# Second figure: the record of a composed value keeps as much structure as the dials make matter.
fig2, axs = plt.subplots(1, 3, figsize=(14, 4.6))
titles = ["Commutes and groups: a bag\n(fractions, complex pairs; dial k, d)",
          "Groups, doesn't commute: a list\n(quaternions; q ≠ 1)",
          "Doesn't group: a tree\n(octonions; the structural log)"]
for ax, t in zip(axs, titles):
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.axis("off")
    ax.set_title(t, fontsize=11)
# bag: loose parts in a circle, any handful comes out
import math
pts = [(5 + 2.6 * math.cos(a), 5.6 + 2.6 * math.sin(a)) for a in [0.3, 1.5, 2.6, 3.7, 4.9]]
axs[0].add_patch(plt.Circle((5, 5.6), 3.6, fc="#eaf0fb", ec="#1f4e9c"))
for i, (x, y) in enumerate(pts):
    taken = i in (1, 3)
    axs[0].add_patch(plt.Circle((x, y), 0.7, fc="#f5b7b1" if taken else "#ffffff", ec="#333333"))
    axs[0].text(x, y, "xyzuv"[i], ha="center", va="center", fontsize=11)
axs[0].text(5, 0.9, "take out any handful (red):\nthe rest is fixed, on every dial", ha="center", fontsize=9.5)
# list: a row, ends come off
for i in range(5):
    end = i in (0, 4)
    axs[1].add_patch(FancyBboxPatch((0.6 + i * 1.8, 5.0), 1.3, 1.2, boxstyle="round,pad=0.05",
                                    fc="#f5b7b1" if end else "#ffffff", ec="#333333"))
    axs[1].text(1.25 + i * 1.8, 5.6, "xyzuv"[i], ha="center", va="center", fontsize=11)
axs[1].annotate("", (0.2, 7.2), (1.25, 6.4), arrowprops=dict(arrowstyle="->", color="#c0392b"))
axs[1].annotate("", (9.8, 7.2), (8.45, 6.4), arrowprops=dict(arrowstyle="->", color="#c0392b"))
axs[1].text(5, 0.9, "the ends come off with one undo each;\na middle part needs its neighbours", ha="center", fontsize=9.5)
# tree: ((x y) z) (u v), only subtrees come off
nodes = {"r": (5, 8.6), "a": (3, 6.8), "b": (7.2, 6.8), "c": (2, 5.0), "x": (1.2, 3.2), "y": (2.8, 3.2),
         "z": (4.0, 5.0), "u": (6.4, 5.0), "v": (8.0, 5.0)}
edges = [("r", "a"), ("r", "b"), ("a", "c"), ("a", "z"), ("c", "x"), ("c", "y"), ("b", "u"), ("b", "v")]
for p, q in edges:
    axs[2].plot([nodes[p][0], nodes[q][0]], [nodes[p][1], nodes[q][1]], color="#555555", zorder=0)
for n, (x, y) in nodes.items():
    sub = n in ("b", "u", "v")
    axs[2].add_patch(plt.Circle((x, y), 0.55, fc="#f5b7b1" if sub else ("#ffffff" if n in "xyzuv" else "#dddddd"),
                                ec="#333333"))
    if n in "xyzuv":
        axs[2].text(x, y, n, ha="center", va="center", fontsize=11)
axs[2].text(5, 0.9, "only whole branches come off (red);\nthe shape is part of the value", ha="center", fontsize=9.5)
save_small(fig2, HERE / "record-ladder.png", dpi=100, bbox_inches="tight")

# Figure 3 (geometry.png): the geometric counterpart of each operation, beside its equation.
# The pair (re, im) is a point in the plane; an element x is the point (1, x); its value is the slope im/re of its ray.
# Shown on (k, d) = (0, 1), where multiplying pairs turns and stretches (angles add); on other dials the circles
# below become the curves re² + k·re·im + d·im² = const and the turn becomes a skewed one.
def mul(p, q, k=0.0, d=1.0):
    return (p[0] * q[0] - d * p[1] * q[1], p[0] * q[1] + p[1] * q[0] + k * p[1] * q[1])


fig3, axs = plt.subplots(1, 4, figsize=(18, 4.9))
for ax in axs:
    ax.axhline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.axvline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.set_aspect("equal")
    ax.set_xlabel("re")
    ax.set_ylabel("im")


def ray(ax, p, colour, label, lw=2.0):
    ax.annotate("", p, (0, 0), arrowprops=dict(arrowstyle="->", color=colour, lw=lw))
    ax.text(p[0] * 1.05, p[1] * 1.05 + 0.08, label, color=colour, fontsize=9.5)


# 1. Compose: multiply the points, read the slope. Angles add, lengths multiply.
ax = axs[0]
a, b = 0.5, 1.2
pa, pb = (1, a), (1, b)
pab = mul(pa, pb)
for p, c, l in [(pa, "#1f4e9c", "a = 0.5"), (pb, "#2e8b57", "b = 1.2"), (pab, "#c0392b", "a ∘ b = 4.25")]:
    ray(ax, p, c, l)
ax.axvline(1, color="#dddddd", ls="--", lw=1)
ax.text(1.03, -0.45, "re = 1: where\nevery element sits", fontsize=8.5, color="#777777")
ax.set_xlim(-0.6, 2.2); ax.set_ylim(-0.7, 2.3)
ax.set_title("1. Compose: (a+b+kab)/(1−dab)\n= slope of (1, a)·(1, b): log rulers add", fontsize=10.5, loc="left")

# 2. Undo: the point that brings the ray back to slope 0 (the mirror across the axis when k = 0).
ax = axs[1]
a = 0.9
pa = (1, a)
pu = (1 + 0.0 * a, -a)          # conjugate (1 + k·a) − a·ε, here k = 0
prod = mul(pa, pu)
ray(ax, pa, "#1f4e9c", "a = 0.9")
ray(ax, pu, "#8e44ad", "undo of a = −0.9")
ray(ax, prod, "#c0392b", "a ∘ undo = 0", lw=2.6)
t = [i / 60 * 2 * math.pi for i in range(61)]
r = math.hypot(*pa)
ax.plot([r * math.cos(s) for s in t], [r * math.sin(s) for s in t], color="#dddddd", ls="--", lw=1)
ax.set_xlim(-0.6, 2.2); ax.set_ylim(-1.4, 1.4)
ax.set_title("2. Undo: −a/(1+ka)\n= the point whose log ruler cancels a's", fontsize=10.5, loc="left")

# 3. Aggregate: the state walks from (1, 0); each element turns and stretches it; read the slope once at the end.
ax = axs[2]
xs = [0.5, 1.2, -0.8, 0.3, 0.6]
path = [(1.0, 0.0)]
for x in xs:
    path.append(mul(path[-1], (1, x)))
ax.plot([p[0] for p in path], [p[1] for p in path], "-o", color="#e67e22", ms=5)
for i, p in enumerate(path):
    ax.text(p[0] + 0.06, p[1] + 0.06, "start" if i == 0 else "x" + "₁₂₃₄₅"[i - 1], fontsize=8.5)
ax.annotate("", path[-1], (0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=2.0))
ax.text(-1.3, 2.75, "answer = slope\nof the last ray,\nread once", color="#c0392b", fontsize=9)
ax.set_xlim(-1.4, 2.2); ax.set_ylim(-0.3, 3.2)
ax.set_title("3. Aggregate: fold ∘ over x₁ … x₅\n= a walk of turns, one division at the end", fontsize=10.5, loc="left")

# 4. Decompose: cut one branch out by putting the identity (1, 0), no turn, in its place.
ax = axs[3]
cut = [x if i != 2 else 0.0 for i, x in enumerate(xs)]
rest = [(1.0, 0.0)]
for x in cut:
    rest.append(mul(rest[-1], (1, x)))
ax.plot([p[0] for p in path], [p[1] for p in path], "-o", color="#dddddd", ms=4)
ax.plot([p[0] for p in rest], [p[1] for p in rest], "-o", color="#2e8b57", ms=5)
ax.text(-1.3, 2.75, "x₃ cut: no turn there;\ngrey is the full walk", fontsize=9, color="#2e8b57")
ray(ax, rest[-1], "#2e8b57", "the rest")
ax.set_xlim(-1.4, 2.2); ax.set_ylim(-0.3, 3.2)
ax.set_title("4. Decompose: fill the cut branch with 0\n= the same walk with that turn left out", fontsize=10.5,
             loc="left")
fig3.tight_layout()
save_small(fig3, HERE / "geometry.png", dpi=100, bbox_inches="tight")

# Figure 4 (core.png): the one core picture the repo's README opens with. Panel 1 of geometry.png, drawn large:
# every element is a point (1, x); composing multiplies the points, so the turns add and the lengths multiply; the
# answer is where the new ray crosses the line re = 1, which is its slope. Same dial as figure 3, (k, d) = (0, 1).
fig4, ax = plt.subplots(figsize=(9.6, 7.2))
ax.axhline(0, color="#bbbbbb", lw=1, zorder=0)
ax.axvline(0, color="#bbbbbb", lw=1, zorder=0)
ax.axvline(1, color="#cccccc", ls="--", lw=1.2, zorder=0)
ax.set_aspect("equal")
a, b = 0.5, 1.2
pa, pb = (1, a), (1, b)
pab = mul(pa, pb)
value = pab[1] / pab[0]
ang = [math.atan2(p[1], p[0]) for p in (pa, pb, pab)]
# The red ray runs on, faintly, to the line re = 1, where its height is the answer.
ax.plot([pab[0], 1], [pab[1], value], color="#c0392b", ls=":", lw=1.6)
ax.scatter([1], [value], color="#c0392b", s=40, zorder=4)
ax.text(1.08, value, f"a ∘ b = {value:g}: the new ray\ncrosses re = 1 at its slope", color="#c0392b", fontsize=11,
        va="center")
for p, c, l in [(pa, "#1f4e9c", "a = 0.5"), (pb, "#2e8b57", "b = 1.2")]:
    ax.annotate("", p, (0, 0), arrowprops=dict(arrowstyle="->", color=c, lw=2.4))
    ax.scatter([p[0]], [p[1]], color=c, s=30, zorder=4)
    ax.text(p[0] + 0.07, p[1] - 0.05, l, color=c, fontsize=11.5, va="center")
ax.annotate("", pab, (0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=2.8))
ax.text(pab[0] - 1.05, pab[1] + 0.12, "(1, a)·(1, b)", color="#c0392b", fontsize=11.5)


def arc(r, t0, t1, colour, label, at, xy):
    ts = [t0 + (t1 - t0) * i / 40 for i in range(41)]
    ax.plot([r * math.cos(s) for s in ts], [r * math.sin(s) for s in ts], color=colour, lw=2.0)
    ax.text(*xy, label, color=colour, fontsize=12, ha="center", va="center")


arc(0.40, 0, ang[0], "#1f4e9c", "α", None, (0.52, 0.06))
arc(0.66, 0, ang[1], "#2e8b57", "β", None, (0.70, 0.30))
arc(1.00, 0, ang[2], "#c0392b", "α + β", None, (0.02, 1.12))
ax.text(1.08, 2.6, "re = 1: where every\nelement sits", fontsize=10, color="#777777")
ax.text(-1.25, -0.55, "log rulers add:  α + β\nlengths multiply:  |a|·|b|", fontsize=11.5, color="#333333")
ax.set_xlim(-1.3, 3.4); ax.set_ylim(-0.7, 4.6)
ax.set_xlabel("re"); ax.set_ylabel("im")
ax.set_title("Compose = multiply the points: the log rulers add, the answer is the slope", fontsize=12.5, loc="left")
fig4.tight_layout()
save_small(fig4, HERE / "core.png", dpi=100, bbox_inches="tight")

# Figures 5 and 6 (generalized-polar.png, slices.png): the README's opening pair. Every two-part number system
# x + y·ε with ε² = k·ε − d is one slice of one picture. Write a point as a size times a pure turn at every dial
# (generalized polar coordinates: the dial sets the size; ordinary polar coordinates are the complex plane's), then read both parts on log rulers, the turn's amount and the log of the size (a second
# step, not part of the coordinates): multiplying adds the turns' amounts and the logs of the sizes, in every slice. The
# slice only decides how a turn is read back as a value: tan (complex), tanh (split), the turn itself (dual), and
# (e^(k·turn) − 1)/k on the project's own rule a + b + k·ab (d = 0). Figure 6 draws the same compose in each slice's
# own plane, with its equation; the complex panel is the old core picture.
SLICES = [  # name, k, d, read a turn back as a value, colour
    ("complex, d = 1: elliptic turns", 0.0, 1.0, math.tan, "#1f4e9c"),
    ("split, d = −1: hyperbolic turns", 0.0, -1.0, math.tanh, "#c0392b"),
    ("dual, d = 0: parabolic turns", 0.0, 0.0, lambda t: t, "#2e8b57"),
    ("own rule, k = 1, d = 0", 1.0, 0.0, lambda t: math.exp(t) - 1, "#8e44ad"),
]
al, be = 0.4, 0.5          # the two turns; each slice reads them as its own values a and b

fig5, (axh, axw, axr) = plt.subplots(1, 3, figsize=(19, 5.8), gridspec_kw=dict(width_ratios=[1.1, 1, 1]))
# Left: generalized polar coordinates read on log rulers. Horizontal: the turn's amount. Vertical: the log of the size. Sizes drawn are the complex
# slice's, log √(1 + x²); in every slice the logs of the sizes add the same way.
def lsize(x):
    return 0.5 * math.log(1 + x * x)


def arrow(ax, p, q, c, lw=2.4, ls="-"):
    ax.annotate("", q, p, arrowprops=dict(arrowstyle="->", color=c, lw=lw, ls=ls))


A = (al, lsize(math.tan(al)))
B = (be, lsize(math.tan(be)))
AB = (A[0] + B[0], A[1] + B[1])
U = (-al, lsize(math.tan(al)))          # undo: the turn back, with a's size (its conjugate's)
AU = (0.0, A[1] + U[1])
for ax in (axh, axw):
    ax.axhline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.axvline(0, color="#999999", lw=1.4, zorder=0)
    ax.set_xlabel("log ruler τ  (an angle, a rapidity, a slope or a log of the lift, by slice)")
    ax.set_ylabel("log of the size")
arrow(axh, (0, 0), A, "#1f4e9c")
arrow(axh, A, AB, "#2e8b57")
arrow(axh, (0, 0), AB, "#c0392b", lw=2.8)
axh.text(A[0] + 0.02, A[1] - 0.025, "a: τ = α", color="#1f4e9c", fontsize=11)
axh.text(AB[0] - 0.02, AB[1] + 0.015, "a ∘ b: τ = α + β,\nsizes multiply", color="#c0392b", fontsize=11, ha="right")
axh.text(AB[0] + 0.03, (A[1] + AB[1]) / 2 - 0.02, "then b: τ = β", color="#2e8b57", fontsize=11)
arrow(axh, (0, 0), U, "#8e44ad")
arrow(axh, U, AU, "#1f4e9c", lw=1.3, ls="--")
axh.scatter([0], [AU[1]], color="#8e44ad", s=40, zorder=4)
axh.text(U[0], U[1] + 0.02, "undo of a: τ = −α", color="#8e44ad", fontsize=11, ha="center")
axh.text(0.02, AU[1] + 0.012, "a ∘ undo: τ = 0, the value 0", color="#8e44ad", fontsize=10)
axh.set_xlim(-0.7, 1.15); axh.set_ylim(-0.04, 0.3)
axh.set_title("Compose adds the arrows; undo is the arrow back", fontsize=12, loc="left")

# Middle: aggregate and decompose, a walk of turns and the same walk with one step left out.
steps = [0.35, 0.45, -0.5, 0.4, 0.3]
def walk_of(st):
    w = [(0.0, 0.0)]
    for s_ in st:
        w.append((w[-1][0] + s_, w[-1][1] + lsize(math.tan(s_))))
    return w
walk = walk_of(steps)
cut = walk_of([0.0 if i == 2 else s_ for i, s_ in enumerate(steps)])
axw.plot([q[0] for q in cut], [q[1] for q in cut], "-o", color="#bbbbbb", ms=4, lw=1.6)
axw.plot([q[0] for q in walk], [q[1] for q in walk], "-o", color="#e67e22", ms=5, lw=2)
for i, q in enumerate(walk[1:], 1):
    axw.text(q[0] + 0.02, q[1] + 0.012, "x" + "₁₂₃₄₅"[i - 1], fontsize=10, color="#e67e22")
arrow(axw, (0, 0), walk[-1], "#c0392b", lw=2.2)
axw.text(walk[-1][0] - 0.05, walk[-1][1] + 0.03, "aggregate: the log rulers summed", color="#c0392b", fontsize=10.5,
         ha="right")
axw.text(cut[-1][0] + 0.03, cut[-1][1] - 0.035, "decompose: x₃ left out\n(grey)", color="#888888", fontsize=10.5)
axw.set_xlim(-0.1, 1.85); axw.set_ylim(-0.04, 0.62)
axw.set_title("Aggregate is a walk; decompose leaves a step out", fontsize=12, loc="left")

# Right: read the value off the turn, slice by slice. The same α, β and α + β give each slice's a, b and a ∘ b.
ts = [-0.95 + i * 0.01 for i in range(int((1.65 + 0.95) / 0.01) + 1)]
for name, k, d, read, c in SLICES:
    xs_, ys_ = [], []
    for t_ in ts:
        if name.startswith("complex") and abs(t_) > 1.3:
            continue
        xs_.append(t_); ys_.append(read(t_))
    axr.plot(xs_, ys_, color=c, lw=2, label=name)
    for t_, m in ((al, "o"), (be, "s"), (al + be, "D")):
        axr.scatter([t_], [read(t_)], color=c, marker=m, s=36, zorder=4)
for t_, lab in ((al, "α"), (be, "β"), (al + be, "α + β")):
    axr.axvline(t_, color="#dddddd", lw=1, zorder=0)
    axr.text(t_, -1.15, lab, ha="center", fontsize=11)
axr.axhline(0, color="#bbbbbb", lw=1, zorder=0)
axr.set_xlim(-0.95, 1.65); axr.set_ylim(-1.3, 3.2)
axr.set_xlabel("log ruler τ"); axr.set_ylabel("value")
axr.legend(loc="upper left", fontsize=10, frameon=False)
axr.set_title("Each slice reads the log ruler back as a value", fontsize=12, loc="left")
fig5.tight_layout()
save_small(fig5, HERE / "generalized-polar.png", dpi=100, bbox_inches="tight")

# Figure 6: the same compose drawn in each slice's own plane, with the curve that holds the size.
fig6 = plt.figure(figsize=(22.5, 4.9))
axs6 = [fig6.add_subplot(1, 5, i + 1) for i in range(4)]
for ax, (name, k, d, read, c) in zip(axs6, SLICES):
    a_, b_ = read(al), read(be)
    pa, pb = (1.0, a_), (1.0, b_)
    pab = mul(pa, pb, k, d)
    val = pab[1] / pab[0]
    ax.axhline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.axvline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.axvline(1, color="#dddddd", ls="--", lw=1, zorder=0)
    # Curves of equal size x² + k·x·y + d·y² through a, b and the product.
    import numpy as np
    X, Y = np.meshgrid(np.linspace(-0.6, 2.2, 400), np.linspace(-0.6, 2.2, 400))
    N = X * X + k * X * Y + d * Y * Y
    lv = sorted({round(v, 6) for v in (pa[0] ** 2 + k * pa[0] * pa[1] + d * pa[1] ** 2,
                                       pab[0] ** 2 + k * pab[0] * pab[1] + d * pab[1] ** 2)})
    if len(lv) > 1 and lv[0] != lv[1]:
        ax.contour(X, Y, N, levels=lv, colors="#cccccc", linewidths=1)
    for p, col, l in [(pa, "#1f4e9c", f"a = {a_:.2f}"), (pb, "#2e8b57", f"b = {b_:.2f}")]:
        ax.annotate("", p, (0, 0), arrowprops=dict(arrowstyle="->", color=col, lw=2))
        ax.text(p[0] + 0.06, p[1] - 0.04, l, color=col, fontsize=9.5)
    ax.annotate("", pab, (0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=2.4))
    if abs(pab[0] - 1) > 1e-9:
        ax.plot([pab[0], 1], [pab[1], val], color="#c0392b", ls=":", lw=1.4)
    ax.scatter([1], [val], color="#c0392b", s=28, zorder=4)
    ax.text(0.94 if pab[0] > 1 else 1.06, val + 0.07, f"a ∘ b = {val:.2f}", color="#c0392b", fontsize=9.5,
            ha="right" if pab[0] > 1 else "left")
    ax.set_aspect("equal")
    ax.set_xlim(-0.4, 2.0); ax.set_ylim(-0.4, 2.0)
    ax.set_xlabel("re"); ax.set_ylabel("im")
    eq = {"complex": "(a + b)/(1 − ab)", "split": "(a + b)/(1 + ab)", "dual": "a + b",
          "own": "a + b + ab"}[name.split(",")[0].split()[0]]
    ax.set_title(f"{name}\na ∘ b = {eq}", fontsize=10.5, loc="left")
# Fifth slice: quaternions. The same two turns, α about the i axis and β about the j axis. An element is 1 + u with
# u a vector; multiplying gives (1 + u)(1 + v) = (1 − u·v) + (u + v + u×v), so the composed value is the vector
# (u + v + u×v)/(1 − u·v). Along one axis this is the complex slice; across two axes the cross term u×v makes order
# matter, and turns no longer simply add.
axq = fig6.add_subplot(1, 5, 5, projection="3d")
u = (math.tan(al), 0.0, 0.0)
v = (0.0, math.tan(be), 0.0)
def cross(p_, q_):
    return (p_[1] * q_[2] - p_[2] * q_[1], p_[2] * q_[0] - p_[0] * q_[2], p_[0] * q_[1] - p_[1] * q_[0])
def qcompose(p_, q_):
    c_ = cross(p_, q_)
    den = 1 - sum(x * y for x, y in zip(p_, q_))
    return tuple((p_[i] + q_[i] + c_[i]) / den for i in range(3))
uv, vu = qcompose(u, v), qcompose(v, u)
for vec, col, lab in [(u, "#1f4e9c", f"a = {u[0]:.2f}·i"), (v, "#2e8b57", f"b = {v[1]:.2f}·j"),
                      (uv, "#c0392b", "a ∘ b"), (vu, "#e67e22", "b ∘ a")]:
    axq.quiver(0, 0, 0, *vec, color=col, lw=2.2, arrow_length_ratio=0.12)
    axq.text(vec[0] * 1.08, vec[1] * 1.08, vec[2] * 1.08 + 0.03, lab, color=col, fontsize=9.5)
axq.plot([uv[0], uv[0]], [uv[1], uv[1]], [0, uv[2]], color="#c0392b", ls=":", lw=1)
axq.plot([vu[0], vu[0]], [vu[1], vu[1]], [0, vu[2]], color="#e67e22", ls=":", lw=1)
axq.set_xlim(0, 0.7); axq.set_ylim(0, 0.7); axq.set_zlim(-0.3, 0.3)
axq.set_xlabel("i"); axq.set_ylabel("j"); axq.set_zlabel("k")
axq.view_init(elev=18, azim=-60)
axq.set_title(f"quaternion: turns in 3D\na ∘ b = (a + b + a×b)/(1 − a·b); k part ±{uv[2]:.2f}: order matters",
              fontsize=10.5, loc="left")
fig6.tight_layout()
save_small(fig6, HERE / "slices.png", dpi=100, bbox_inches="tight")

# Figure 7 (grids.png): the Cartesian row. Composing with a multiplies every point (x, y) of the plane by the
# point (1, a), a linear map, so a square grid goes to a grid of parallelograms. The slice decides the map's shape:
# an elliptic turn and stretch (complex), a hyperbolic turn and stretch along the light lines (split), a parabolic turn (dual), and on the own rule a skew stretch
# (one wall line held, the other stretched by 1 + k·a). The unit square (shaded) and the point (1, b) are followed through it.
fig7, axs7 = plt.subplots(1, 4, figsize=(18, 4.9))
gs = [i * 0.25 for i in range(-4, 9)]
for ax, (name, k, d, read, c) in zip(axs7, SLICES):
    a_, b_ = read(al), read(be)
    pa = (1.0, a_)
    f = lambda q: mul(pa, q, k, d)
    for g in gs:
        line_h = [(x * 0.05 - 1.0, g) for x in range(61)]
        line_v = [(g, y * 0.05 - 1.0) for y in range(61)]
        for ln in (line_h, line_v):
            ax.plot([q[0] for q in ln], [q[1] for q in ln], color="#e4e4e4", lw=0.8, zorder=0)
            im_ = [f(q) for q in ln]
            ax.plot([q[0] for q in im_], [q[1] for q in im_], color=c, lw=0.7, alpha=0.45, zorder=1)
    sq = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
    ax.fill([q[0] for q in sq], [q[1] for q in sq], color="#cccccc", alpha=0.35, zorder=1)
    sq2 = [f(q) for q in sq]
    ax.fill([q[0] for q in sq2], [q[1] for q in sq2], color=c, alpha=0.25, zorder=2)
    pb = (1.0, b_); pab = f(pb)
    ax.annotate("", pb, (0, 0), arrowprops=dict(arrowstyle="->", color="#2e8b57", lw=2))
    ax.annotate("", pab, (0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=2.4))
    ax.text(pb[0] + 0.06, pb[1] - 0.06, "b", color="#2e8b57", fontsize=10)
    ax.text(pab[0] + 0.06, pab[1], "a ∘ b", color="#c0392b", fontsize=10)
    ax.axhline(0, color="#bbbbbb", lw=1, zorder=0); ax.axvline(0, color="#bbbbbb", lw=1, zorder=0)
    ax.set_aspect("equal"); ax.set_xlim(-0.6, 2.0); ax.set_ylim(-0.6, 2.0)
    ax.set_xlabel("x"); ax.set_ylabel("y")
    what = {"complex": "elliptic turn and stretch", "split": "hyperbolic turn and stretch", "dual": "parabolic turn", "own": "skew stretch"}[
        name.split(",")[0].split()[0]]
    ax.set_title(f"{name.split(':')[0]}\ncompose with a = {a_:.2f}: a {what}", fontsize=10.5, loc="left")
fig7.tight_layout()
save_small(fig7, HERE / "grids.png", dpi=100, bbox_inches="tight")
