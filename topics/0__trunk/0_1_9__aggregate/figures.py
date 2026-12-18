"""Figure for page 0.1.9 (the aggregate): the grain of each dial, the aggregate as a carried pair, and the pole it
steps over.

Run: python3 figures.py  (writes aggregate.png, a 256-colour palette PNG, beside this script)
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
