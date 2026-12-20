"""Round 32: the octonion fabric. Left: picking one imaginary unit, e7, pairs the other six into three complex parts
(e1, e6), (e2, e5), (e3, e4): a triplet around one unit. Middle: the leftover of regrouping, (xy)z - x(yz), for one
unit from each pair: it is +2 e7, -2 e7 or 0, always along e7, with a sign that is a handedness. Right: the exact
counts: 14 symmetries, 8 keeping e7 (colour's eight), and only 2 maps on the triplet that commute with those 8, so the
three parts must share one mass (the miss)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import itertools

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from octonions import E, mul, sub, flat, derivation_count, derivation_rows, nullspace, commutant_count

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
ax.set_aspect("equal"); ax.axis("off")
ax.add_patch(plt.Circle((0, 0), 0.32, color="#c0392b"))
ax.text(0, 0, "e7", ha="center", va="center", color="white", fontsize=12, weight="bold")
colours = ["#4a7bd0", "#2a7a2a", "#d08a2a"]
for n, (a, b) in enumerate([(1, 6), (2, 5), (3, 4)]):
    t = np.pi / 2 + n * 2 * np.pi / 3
    p, q = 1.6 * np.array([np.cos(t - 0.35), np.sin(t - 0.35)]), 1.6 * np.array([np.cos(t + 0.35), np.sin(t + 0.35)])
    for pt, lab in ((p, a), (q, b)):
        ax.add_patch(plt.Circle(pt, 0.26, color=colours[n]))
        ax.text(*pt, "e%d" % lab, ha="center", va="center", color="white", fontsize=10, weight="bold")
    ax.annotate("", xy=q * 0.9, xytext=p * 0.9, arrowprops=dict(arrowstyle="->", color=colours[n], lw=1.6,
                                                                 connectionstyle="arc3,rad=-0.4"))
    ax.plot([0, (p[0] + q[0]) / 2 * 0.8], [0, (p[1] + q[1]) / 2 * 0.8], color="#888", lw=0.8, ls=":")
ax.set_xlim(-2.2, 2.2); ax.set_ylim(-2.2, 2.2)
ax.set_title("One unit pairs the other six:\nthree complex parts, a triplet", fontsize=10)

ax = axes[1]
assoc = lambda a, b, c: sub(mul(mul(a, b), c), mul(a, mul(b, c)))
labels, vals = [], []
for i, j, k in itertools.product((1, 6), (2, 5), (3, 4)):
    labels.append("e%d e%d e%d" % (i, j, k)); vals.append(flat(assoc(E[i], E[j], E[k]))[7])
cols = ["#c0392b" if v > 0 else "#4a7bd0" if v < 0 else "#bbbbbb" for v in vals]
ax.barh(range(8), vals, color=cols)
ax.set_yticks(range(8)); ax.set_yticklabels(labels, fontsize=8); ax.invert_yaxis()
ax.axvline(0, color="k", lw=0.6)
ax.set_xlabel("e7 part of (xy)z - x(yz)  (every other part is 0)")
ax.set_title("Regrouping leaves a signed leftover\nalong e7: a handedness", fontsize=10)

ax = axes[2]
names = ["symmetries\n(all)", "keeping e7\n(colour)", "maps on triplet\nkept by colour", "maps on all 7\nkept by all"]
mats = lambda rows: [[[v[a * 8 + b] for b in range(8)] for a in range(8)] for v in nullspace(rows, 64)]
nums = [derivation_count(), derivation_count((7,)), commutant_count(mats(derivation_rows((7,))), list(range(1, 7))),
        commutant_count(mats(derivation_rows()), list(range(1, 8)))]
ax.bar(range(4), nums, color=["#555", "#c0392b", "#d08a2a", "#888"])
for x, v in enumerate(nums):
    ax.text(x, v + 0.3, str(v), ha="center", fontsize=10)
ax.set_xticks(range(4)); ax.set_xticklabels(names, fontsize=8)
ax.set_title("Colour's eight come out; the triplet\nkeeps one mass (2 = a complex number)", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "octonions.png")
