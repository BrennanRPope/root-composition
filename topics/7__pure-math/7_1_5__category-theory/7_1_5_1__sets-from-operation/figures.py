"""Pictures for page 7.1.5.1, sets from the operation.

Run: python3 figures.py   (writes figures/*.png)
Every count drawn here is the count a Lean theorem proves (see the README).
"""
import itertools
import pathlib
import sys
from fractions import Fraction as Fr
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents
                         if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

GREY, BLUE, ORANGE, GREEN, RED = "#bbbbbb", "#3b78c2", "#e08a2c", "#3a9a4f", "#c23b3b"


def cell(ax, x, y, c, txt=None, alpha=1.0, ec="white"):
    ax.add_patch(Rectangle((x, y), 1, 1, fc=c, ec=ec, lw=1.5, alpha=alpha))
    if txt:
        ax.text(x + .5, y + .5, txt, ha="center", va="center", fontsize=8)


def tidy(ax, title):
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(title, fontsize=10)
    ax.autoscale_view()


def fig_finite():
    fig, axs = plt.subplots(1, 3, figsize=(13, 4.6))
    # 1. pointed grid: (1+a)(1+b) cells, corner removed = a o b
    a, b = 3, 4
    ax = axs[0]
    for i in range(a + 1):
        for j in range(b + 1):
            if i == 0 and j == 0:
                cell(ax, i, j, "white", "∅", ec="#888888")
            elif i == 0 or j == 0:
                cell(ax, i, j, BLUE)
            else:
                cell(ax, i, j, ORANGE)
    ax.text((a + 1) / 2, -0.6, f"edges {a}+{b} = dial 0 (one side only)\n"
            f"inside {a}·{b} = product (both)\n"
            f"all but the corner: (1+{a})(1+{b})−1 = {a} ∘₁ {b} = {a+b+a*b}",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "1. The pointed grid: pick from A, from B, or both")
    ax.set_xlim(-0.5, a + 1.5); ax.set_ylim(-2.6, b + 1.5)

    # 2. dial k: k copies of the inside, = k labelled kinds of 'both'
    ax = axs[1]
    k = 2
    for i in range(a):
        cell(ax, 0, i + 1, BLUE)
    for j in range(b):
        cell(ax, j + 1, 0, BLUE)
    for layer in range(k):
        off = layer * 0.35
        for i in range(a):
            for j in range(b):
                ax.add_patch(Rectangle((j + 1 + off, i + 1 + off), 1, 1,
                                       fc=[ORANGE, RED][layer], ec="white",
                                       lw=1.2, alpha=.85))
    ax.text(3, -0.6, f"dial k = {k}: each 'both' carries one of k labels\n"
            f"{a}+{b}+{k}·{a}·{b} = {a} ∘₂ {b} = {a+b+k*a*b}\n"
            "and k(a ∘ₖ b) = (ka) ∘₁ (kb): the dial is a unit",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "2. Dial k: k kinds of 'both'")
    ax.set_xlim(-0.5, b + 2); ax.set_ylim(-2.6, a + 2)

    # 3. power set: cube corners, 2^3 - 1 nonempty subsets
    ax = axs[2]
    P = {}
    for v in itertools.product([0, 1], repeat=3):
        P[v] = (v[0] * 2 + v[2] * 0.9, v[1] * 2 + v[2] * 0.7)
    for u, w in itertools.combinations(P, 2):
        if sum(abs(p - q) for p, q in zip(u, w)) == 1:
            ax.plot(*zip(P[u], P[w]), color=GREY, lw=1.2, zorder=1)
    for v, (x, y) in P.items():
        empty = v == (0, 0, 0)
        ax.scatter([x], [y], s=260, c="white" if empty else GREEN,
                   edgecolors="#555555", zorder=2)
        lab = "∅" if empty else "".join(c for c, t in zip("xyz", v) if t)
        ax.text(x, y, lab, ha="center", va="center", fontsize=7, zorder=3)
    ax.text(1.45, -0.7, "subsets of {x, y, z} = corners of a cube\n"
            "P(A ⊔ B) = P(A) × P(B), so the nonempty counts\n"
            "compose by ∘₁: 1 ∘ 1 ∘ 1 = 7 = 2³ − 1",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "3. Power sets: one corner left out")
    ax.set_xlim(-0.6, 3.6); ax.set_ylim(-2.6, 3.4)
    fig.tight_layout()
    save_small(fig, "figures/sf1_finite.png", dpi=130)


def fig_universe():
    fig, axs = plt.subplots(1, 2, figsize=(10.5, 5))
    U, V, A, B = 6, 5, 2, 3   # universe U x V; cylinders A x V and U x B
    ax = axs[0]
    for i in range(U):
        for j in range(V):
            inA, inB = i < A, j < B
            c = (GREEN if inA and inB else ORANGE if inA else BLUE if inB
                 else "#eeeeee")
            cell(ax, i, j, c)
    N = U * V
    x, y = A * V, U * B
    ax.text(U / 2, -0.5, f"universe of N = {N} cells; X = A×V ({x} cells), "
            f"Y = U×B ({y} cells)\n"
            f"X ∪ Y = x + y − xy/N = {x} ∘ {y} at dial −1/{N} = {x + y - x*y//N}\n"
            f"X ∩ Y = xy/N = {x*y//N} (green): the cross term alone\n"
            "the wall −1/k sits at N: the whole universe",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "4. Negative dials: unions inside a universe")
    ax.set_xlim(-0.5, U + 0.5); ax.set_ylim(-3.2, V + 0.6)

    # 5. the miss: same sizes, different unions
    ax = axs[1]
    for col, (S, T, lab) in enumerate([((0,), (0,), "{0} ∪ {0} = 1 element"),
                                       ((0,), (1,), "{0} ∪ {1} = 2 elements")]):
        x0 = col * 3.2
        for e in range(2):
            c = (GREEN if e in S and e in T else ORANGE if e in S
                 else BLUE if e in T else "#eeeeee")
            cell(ax, x0 + e, 1, c, str(e))
        ax.text(x0 + 1, 0.6, lab, ha="center", va="top", fontsize=8.5)
    ax.text(2.6, -0.4, "both pairs have sizes 1 and 1, yet the unions differ:\n"
            "for sets that overlap freely the union size is not a\n"
            "function of the sizes, so no dial can give it.\n"
            "The operation gives unions only for product-shaped\n"
            "(independent) sets, as in panel 4.",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "5. Where it stops: free overlap")
    ax.set_xlim(-0.5, 6); ax.set_ylim(-3, 2.6)
    fig.tight_layout()
    save_small(fig, "figures/sf2_universe.png", dpi=130)


def fig_division_infinite():
    fig, axs = plt.subplots(1, 3, figsize=(13.5, 4.8))
    # 6. division: pointed pairs grouped by label
    ax = axs[0]
    a, x = 2, 3
    cols = [ORANGE, BLUE, GREEN, RED]
    for i in range(a + 1):
        for j in range(x + 1):
            if i == 0 and j == 0:
                cell(ax, j, i, "white", "∅", ec="#888888")
            else:
                cell(ax, j, i, cols[j], alpha=.85)
    for j in range(x + 1):
        ax.text(j + .5, a + 1.25, f"label {j}", ha="center", fontsize=7.5)
    c = a + x + a * x
    ax.text((x + 1) / 2, -0.4, f"c = {c} things, a = {a}: group the pointed pairs\n"
            f"by label (label 0 = no label); every group is a copy of 1+A ({a+1} cells)\n"
            f"so c+1 = {c+1} splits into {x+1} groups: x = {x}, one answer,\n"
            "no choosing of elements needed",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "6. Division: undo the operation by grouping")
    ax.set_xlim(-0.5, x + 1.5); ax.set_ylim(-3, a + 2)

    # 7. miss: uneven groups
    ax = axs[1]
    for j in range(3):
        cell(ax, j, 1, GREY if j else "white", "∅" if j == 0 else None,
             ec="#888888")
    ax.add_patch(Rectangle((0, 1), 2, 1, fill=False, ec=RED, lw=2))
    ax.add_patch(Rectangle((2, 1), 2, 1, fill=False, ec=RED, lw=2, ls="--"))
    ax.text(2, 0.6, "1 ∘ x = 2 asks to cut 3 cells into groups of 2:\n"
            "one group is left half empty, so there is no\n"
            "whole answer. Undo works exactly when (a+1)\n"
            "divides (c+1).",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "7. Where it stops: groups that don't come out even")
    ax.set_xlim(-0.5, 4.5); ax.set_ylim(-2.4, 2.8)

    # 8. infinity: N ⊔ N ⊔ N×N numbered by one walk
    ax = axs[2]
    n = 5
    order = []
    for d in range(2 * n):
        for i in range(d + 1):
            j = d - i
            if i < n and j < n:
                order.append((i, j))
    for t, (i, j) in enumerate(order[:n * n]):
        c = ORANGE if i and j else BLUE
        cell(ax, j, i, c, str(t))
    ax.text(n / 2, -0.4, "with ℕ on each side, the edges and the inside\n"
            "are counted by one walk along the diagonals:\n"
            "ℵ₀ ∘ₖ ℵ₀ = ℵ₀. With choice, a ∘ₖ b = max(a, b)\n"
            "once either is infinite: the dial drops out",
            ha="center", va="top", fontsize=8.5)
    tidy(ax, "8. Infinite sets: the dial disappears")
    ax.set_xlim(-0.5, n + 0.5); ax.set_ylim(-3, n + 0.6)
    fig.tight_layout()
    save_small(fig, "figures/sf3_division_infinite.png", dpi=130)


def op(k, a, b):
    return a + b + k * a * b


def fig_overlap_measure():
    fig, axs = plt.subplots(1, 3, figsize=(14, 4.8), gridspec_kw={"width_ratios": [1.5, 1, 1.1]})
    # 10. the overlap dial: |A| = 4, |B| = 6 in a universe of 8, overlap 2, 3 or 4
    ax = axs[0]
    N, a, b = 8, 4, 6
    cases = [(range(0, 4), range(2, 8), "as far apart as N allows"),
             (range(0, 4), range(1, 7), "independent"),
             (range(0, 4), range(0, 6), "nested")]
    for r, (A, B, name) in enumerate(cases):
        y0 = 7.5 - 3.4 * r
        c = len(set(A) & set(B))
        for x in range(N):
            inA, inB = x in A, x in B
            cell(ax, x, y0 + 1, BLUE if inA else "#f2f2f2", ec="#999999")
            cell(ax, x, y0, ORANGE if inB else "#f2f2f2", ec="#999999")
            if inA and inB:
                ax.add_patch(Rectangle((x, y0), 1, 2, fill=False, ec=GREEN, lw=2.5))
        k = Fr(-c, a * b)
        wall = Fr(a * b, c)
        ax.text(N + .4, y0 + 1.55, f"{name}: overlap {c}", fontsize=9, va="center")
        ax.text(N + .4, y0 + .55, f"dial k = {k}, wall = {wall}", fontsize=9, va="center")
        ax.text(N + .4, y0 - .4, f"|A ∪ B| = 4 ∘ 6 = {op(k, a, b)}", fontsize=9, va="center")
    ax.text(-.2, 9.9, "A (blue, 4) and B (orange, 6) in a universe of 8; green = shared", fontsize=9)
    ax.set_xlim(-.5, 17)
    ax.set_ylim(0, 10.5)
    tidy(ax, "10. Every union is the operation at the overlap dial")
    # 11. three-way miss
    ax = axs[1]
    pts = {0: (1.5, 1.5), 1: (0, 3), 2: (3, 3), 3: (1.5, -0.2)}
    for i, (x, y) in pts.items():
        ax.add_patch(Rectangle((x, y), 1, 1, fc="#f2f2f2", ec="#555555"))
        ax.text(x + .5, y + .5, str(i), ha="center", va="center", fontsize=11)
    for j, col in zip((1, 2, 3), (BLUE, ORANGE, GREEN)):
        (x0, y0), (x1, y1) = pts[0], pts[j]
        ax.plot([x0 + .5, x1 + .5], [y0 + .5, y1 + .5], color=col, lw=6, alpha=.45, solid_capstyle="round")
    ax.text(2, -1.3, "{0,1}, {0,2}, {0,3}: each pair shares one point,\nso each pair sits at dial −1/4",
            ha="center", fontsize=9)
    ax.text(2, -2.9, "union: 4 points\nchained at −1/4: (2 ∘ 2) ∘ 2 = 7/2", ha="center", fontsize=9, color=RED)
    ax.set_xlim(-1, 5)
    ax.set_ylim(-3.6, 4.6)
    tidy(ax, "11. Miss: one dial can't chain three sets")
    # 12. measured, the dial comes back
    ax = axs[2]
    p, q = .4, .3
    ax.add_patch(Rectangle((0, 0), 1, 1, fc="#f2f2f2", ec="#555555"))
    ax.add_patch(Rectangle((0, 0), p, 1, fc=BLUE, alpha=.55, ec="none"))
    ax.add_patch(Rectangle((0, 0), 1, q, fc=ORANGE, alpha=.55, ec="none"))
    ax.text(p / 2, .7, f"A: area {p}", ha="center", fontsize=9, rotation=90)
    ax.text(.72, q / 2, f"B: area {q}", ha="center", va="center", fontsize=9)
    ax.text(.5, -.13, f"area of A ∪ B = {p} ∘ {q} at dial −1 = {op(-1, p, q):.2f}",
            ha="center", fontsize=9)
    ax.text(.5, -.25, "counted, both sets are infinite and a ∘ b = max(a, b);\nmeasured, the dial is back",
            ha="center", fontsize=9, va="top")
    ax.set_xlim(-.05, 1.05)
    ax.set_ylim(-.45, 1.05)
    tidy(ax, "12. Infinite sets: measure them and the dial returns")
    fig.tight_layout()
    save_small(fig, "figures/sf4_overlap_measure.png", dpi=130)


def fig_one_rule():
    fig, axs = plt.subplots(1, 3, figsize=(15, 5.2), gridspec_kw={"width_ratios": [1, 1.35, 1]})
    # 13. the overlap is counted twice, the cross term takes it away once
    ax = axs[0]
    ax.add_patch(Rectangle((0, 1), 4, 3, fc=BLUE, alpha=.55, ec=BLUE, lw=1.5))
    ax.add_patch(Rectangle((2.6, 0), 4, 3, fc=ORANGE, alpha=.55, ec=ORANGE, lw=1.5))
    ax.add_patch(Rectangle((2.6, 1), 1.4, 2, fc=GREEN, ec="white", lw=1.5))
    ax.text(1.3, 2.5, "A", ha="center", va="center", fontsize=15)
    ax.text(5.3, 1.5, "B", ha="center", va="center", fontsize=15)
    ax.text(3.3, 2, "shared", ha="center", va="center", fontsize=9, color="white")
    ax.text(3.3, -.7, "a + b counts the green part twice", ha="center", fontsize=10)
    ax.text(3.3, -1.5, "union = a + b + k·a·b exactly when", ha="center", fontsize=10)
    ax.text(3.3, -2.2, "shared + k·a·b = 0", ha="center", fontsize=11, color=GREEN)
    ax.set_xlim(-.3, 6.9)
    ax.set_ylim(-2.7, 4.4)
    tidy(ax, "13. One rule: which dial a union sits on")
    # 14. infinite sets with a finite handle: evens and threes, period six
    ax = axs[1]
    for n in range(18):
        x, y = n % 6, 4 - 1.5 * (n // 6)
        two, three = n % 2 == 0, n % 3 == 0
        c = GREEN if two and three else BLUE if two else ORANGE if three else "#eeeeee"
        cell(ax, x, y, c)
        ax.text(x + .5, y + .5, str(n), ha="center", va="center", fontsize=10,
                color="white" if two or three else "#555555")
    for r in range(3):
        ax.text(6.25, 4.5 - 1.5 * r, "4 of 6", va="center", fontsize=10)
    ax.text(3, .35, "and so on forever", ha="center", fontsize=9, color="#555555")
    ax.text(3.4, -.7, "evens (3 per window) and multiples of three (2); both in green (1)", ha="center", fontsize=9.5)
    ax.text(3.4, -1.5, f"3 ∘ 2 = {op(Fr(-1, 6), 3, 2)} on the dial −1/6", ha="center", fontsize=11, color=RED)
    ax.set_xlim(-1, 8)
    ax.set_ylim(-2, 5.4)
    tidy(ax, "14. Infinite sets, sized by one window")
    # 15. three sets: the centre decides
    ax = axs[2]
    from matplotlib.patches import Circle
    for (x, y), c, t, (tx, ty) in (((-.6, .35), BLUE, "A", (-1.15, .7)), ((.6, .35), ORANGE, "B", (1.15, .7)),
                                   ((0, -.65), GREY, "C", (0, -1.25))):
        ax.add_patch(Circle((x, y), 1, fc=c, alpha=.5, ec=c, lw=1.5))
        ax.text(tx, ty, t, ha="center", va="center", fontsize=15)
    ax.plot(0, 0, "o", ms=24, color=GREEN)
    ax.text(0, 0, "?", ha="center", va="center", color="white", fontsize=13)
    ax.text(0, -2.1, "every pair on dial k is not enough:", ha="center", fontsize=10)
    ax.text(0, -2.5, "one dial chains all three exactly when", ha="center", fontsize=10)
    ax.text(0, -2.95, "the centre has size k²·a·b·c", ha="center", fontsize=11, color=GREEN)
    ax.set_xlim(-2, 2)
    ax.set_ylim(-3.2, 1.6)
    tidy(ax, "15. Three sets: the centre decides")
    fig.tight_layout()
    save_small(fig, "figures/sf5_one_rule.png", dpi=130)


if __name__ == "__main__":
    fig_finite()
    fig_universe()
    fig_division_infinite()
    fig_overlap_measure()
    fig_one_rule()
    print("wrote figures/sf1_finite.png, sf2_universe.png, sf3_division_infinite.png, sf4_overlap_measure.png, "
          "sf5_one_rule.png")
