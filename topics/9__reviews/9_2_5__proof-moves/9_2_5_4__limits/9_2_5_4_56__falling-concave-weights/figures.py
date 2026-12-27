"""Figure for page 9.2.5.4.56: falling, concave weights total zero only on the unit circle.

Left: three lists of weights that fall to 0, bending up, straight and bending down. Right: the zeros of the totals for the two bent lists
h 0 + Σ h j·(wʲ + w⁻ʲ) in the plane of w. The printout checks, with exact fractions, the two-box identity, the step that takes
a box off and the summation by parts, on fixed weights and arrows; and, in floating point, how far the zeros sit from the circle.
Run from this folder: python3 figures.py
"""
from fractions import Fraction as Q
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))


def mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def add(u, v): return (u[0] + v[0], u[1] + v[1])
def scale(c, u): return (c*u[0], c*u[1])
def size(u): return u[0]**2 + u[1]**2
def shadow(u, v): return u[0]*v[0] + u[1]*v[1]
def total(terms):
    s = (Q(0), Q(0))
    for t in terms: s = add(s, t)
    return s


def power(w, n):
    p = (Q(1), Q(0))
    for _ in range(n): p = mul(p, w)
    return p


def arrows(w, n): return total(power(w, j) for j in range(n))
def stack(w, d): return total(scale(d[k], mul(power(w, k), arrows(w, len(d) - k))) for k in range(len(d)))
def pushed(w, d): return total(scale(d[k], arrows(w, len(d) - k)) for k in range(len(d)))
def excess(w, k, m): return size(arrows(w, k))*(size(w)**m - 1) + size(arrows(w, m))*(size(w)**k - 1)


def check(w, d):
    """Two boxes, one box off, and by parts, each from its definition."""
    N, one = len(d), (Q(-1), Q(0))
    boxes = all(2*shadow(arrows(w, k + m), mul(add(power(w, k), one), arrows(w, m))) == excess(w, k, m) for k in range(5) for m in range(5))
    p, q = stack(w, d[1:]), pushed(w, d[1:])
    off = size(stack(w, d)) - size(pushed(w, d)) == (size(w) - 1)*size(p) + size(p) - size(q) + sum(d[0]*d[k]*excess(w, k, N - k) for k in range(1, N))
    falls = [sum(d[:j + 1]) for j in range(N)]; h = [sum(falls[j:]) for j in range(N + 1)]
    v = (w[0]/size(w), -w[1]/size(w))
    whole = add((h[0], Q(0)), total(scale(h[j], add(power(w, j), power(v, j))) for j in range(1, N + 1)))
    parts = mul(add(w, one), whole) == total(scale(falls[j], add(power(w, j + 1), scale(-1, power(v, j)))) for j in range(N))
    return boxes, off, parts


if __name__ == "__main__":
    import numpy as np
    arrows_tried = [(Q(3, 2), Q(1, 3)), (Q(-1), Q(5, 4)), (Q(1, 2), Q(1, 5)), (Q(3, 5), Q(4, 5))]
    increments = [[Q(1), Q(2), Q(0), Q(1, 3), Q(5)], [Q(0), Q(0), Q(1), Q(0)], [Q(2), Q(0), Q(0)]]
    results = [check(w, d) for w in arrows_tried for d in increments]
    print("exact, %d cases: two boxes %s, one box off %s, by parts %s" % ((len(results),) + tuple(all(r[i] for r in results) for i in range(3))))

    N = 14; x = np.arange(N + 1)/N
    lists = [("bend up", (1 - x)**2.2, "#d9622b"), ("straight", 1 - x, "#666666"), ("bend down", np.sqrt(1 - x**2), "#257de0")]
    zeros = []
    for name, h, _ in lists:
        r = np.roots(np.concatenate([h[N - 1:0:-1], h[:N]])); zeros.append(r)
        gap = abs(abs(r) - 1)
        print("%-10s every zero on the circle: %s, none on it: %s" % (name, (gap < 1e-6).all(), (gap > 1e-3).all()))

    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    INK, SOFT = "#191919", "#666666"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5, "text.color": INK, "axes.labelcolor": SOFT, "xtick.color": SOFT, "ytick.color": SOFT, "axes.edgecolor": "#bbbbbb"})
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 5.1), facecolor="white")
    for (name, h, color), at, marker in zip(lists, [(3.1, .32), (6.3, .60), (10.2, .74)], "o^s"):
        left.plot(range(N + 1), h, "-", marker=marker, color=color, lw=2, ms=6, mec="white", mew=1); left.text(*at, name, color=INK, ha="right" if name == "bend up" else "left")
    left.set_xlabel("number of turns, j"); left.set_ylabel("weight"); left.spines[["top", "right"]].set_visible(False)
    left.set_title("Three lists of weights that fall to 0", loc="left", fontsize=12)
    a = np.linspace(0, 2*np.pi, 400); right.plot(np.cos(a), np.sin(a), color="#bbbbbb", lw=1.2)
    for (name, _, color), r, marker in zip(lists, zeros, "o^s"):
        if name != "straight": right.plot(r.real, r.imag, marker, color=color, ms=7, mec="white", mew=1, label="zeros, weights " + name)
    right.set_aspect("equal"); right.axis("off"); right.legend(loc="upper center", bbox_to_anchor=(0.5, 0.0), ncol=2, frameon=False)
    right.set_title("Where the weighted total is zero. Bend down: every\nzero on the circle. Bend up: none", loc="left", fontsize=12)
    fig.tight_layout(w_pad=3); save_small(fig, "figures/falling-concave-weights.png", dpi=130)
