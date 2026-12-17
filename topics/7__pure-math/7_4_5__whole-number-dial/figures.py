"""Pictures for the whole-number dial (page 7.4.5).  Run: python3 figures.py  (writes figures/*.png)

Colour key: green = built and checked here, orange = known (Hilbert's example), red = where unique splitting fails.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

GREEN, ORANGE, RED, GREY = "#2e7d32", "#ef6c00", "#c62828", "#9e9e9e"
circ = lambda k, a, b: a + b + k*a*b

# Figure 1: the slopes 1 + k*n on dials 1, 2, 3, 4, with one slope and its divisors.
fig, ax = plt.subplots(figsize=(9, 3.6))
N = 50
for row, (k, s) in enumerate([(1, 45), (2, 45), (3, 4), (4, 9)]):
    y = -row
    slopes = [1 + k*n for n in range(N) if 1 + k*n <= N]
    ax.scatter(range(1, N + 1), [y]*N, s=10, color=GREY, zorder=1)
    ax.scatter(slopes, [y]*len(slopes), s=28, color=GREEN, zorder=2)
    divs = [d for d in range(1, s + 1) if s % d == 0]
    for d in divs:
        ok = (d - 1) % k == 0
        ax.scatter([d], [y], s=110, facecolors="none", edgecolors=GREEN if ok else RED, linewidths=2, zorder=3)
    closed = all((d - 1) % k == 0 for d in divs)
    ax.text(-1, y, "dial %d" % k, ha="right", va="center", fontsize=10)
    ax.text(N + 1.5, y, ("divisors of %d: all slopes" % s) if closed else
            ("divisor %s of %d is not a slope" % (", ".join(str(d) for d in divs if (d - 1) % k), s)),
            va="center", fontsize=9, color=GREEN if closed else RED)
ax.set_xlim(-8, N + 26); ax.set_ylim(-3.6, 0.6); ax.set_yticks([])
ax.set_xticks([1, 10, 20, 30, 40, 50]); ax.spines[["left", "right", "top"]].set_visible(False)
ax.set_title("The slopes 1 + k·n (green dots) and the divisors of one slope (circles)", fontsize=11)
fig.tight_layout(); fig.savefig("figures/slopes_and_divisors.png", dpi=90); plt.close(fig)

# Figure 2: smallest value with two splittings into unsplittable pieces, dials 0..12, against the witness.
def two_way_smallest(k, bound):
    pairs = {}
    for b in range(1, bound):
        for c in range(b, bound):
            v = circ(k, b, c)
            if v >= bound: break
            pairs.setdefault(v, []).append((b, c))
    memo = {}
    def fact(v):
        if v in memo: return memo[v]
        res = {(v,)} if v not in pairs else {tuple(sorted(x + y)) for b, c in pairs[v] for x in fact(b) for y in fact(c)}
        memo[v] = res; return res
    return next((v for v in range(1, bound) if len(fact(v)) > 1), None)

ks = list(range(0, 13))
fig, ax = plt.subplots(figsize=(8, 3.6))
for k in ks:
    if k <= 2:
        ax.bar(k, 1, color=GREEN, alpha=0.35)
        ax.text(k, 1.15, "one way\n(proved)", ha="center", fontsize=8, color=GREEN)
        continue
    n = k - 3
    w = circ(k, 2*n + 3, 2*n + 3)
    s = two_way_smallest(k, w + 1)
    ax.bar(k, s, color=ORANGE if k == 4 else RED)
    ax.scatter([k], [w], marker="_", s=200, color="black", zorder=3)
ax.set_yscale("log"); ax.set_xticks(ks); ax.set_xlabel("dial k")
ax.set_ylabel("smallest value that splits two ways")
ax.set_title("Unique splitting holds on dials 0, 1, 2 and fails on every dial from 3 up\n"
             "(bars: smallest two-way value, found by search; black ticks: the one-identity witness; orange: Hilbert's 110)",
             fontsize=9)
fig.tight_layout(); fig.savefig("figures/two_way_values.png", dpi=90); plt.close(fig)
print("wrote figures/slopes_and_divisors.png, figures/two_way_values.png")
