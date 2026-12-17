"""Pictures for congruence monoids on the dial (page 7.4.6).  Run: python3 figures.py  (writes figures/*.png)

Colour key: green = the regular monoid (origin on a whole number) and the dials that split one way, orange = an
origin between whole numbers, and the dials that split many ways with one length, red = how far splitting can
stretch, grey = numbers outside the monoid.
"""
import io, os
from fractions import Fraction
from math import gcd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image

GREEN, ORANGE, RED, GREY = "#2e7d32", "#ef6c00", "#c62828", "#9e9e9e"
HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "figures"), exist_ok=True)

def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)

# Figure 1: the congruence monoids mod 6 and mod 10, each with the origin of its dial marked.
fig, axes = plt.subplots(2, 1, figsize=(9.5, 5.2))
for ax, b in zip(axes, (6, 10)):
    res = [a for a in range(1, b + 1) if (a*a - a) % b == 0]
    N = 4*b
    for row, a in enumerate(res):
        y = -row
        e = Fraction(1 - a, b)
        whole = e.denominator == 1
        col = GREEN if whole else ORANGE
        ax.plot([-1.5, N], [y, y], color=GREY, lw=0.6, zorder=0)
        ax.scatter([a + b*x for x in range(N) if a + b*x <= N], [y]*len([x for x in range(N) if a + b*x <= N]),
                   s=26, color=col, zorder=2)
        # the origin, drawn in the monoid's own units: the number a + b e = 1
        ax.scatter([1], [y], marker="*", s=180, color=col, edgecolors="black", linewidths=0.6, zorder=3)
        ax.text(-2.5, y, "M(%d, %d)" % (a, b), ha="right", va="center", fontsize=10)
        ax.text(N + 1, y, "origin e = %s%s" % (e, "  (a whole number)" if whole else "  (between whole numbers)"),
                va="center", fontsize=9, color=col)
    ax.set_xlim(-9, N + 16); ax.set_ylim(-len(res) + 0.4, 0.6); ax.set_yticks([])
    ax.spines[["left", "right", "top"]].set_visible(False)
    ax.set_xticks([1] + list(range(b, N + 1, b)))
axes[0].set_title("Every congruence monoid is dial b with its origin moved: the star is 1, at x = e = (1 - a)/b", fontsize=11)
axes[1].set_xlabel("the numbers a, a + b, a + 2b, ... (dots); the star is the 1 that has to be added by hand unless a = 1")
fig.tight_layout()
save_small(fig, os.path.join(HERE, "figures", "fig1_origins.png"), dpi=110)
plt.close(fig)

# Figure 2: how far splitting stretches on dial k: one number with a 2-piece and a D-piece splitting.
def davenport(k):
    G = [g for g in range(2, k) if gcd(g, k) == 1]
    best = 0
    def dfs(start, n, subs):
        nonlocal best
        best = max(best, n)
        for i in range(start, len(G)):
            g = G[i]
            new = subs | {g} | {s*g % k for s in subs}
            if 1 in new: continue
            dfs(i, n + 1, new)
    dfs(0, 0, frozenset())
    return best + 1
ks = list(range(1, 21))
Ds = [1 if k <= 2 else davenport(k) for k in ks]
fig, ax = plt.subplots(figsize=(9.5, 3.8))
ax.bar(ks, [D/2 if k > 2 else 1 for k, D in zip(ks, Ds)],
       color=[GREEN if k <= 2 else ORANGE if D == 2 else RED for k, D in zip(ks, Ds)])
for k, D in zip(ks, Ds):
    ax.text(k, (D/2 if k > 2 else 1) + 0.15, "1" if k <= 2 else "%d/2" % D, ha="center", fontsize=8)
ax.axhline(1, color=GREY, lw=0.8, ls="--")
ax.set_xticks(ks); ax.set_xlabel("dial k (the slopes 1 + kn)")
ax.set_ylabel("longest / shortest splitting")
ax.set_title("Green: one splitting. Orange (dials 3, 4, 6): many splittings, always the same number of pieces.\n"
             "Red: one number splits into 2 pieces and into D, D the Davenport constant of the units mod k (check 6;\n"
             "orange: page 7.4.5, check 8)",
             fontsize=10)
ax.spines[["right", "top"]].set_visible(False)
fig.tight_layout()
save_small(fig, os.path.join(HERE, "figures", "fig2_stretch.png"), dpi=110)
plt.close(fig)
print("wrote figures/fig1_origins.png, figures/fig2_stretch.png")
