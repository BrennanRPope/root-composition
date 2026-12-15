"""Figures for 0.4.4.6. The sample points are exact 2-adic valuations of random rationals (checks.py's sampler)."""
import random
from fractions import Fraction as F
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from checks import vp, circ, tcirc, rnd

random.seed(7)
import os
os.makedirs("figures", exist_ok=True)

ADD, MUL = "#3b7dd8", "#d8693b"


def tropical_line(ax, K, lim=6, lw=2.5):
    v = -K
    ax.plot([v, lim], [v, lim], "k", lw=lw)
    ax.plot([v, -lim], [v, v], "k", lw=lw)
    ax.plot([v, v], [v, -lim], "k", lw=lw)
    ax.plot([v], [v], "o", color="crimson", ms=9, zorder=5)


# Fig 1: the tropical line of a o_k b at K = 0, with 2-adic samples
fig, ax = plt.subplots(figsize=(6, 6))
lim = 6
ax.fill([0, lim, lim], [0, 0, lim], color=ADD, alpha=0.12)
ax.fill([0, 0, lim], [0, lim, lim], color=ADD, alpha=0.20)
ax.fill([0, -lim, -lim, 0], [0, 0, -lim, -lim], color=MUL, alpha=0.15)
ax.fill([0, -lim, -lim, 0], [0, 0, lim, lim], color=ADD, alpha=0.20)
ax.fill([0, lim, lim, 0], [0, 0, -lim, -lim], color=ADD, alpha=0.12)
tropical_line(ax, 0)
pts = {"on": [], "off": []}
for _ in range(3000):
    k = F(random.choice([1, -1, 3, -3, 5, 7]), random.choice([1, 3, 5]))  # v_2(k) = 0, so K = 0
    a, b = rnd(2), rnd(2)
    A, B = vp(a, 2), vp(b, 2)
    if A is None or B is None:
        continue
    exact = vp(circ(k, a, b), 2) == tcirc(0, A, B)
    pts["on" if exact else "off"].append((A + random.uniform(-.25, .25), B + random.uniform(-.25, .25)))
for key, c, lab in [("on", "#2a2a2a", "v(a∘b) = tropical value"), ("off", "crimson", "v(a∘b) above it (only on the line)")]:
    if pts[key]:
        xs, ys = zip(*pts[key])
        ax.scatter(xs, ys, s=4, c=c, alpha=0.5, label=lab)
ax.text(2.2, 4.5, "min is A\n(adds)", fontsize=11)
ax.text(4.2, 1.5, "min is B\n(adds)", fontsize=11)
ax.text(-5.5, -4.5, "min is A+B+K\n(multiplies)", fontsize=11)
ax.annotate("vertex = the wall's\nvaluation (−v k, −v k)", (0, 0), (-5.6, 3.5), arrowprops=dict(arrowstyle="->"), fontsize=10)
ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim)
ax.set_xlabel("A = v(a)  (2-adic)"); ax.set_ylabel("B = v(b)")
ax.set_title("a + b + k·ab read tropically: min(A, B, K + A + B), K = v(k) = 0")
ax.legend(loc="lower right", fontsize=8)
fig.tight_layout(); fig.savefig("figures/fig1-tropical-line.png", dpi=90); plt.close(fig)

# Fig 2: the dial slides the vertex along the diagonal
fig, ax = plt.subplots(figsize=(5.5, 5.5))
for K, c in [(-3, "#7a3bd8"), (0, "k"), (2, "#2a9d55")]:
    v = -K
    ax.plot([v, 6], [v, 6], color=c, lw=2); ax.plot([v, -6], [v, v], color=c, lw=2); ax.plot([v, v], [v, -6], color=c, lw=2)
    ax.plot([v], [v], "o", color=c, ms=8)
    ax.text(v + 0.2, v - 0.6, f"v(k) = {K}", color=c)
ax.plot([-6, 6], [-6, 6], ":", color="gray")
ax.set_xlim(-6, 6); ax.set_ylim(-6, 6)
ax.set_xlabel("A = v(a)"); ax.set_ylabel("B = v(b)")
ax.set_title("The dial k slides the vertex to (−v k, −v k)\n(k = 0: v k = ∞, the vertex leaves; only min(A, B) is left)")
fig.tight_layout(); fig.savefig("figures/fig2-dial-slides-vertex.png", dpi=90); plt.close(fig)

# Fig 3: the slope 1 + k·a read tropically: no wall, a crease
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 4))
K = 0
As = list(range(-6, 7))
ax1.plot(As, [min(0, K + A) for A in As], "o-", color="k")
ax1.axvline(-K, color="crimson", ls="--")
ax1.text(-K + 0.2, -5, "crease at A = −v k\n(where the wall was)", color="crimson")
ax1.set_xlabel("A = v(a)"); ax1.set_ylabel("S(A) = min(0, K + A)")
ax1.set_title("Tropical slope: flat (= tropical 1) above the crease,\nnever ∞, so no flat line and no wall")
ax2.plot(As, [tcirc(0, A, 0) for A in As], "o-", color="crimson", label="A ∘ W  with W = −v k = 0")
ax2.plot(As, As, ":", color="gray", label="A")
ax2.set_xlabel("A"); ax2.set_ylabel("A ∘ W")
ax2.set_title("The wall value only clamps: A ∘ W = min(A, W)\n(absorbs above, passes below)")
ax2.legend(fontsize=8)
fig.tight_layout(); fig.savefig("figures/fig3-no-wall-crease.png", dpi=90); plt.close(fig)
print("figures written")
