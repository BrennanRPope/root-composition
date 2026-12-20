"""Round 38: a different centre around the sedenion zeros. Left: in the lift a meeting at dial k is (1 + ka)(1 + kb);
zero divisors are pure imaginary, so the values a meeting can lose information on sit on one slice, real part -1/k.
Moving the centre (the dial) moves the slice: shown for dials 1, 2, 3, -1, -2. Middle: the example value
-1 + e1 + e10: the dimension of partners its lift has (values it sends to nothing) at each dial: 4 at dial 1 only, 0
everywhere else. Right: two neighbouring dials read together: (k + 1)(a o_k b) - k (a o_(k+1) b) - a = b for every
pair, so the undo always comes back."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from zero_views import L, vec, N

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))
ax = axes[0]
cols = {1: "#c0392b", 2: "#d08a2a", 3: "#2a7a2a", -1: "#4a7bd0", -2: "#7a4ad0"}
for k, c in cols.items():
    x = -1 / k
    ax.axvline(x, color=c, lw=2.5, alpha=0.8)
    ax.text(x, 1.05, "dial %d" % k, rotation=90, ha="right", va="bottom", fontsize=8, color=c)
ax.axvline(0, color="k", lw=0.6, ls=":")
ax.text(0.03, -1.1, "imaginary values:\nnever caught", fontsize=8)
ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.3, 1.6)
ax.set_xlabel("real part of a"); ax.set_ylabel("imaginary part (sketch)")
ax.set_yticks([])
ax.set_title("Each dial loses information on one slice,\nreal part −1/k; moving the dial moves it", fontsize=10)

ax = axes[1]
a = vec({0: -1, 1: 1, 10: 1})
ks = [-3, -2, -1, 1, 2, 3]
dims = [N - np.linalg.matrix_rank(L(np.eye(N)[0] + k * a), tol=1e-9) for k in ks]
ax.bar(range(len(ks)), dims, color=["#c0392b" if d else "#2a7a2a" for d in dims])
ax.set_xticks(range(len(ks))); ax.set_xticklabels(["dial %d" % k for k in ks], fontsize=8)
ax.set_ylabel("values the lift of a sends to nothing")
ax.set_ylim(0, 5)
ax.set_title("a = −1 + e1 + e10: lost only at dial 1,\nkept at every other centre", fontsize=10)

ax = axes[2]; ax.axis("off")
ax.text(0.5, 0.78, "a ∘ₖ b  and  a ∘ₖ₊₁ b", ha="center", fontsize=13)
ax.annotate("", xy=(0.5, 0.48), xytext=(0.5, 0.68), arrowprops=dict(arrowstyle="->", lw=2))
ax.text(0.5, 0.36, "(k + 1)(a ∘ₖ b) − k(a ∘ₖ₊₁ b) − a = b", ha="center", fontsize=12, color="#2a7a2a")
ax.text(0.5, 0.18, "for every pair of sedenions, zero divisors included;\nno division, nothing lost", ha="center", fontsize=9)
ax.set_title("Two neighbouring centres together\ngive the undo back", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "zero_views.png")
