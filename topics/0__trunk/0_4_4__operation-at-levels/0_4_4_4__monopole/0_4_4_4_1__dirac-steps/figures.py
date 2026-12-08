#!/usr/bin/env python3
"""Pictures for 0.4.4.4.1, Dirac's steps (our own drawings, matplotlib only)."""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

rng = np.random.default_rng(8)

# 1. Two ways round a tetrahedron, drawn opened out so each face shows on its own.
P = {0: np.array([0.0, 0.0]), 1: np.array([2.2, -0.35]), 2: np.array([2.9, 1.2]), 3: np.array([1.15, 2.35])}
fig, axes = plt.subplots(1, 2, figsize=(11, 5.2))
cols = ["#4C72B0", "#55A868"]
for ax, (title, faces) in zip(axes, [("(a b) c: faces 012 and 023", [(0, 1, 2), (0, 2, 3)]),
                                       ("a (b c): faces 123 and 013", [(1, 2, 3), (0, 1, 3)])]):
    cen = sum(P.values()) / 4
    for f, col in zip(faces, cols):
        fc = sum(P[i] for i in f) / 3
        push = (fc - cen) * 0.9                       # open the faces out from the middle
        pts = [P[i] + push for i in f]
        ax.add_patch(Polygon(pts, closed=True, alpha=0.35, color=col, ec="k", lw=1.2))
        ax.text(*(fc + push), "face " + "".join(map(str, f)), ha="center", va="center", fontsize=11, weight="bold")
        for i, pt in zip(f, pts):
            ax.plot(*pt, "o", color="k", ms=4); ax.text(pt[0] + 0.06, pt[1] + 0.06, str(i), fontsize=9)
    ax.set_title(title, fontsize=12); ax.set_aspect("equal"); ax.axis("off")
    ax.set_xlim(-1.2, 4.2); ax.set_ylim(-1.3, 3.4)
fig.text(0.5, 0.06, "Moves a: 0→1, b: 1→2, c: 2→3. The four faces together close the tetrahedron, so the two groupings\n"
         "agree exactly when the turn round that closed surface is 1. Turns between corner frames always give 1 (Lean, bianchi).",
         ha="center", fontsize=10)
fig.tight_layout(rect=(0, 0.12, 1, 0.94)); fig.savefig("figures/two_ways_round.png", dpi=130); plt.close(fig)

# 2. Dirac's steps: the closed-surface turn round a point charge.
x = np.linspace(0, 3.4, 2000)                   # 2 e g
turn_gap = np.abs(1 - np.exp(2j*np.pi*x))       # |1 - exp(i 4 pi e g)|
fig, ax = plt.subplots(figsize=(9, 5.2))
ax.plot(x, turn_gap, color="#4C72B0", lw=2, label="gap that turns (complex values): |1 − exp(i·4π e g)|")
ax.plot(x, 0.6*x, color="#C44E52", lw=2, ls="--", label="gap that adds (no wrap, like the real tables): ∝ e g")
for n in range(4):
    ax.plot(n, 0, "o", color="#2CA02C", ms=9, zorder=5)
    ax.annotate(["no charge", "e g = 1/2", "e g = 1", "e g = 3/2"][n], (n, 0), (n + 0.1, 0.12), ha="center", fontsize=9,
                arrowprops=dict(arrowstyle="-", color="#2CA02C"))
ax.set_xlabel("2 e g  (charge × coupling, in Dirac's units)"); ax.set_ylabel("how far grouping fails")
ax.set_ylim(-0.1, 2.3); ax.set_xlim(0, 3.4)
ax.set_title("Grouping round a point charge holds only at whole turns (green): Dirac's steps.\n"
             "A gap that adds instead of turning holds only at zero charge.")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.18), ncol=1, fontsize=9); fig.tight_layout()
fig.savefig("figures/dirac_steps.png", dpi=130); plt.close(fig)

# 3. A uniform charge: smooth space and grains.
fig, axes = plt.subplots(1, 2, figsize=(11, 4.4))
V = np.linspace(0, 4, 1500)
for erho, c in [(1.0, "#4C72B0"), (2.6, "#8172B3")]:
    axes[0].plot(V, np.abs(1 - np.exp(1j*erho*V*2*np.pi)), color=c, lw=1.8, label=f"e ρ = {erho} turns per unit volume")
axes[0].set_xlabel("volume of the tetrahedron the three moves span"); axes[0].set_ylabel("how far grouping fails")
axes[0].set_title("Smooth space: any nonzero density fails on most triples")
axes[0].legend(fontsize=9, loc="upper right")
s = np.logspace(-3, 0, 100)                     # grain side, in units of a chosen length
axes[1].loglog(s, 1/s**3, color="#C44E52", lw=2)
axes[1].set_xlabel("grain size (side of a cell)"); axes[1].set_ylabel("smallest uniform density allowed\n(whole turns per unit volume)")
axes[1].set_title("Grains: one whole turn per cell at least,\nso the density runs off as the grains shrink")
axes[1].invert_xaxis()
fig.tight_layout(); fig.savefig("figures/uniform_on_grains.png", dpi=130); plt.close(fig)

# 4. A lattice of frames: charges in whole steps.
L = 10
th = rng.uniform(-np.pi, np.pi, size=(3, L, L, L))
def plaq(mu, nu):
    sh = lambda a, d: np.roll(a, -1, axis=d)
    return th[mu] + sh(th[nu], mu) - sh(th[mu], nu) - th[nu]
m = np.zeros((L, L, L))
for (mu, nu) in [(0, 1), (1, 2), (2, 0)]:
    lam = 3 - mu - nu; p = plaq(mu, nu)
    pbar = p - 2*np.pi*np.round(p/(2*np.pi))
    m += (np.roll(pbar, -1, axis=lam) - pbar)/(2*np.pi)
fig, axes = plt.subplots(1, 2, figsize=(11, 4.6))
im = axes[0].imshow(np.round(m[:, :, 3]).T, origin="lower", cmap="coolwarm", vmin=-2, vmax=2)
axes[0].set_title("One slice of a 10×10×10 lattice of frames with random\nlink turns: each cell holds a whole number of turns")
axes[0].set_xlabel("x"); axes[0].set_ylabel("y")
cb = fig.colorbar(im, ax=axes[0], ticks=[-2, -1, 0, 1, 2]); cb.set_label("charge in the cell (whole turns)")
axes[1].hist(m.flatten(), bins=np.linspace(-2.5, 2.5, 501), color="#4C72B0")
axes[1].set_yscale("log"); axes[1].set_xlabel("sum of a cell's outward face angles ÷ full turn")
axes[1].set_ylabel("cells"); axes[1].set_title(f"All {L**3} cells: spikes only at whole numbers\n(DeGrand and Toussaint's lattice monopoles)")
fig.tight_layout(); fig.savefig("figures/lattice_charges.png", dpi=130); plt.close(fig)
print("wrote 4 figures")
