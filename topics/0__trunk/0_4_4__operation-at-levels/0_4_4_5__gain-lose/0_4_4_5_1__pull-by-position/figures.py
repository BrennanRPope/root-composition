#!/usr/bin/env python3
"""Pictures for 0.4.4.5.1 (our own drawings, matplotlib only)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

# 1. Grains with their own knob, and what can cross each boundary.
fig, axs = plt.subplots(2, 1, figsize=(11, 4.6))
ax = axs[0]
for i in range(16):
    pulled = i < 8
    ax.add_patch(Rectangle((i, 0), 0.92, 0.92, color="C0" if pulled else "C1", alpha=0.75))
    ax.text(i + 0.46, 0.46, "u²=−1" if pulled else "u²=0", ha="center", va="center", fontsize=6.5, color="white")
ax.annotate("", (8.9, 1.25), (7.0, 1.25), arrowprops=dict(arrowstyle="->", color="C3", lw=2))
ax.text(7.95, 1.4, "complex → dual: nothing passes", ha="center", fontsize=8, color="C3")
ax.annotate("", (7.0, -0.35), (8.9, -0.35), arrowprops=dict(arrowstyle="->", color="k", lw=1.5))
ax.text(7.95, -0.75, "dual → complex: passes only by dropping the ghost", ha="center", fontsize=8)
ax.text(3.9, 1.15, "pulled region: complex", ha="center", fontsize=9, color="C0")
ax.text(12.0, 1.15, "unpulled region: dual (ghosts live here)", ha="center", fontsize=9, color="C1")
ax.set_xlim(-0.3, 16.2); ax.set_ylim(-1.0, 1.8); ax.axis("off")
ax = axs[1]
cols = {1: "C0", 2: "C4", 4: "C2"}
lay = [1] * 5 + [2] * 5 + [4] * 6
for i, w in enumerate(lay):
    ax.add_patch(Rectangle((i, 0), 0.92, 0.92, color=cols[w], alpha=0.75))
    ax.text(i + 0.46, 0.46, f"u²=−{w}", ha="center", va="center", fontsize=6.5, color="white")
ax.text(4.95, 1.2, "pull 1 | pull 2: a wall\n(would need √2)", ha="center", fontsize=8, color="C3")
ax.text(9.95, 1.2, "pull 2 | pull 4: a wall too\n(4/2 = 2, not a square)", ha="center", fontsize=8, color="C3")
ax.text(13.5, -0.55, "pull 1 and pull 4 could pass a turn (4/1 = 2²)", ha="center", fontsize=8)
ax.set_xlim(-0.3, 16.2); ax.set_ylim(-1.0, 1.9); ax.axis("off")
fig.suptitle("A number system whose knob varies by grain: side by side holds; the boundary is a valve", fontsize=11)
fig.tight_layout(rect=[0, 0, 1, 0.94]); fig.savefig("figures/grains_and_boundary.png", dpi=130); plt.close(fig)

# 2. Coupled grains: where the modes of a 24-grain ring sit.
def lap(n):
    N = len(n); M = np.zeros((N, N))
    for i in range(N):
        j = (i + 1) % N; M[i, i] += n[i]; M[j, j] += n[i]; M[i, j] -= n[i]; M[j, i] -= n[i]
    return np.sort(np.linalg.eigvalsh(M))
worlds = [("pulled region (meetings 1) beside 12 unmet grains", [1] * 11 + [0] * 13),
          ("meetings 3 in the pulled region", [3] * 11 + [0] * 13),
          ("a weak meeting 0.01 across the unpulled side", [1] * 11 + [0.01] * 13),
          ("every grain met (meetings 1)", [1] * 24)]
fig, ax = plt.subplots(figsize=(10, 4.2))
ax.axvspan(0, 4, color="C0", alpha=0.1); ax.text(2, 4.35, "turning band (complex modes)", ha="center", fontsize=8,
                                                 color="C0")
for k, (name, n) in enumerate(worlds):
    mu = lap(n); y = 3 - k
    ghosts = np.abs(mu) < 1e-9
    ax.plot(mu[~ghosts], [y] * int((~ghosts).sum()), "o", ms=5, color="C0")
    ax.plot([0], [y], "s", ms=9, color="C1")
    ax.text(-0.25, y + 0.22, f"{int(ghosts.sum())} ghost{'s' if ghosts.sum() != 1 else ''}", fontsize=8, color="C1",
            ha="right")
    split = mu > 4 + 1e-9
    if split.any(): ax.plot(mu[split], [y] * int(split.sum()), "o", ms=5, color="C3")
    ax.text(12.1, y, name, fontsize=8, va="center")
ax.set_yticks([]); ax.set_xlim(-1.6, 21); ax.set_ylim(-0.7, 4.7)
ax.set_xlabel("pull of each mode μ (tick t = 2 − μ): 0 is a ghost (dual), 0 to 4 turns (complex), past 4 splits")
ax.set_title("Meetings never pull a cluster's common motion: one ghost per cluster, always", fontsize=10)
ax.text(5.2, -0.45, "red: split modes (growth and decay)", fontsize=8, color="C3")
fig.tight_layout(); fig.savefig("figures/modes_by_region.png", dpi=130); plt.close(fig)
print("wrote figures/grains_and_boundary.png, figures/modes_by_region.png")
