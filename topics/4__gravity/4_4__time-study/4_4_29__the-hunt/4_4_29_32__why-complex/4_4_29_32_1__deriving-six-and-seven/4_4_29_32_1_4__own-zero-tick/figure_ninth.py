"""Round 48: turns of one ninth of a radian. Left: one radian split into nine equal steps; a hop is two steps (a
meeting in both orders), so the phase is 2/9 of a radian, and three hops round the ring of generations make six steps,
2/3 of a radian. Middle: the 50 hop counts h and unit steps 1/N from the theory's counts, shaded by how far h/N is
from the leptons' phase; only (2, 9) and (6, 27) are in the band. Right: Koide phases counted in ninths of a radian:
the leptons sit on 2.0001; as a check only, the down-type quarks sit near 1 and the up-type near 0.67."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 3, figsize=(16, 4.8))
ax = axs[0]
t = np.linspace(0, 2 * np.pi, 300)
ax.plot(np.cos(t), np.sin(t), color="#ddd")
for k in range(10):
    a = k / 9
    ax.plot([0.9 * math.cos(a), 1.05 * math.cos(a)], [0.9 * math.sin(a), 1.05 * math.sin(a)], color="#7a4ab0", lw=1)
for k, col in ((0, "#d07a10"), (1, "#2a7a2a"), (2, "#2a6ab0")):
    a0, a1 = 2 * k / 9, 2 * (k + 1) / 9
    tt = np.linspace(a0, a1, 30)
    ax.plot(1.15 * np.cos(tt), 1.15 * np.sin(tt), color=col, lw=4)
    ax.text(1.32 * math.cos((a0 + a1) / 2), 1.32 * math.sin((a0 + a1) / 2), f"hop {k + 1}", color=col, fontsize=8, ha="center")
ax.plot([0, math.cos(1)], [0, math.sin(1)], color="#7a4ab0", ls=":")
ax.text(-0.45, 1.2, "dotted: 1 radian = 9 steps", color="#7a4ab0", fontsize=9)
ax.text(-0.95, -0.6, "a hop = 2 steps (both orders)\nphase = 2/9 rad = 12.73°\nround the ring = 6 steps = 2/3 rad", fontsize=9)
ax.set_xlim(-1.2, 1.6); ax.set_ylim(-1.1, 1.5); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("a radian in ninths; a hop is two of them", fontsize=10)

ax = axs[1]
Ns = [1, 2, 3, 4, 6, 8, 9, 12, 24, 27]; hs = [1, 2, 3, 4, 6]
tgt = 0.2222296
G = np.array([[abs(math.degrees(h / N - tgt)) for N in Ns] for h in hs])
im = ax.imshow(np.log10(G + 1e-4), cmap="viridis_r", aspect="auto")
for i, h in enumerate(hs):
    for j, N in enumerate(Ns):
        if (h, N) in ((2, 9), (6, 27)):
            ax.add_patch(plt.Rectangle((j - 0.5, i - 0.5), 1, 1, fill=False, ec="#d02020", lw=2.5))
ax.set_xticks(range(len(Ns))); ax.set_xticklabels(Ns); ax.set_yticks(range(len(hs))); ax.set_yticklabels(hs)
ax.set_xlabel("unit step 1/N of a radian"); ax.set_ylabel("steps per hop h")
cb = fig.colorbar(im, ax=ax); cb.set_label("log10 of degrees from the leptons' phase")
ax.set_title("50 pairs from the theory's counts:\nonly 2 × 1/9 and 6 × 1/27 in the band (red)", fontsize=10)

ax = axs[2]
ax.axhline(0, color="#ccc")
for k in range(0, 4):
    ax.axvline(k, color="#eee", lw=1)
ax.plot([2.00007], [0], "o", color="#2a7a2a", ms=9, label="charged leptons: 2.0001")
ax.errorbar([0.992], [0.4], xerr=[[0.042], [0.068]], fmt="s", color="#7a4ab0", capsize=4, label="down, strange, bottom (check only)")
ax.plot([0.670], [-0.4], "^", color="#888", ms=8, label="up, charm, top (check only)")
ax.set_xlim(-0.2, 3.2); ax.set_ylim(-1, 1); ax.set_yticks([]); ax.set_xlabel("Koide phase in ninths of a radian")
ax.legend(fontsize=8, loc="lower right")
ax.set_title("phases counted in ninths of a radian", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "ninth.png")
