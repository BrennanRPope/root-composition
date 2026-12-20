"""Round 28: turning between cells. Left: a turn at every hop (each arrow turns the value by g) leaves every cell turned
by the same g^t after t ticks: a common turn, so the three members of a triplet stay equal. Middle: the phases of the
whole turns on a triplet, on the unit circle: none (1, 1, 1), a half turn (1, -1, -1) and a third of a turn
(1, w, w-bar); a phase and its mirror give the same rest rate, so at most two rest rates. Right: Koide's form
sqrt(m_k) ~ 1 + sqrt(2) cos(delta + 2 pi k / 3): heaviest and middle mass over the lightest against delta, with the
phases whole turns allow (dotted) and the phase that fits the observed leptons (dashed)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
for t in range(4):
    for n in range(6):
        ax.add_patch(plt.Rectangle((n, -t - 0.4), 0.9, 0.8, fill=False, ec="#888888"))
        ax.text(n + 0.45, -t, f"g$^{t}$" if t else "1", ha="center", va="center", fontsize=9, color="#2a7a2a")
    if t < 3:
        for n in range(5):
            ax.annotate("", xy=(n + 1.3, -t - 1 + 0.25), xytext=(n + 0.6, -t - 0.3),
                        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.8))
ax.set_xlim(-0.3, 6.2); ax.set_ylim(-3.7, 0.7); ax.axis("off")
ax.text(3, 0.6, "tick 0 to 3, each hop turns by g", ha="center", fontsize=9)
ax.set_title("A turn per hop: the same turn for every cell", fontsize=10)

ax = axes[1]
t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color="#cccccc")
for ang, col, lab, dy in [([0, 0, 0], "#888888", "none", 0.0), ([0, 180, 180], "#4a7bd0", "half turn", 0.0),
                          ([0, 120, 240], "#c0392b", "third of a turn", 0.0)]:
    a = np.radians(ang)
    ax.plot(np.cos(a), np.sin(a), "o", ms=10 if col == "#888888" else 7, color=col, label=lab, alpha=0.8)
ax.set_aspect("equal"); ax.set_xlim(-1.4, 1.4); ax.set_ylim(-1.4, 1.4); ax.axis("off")
ax.legend(fontsize=8, loc="lower center", ncol=3)
ax.set_title("A triplet's phases: a value and its mirror pair", fontsize=10)

ax = axes[2]
d = np.radians(np.linspace(0, 120, 1201))
v = np.sort((1 + np.sqrt(2) * np.cos(d[:, None] + 2 * np.pi * np.arange(3) / 3)) ** 2, axis=1)
ok = v[:, 0] > 1e-9
ax.semilogy(np.degrees(d[ok]), v[ok, 2] / v[ok, 0], color="#c0392b", label="heaviest / lightest")
ax.semilogy(np.degrees(d[ok]), v[ok, 1] / v[ok, 0], color="#4a7bd0", label="middle / lightest")
for x in (0, 30, 60, 90, 120):
    ax.axvline(x, color="#888888", ls=":")
ax.axvline(107.267, color="#2a7a2a", ls="--", label="fits the leptons, 107.27°")
ax.axhline(3477.2, color="#c0392b", lw=0.6, alpha=0.5); ax.axhline(206.77, color="#4a7bd0", lw=0.6, alpha=0.5)
ax.set_xlabel("phase delta (degrees); dotted: whole-turn phases"); ax.set_ylabel("mass ratio")
ax.legend(fontsize=7, loc="upper left")
ax.set_title("Koide's form: whole-turn phases miss the leptons", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "turn_between.png")
