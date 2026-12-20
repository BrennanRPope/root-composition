"""Round 34: the hop between generations as a meeting. Left: the three generations as a ring of cells; each stays with
weight 2 and hops to each neighbour with weight 1 and the handedness phase phi (the theory's meeting with neighbours at
strength 1). Middle: Koide's quotient Q against the phase, reading the ring's levels as square roots of masses: flat
at 1/2 for every phase (stay 2, hop 1), against the observed 2/3, which needs a hop of size root 2 (dashed: stay 2,
hop 1 + i). Right: reading the rest rates under the tick as masses: the heaviest is at most 3 times the middle at any
phase, against the tau's 16.8 times the muon."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from generation_ring import ring, koide_q, fold, OBS, PHASES

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
ax.set_aspect("equal"); ax.axis("off")
cols = ["#4a7bd0", "#2a7a2a", "#d08a2a"]
pos = [np.array([np.cos(t), np.sin(t)]) * 1.2 for t in np.pi / 2 + np.arange(3) * 2 * np.pi / 3]
for s, p in enumerate(pos):
    ax.add_patch(plt.Circle(p, 0.42, color=cols[s], alpha=0.3))
    ax.text(*p, "gen %d\nstay 2" % (s + 1), ha="center", va="center", fontsize=9)
for s in range(3):
    a, b = pos[s], pos[(s + 1) % 3]
    ax.annotate("", xy=a + (b - a) * 0.75, xytext=a + (b - a) * 0.25,
                arrowprops=dict(arrowstyle="<->", lw=1.4, color="#555"))
    m = (a + b) / 2 * 1.35
    ax.text(*m, "hop 1, turned by ±φ", ha="center", va="center", fontsize=8)
ax.set_xlim(-2.2, 2.2); ax.set_ylim(-1.8, 2.0)
ax.set_title("Generations as a ring, pulled by a meeting\nwith both neighbours at strength 1", fontsize=10)

ax = axes[1]
ph = np.linspace(0, 120, 241)
qa = [koide_q(sorted(np.linalg.eigvalsh(ring(p)))) for p in ph]
qk = [koide_q(sorted(np.linalg.eigvalsh(ring(p, hop=math.sqrt(2))))) for p in ph]
ax.plot(ph, qa, color="#c0392b", lw=2, label="meeting: stay 2, hop 1")
ax.plot(ph, qk, color="#2a7a2a", lw=1.2, ls="--", label="stay 2, hop of size √2 (e.g. 1 + i)")
ax.axhline(koide_q([math.sqrt(m) for m in OBS]), color="k", lw=0.8, ls=":", label="observed leptons, 2/3")
ax.set_ylim(0.3, 0.8); ax.set_xlabel("handedness phase φ (degrees)"); ax.set_ylabel("Koide's quotient Q")
ax.legend(fontsize=8, loc="upper right")
ax.set_title("Levels as square roots of masses:\nthe meeting fixes Q = 1/2 at every phase", fontsize=10)

ax = axes[2]
ph = np.linspace(0.5, 60, 240)
ratio = [max(fold(p + 120), fold(p + 240)) / min(fold(p + 120), fold(p + 240)) for p in ph]
ax.plot(ph, ratio, color="#c0392b", lw=2, label="heaviest / middle, ring's rest rates")
ax.axhline(OBS[2] / OBS[1], color="k", lw=0.8, ls=":", label="tau / muon, 16.8")
for p in PHASES:
    if 0 < p <= 60:
        r = max(fold(p + 120), fold(p + 240)) / min(fold(p + 120), fold(p + 240))
        ax.plot(p, r, "o", color="#555", ms=4)
ax.set_ylim(0, 19); ax.set_xlabel("handedness phase φ (degrees)"); ax.legend(fontsize=8)
ax.set_title("Rest rates as masses: the heaviest\nstays within 3 times the middle", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "generation_ring.png")
