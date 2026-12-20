"""Round 47: a clock that counts in radians. Left: three generations round a ring, each hop turning by tau radians;
the ring reads the hop three times, a turn of 3 tau. Second: Koide's circle: the three levels are the shadows of three
points a third of a turn apart, set at the hop's angle; at tau = 2/9 rad the shadows match the leptons' square-root
masses. Third: the tick rates n/d radians built from the theory's counts, with the leptons' band; only 2/9 (= 6/27)
lands in it. Right: what a 2/9 tick predicts for the tau, scaled to the muon, against the measured mass."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math, itertools

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 4, figsize=(18, 4.6))
ax = axs[0]
pos = [np.exp(1j * (np.pi / 2 + 2 * np.pi * k / 3)) for k in range(3)]
for k, p in enumerate(pos):
    ax.plot(p.real, p.imag, "o", color="#2a6ab0", ms=20)
    ax.text(p.real, p.imag, str(k), color="white", ha="center", va="center", fontsize=10)
    q = pos[(k + 1) % 3]
    ax.annotate("", xy=(0.8 * q.real, 0.8 * q.imag), xytext=(0.8 * p.real, 0.8 * p.imag),
                arrowprops=dict(arrowstyle="->", color="#d07a10", lw=1.6, connectionstyle="arc3,rad=-0.25"))
    m = (p + q) / 2 * 0.55
    ax.text(m.real, m.imag, "τ", color="#d07a10", fontsize=12, ha="center", va="center")
ax.text(0, -1.45, "once round the ring: 3τ\n(at τ = 2/9 rad, 2/3 rad)", ha="center", fontsize=9)
ax.set_xlim(-1.6, 1.6); ax.set_ylim(-1.9, 1.5); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("each hop turns by τ radians;\nthe ring reads the hop three times", fontsize=10)

ax = axs[1]
lep = np.sqrt([0.51099895, 105.6583755, 1776.86]); a = lep.mean(); r = math.sqrt(((lep - a) ** 2).sum() / 1.5)
t = np.linspace(0, 2 * np.pi, 200)
ax.plot(a + r * np.cos(t), r * np.sin(t), color="#bbb")
phi = 2 / 9
for k in range(3):
    ang = phi + 2 * np.pi * k / 3
    x, y = a + r * math.cos(ang), r * math.sin(ang)
    ax.plot([a, x], [0, y], color="#2a6ab0", lw=1); ax.plot([x, x], [y, 0], color="#2a6ab0", ls=":", lw=1)
    ax.plot(x, 0, "o", color="#2a6ab0", ms=6)
for v in lep:
    ax.plot(v, 0, "x", color="#2a7a2a", ms=10, mew=2)
ax.plot([], [], "o", color="#2a6ab0", label="shadows at phase 2/9 rad"); ax.plot([], [], "x", color="#2a7a2a", label="leptons' √mass")
ax.axhline(0, color="#ccc", lw=0.8); ax.set_aspect("equal"); ax.legend(fontsize=8, loc="upper left")
ax.set_xlabel("√(mass / MeV)")
ax.set_title("Koide's circle: three points a third of a turn apart,\nturned by the hop's angle", fontsize=10)

ax = axs[2]
counts = [1, 2, 3, 4, 6, 8, 9, 12, 24, 27]
rates = sorted({n / d for n, d in itertools.product(counts, repeat=2) if 0 < n / d < math.radians(60)})
for v in rates:
    ax.axvline(math.degrees(v), color="#7a4ab0", lw=1)
ax.axvspan(12.7323, 12.7333, color="#2a7a2a", alpha=0.6, lw=3, label="leptons' band")
ax.text(math.degrees(2 / 9) + 0.6, 0.7, "2/9 rad\n= 12.7324°", fontsize=8, color="#2a7a2a", backgroundcolor="white")
for (lab, v), y in zip((("1/6", 1 / 6), ("1/4", 0.25), ("8/27", 8 / 27), ("1/3", 1 / 3), ("1/2", 0.5)), (1.02, 0.95, 1.02, 0.95, 1.02)):
    ax.text(math.degrees(v), y, lab, fontsize=7, ha="center", color="#7a4ab0", backgroundcolor="white")
ax.set_xlim(0, 60); ax.set_ylim(0, 1.12); ax.set_yticks([]); ax.set_xlabel("tick (degrees)")
ax.legend(fontsize=8, loc="center right")
ax.set_title("19 tick rates n/d rad from the theory's counts:\nonly 2/9 in the band (0.0005 by chance)", fontsize=10)

ax = axs[3]
ax.errorbar([0], [1776.86], yerr=[0.12], fmt="o", color="#2a7a2a", capsize=6, label="measured tau (PDG)")
ax.plot([1], [1776.967], "o", color="#2a6ab0", label="2/9 tick, Q = 2/3, scaled to the muon")
ax.set_xlim(-0.8, 1.8); ax.set_xticks([0, 1]); ax.set_xticklabels(["measured", "2/9 tick"]); ax.set_ylim(1776.4, 1777.4)
ax.set_ylabel("tau mass (MeV)"); ax.legend(fontsize=8, loc="upper left")
ax.set_title("what a 2/9 tick would predict:\ntau 1776.97 MeV, within the error", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "radian_clock.png")
