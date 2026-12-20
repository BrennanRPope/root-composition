"""Round 29: the gap around an edge. Left: five regular tetrahedra around an edge seen end on, each a wedge of
arccos(1/3) = 70.53 degrees, leaving a gap of 7.36 degrees. Middle: n tetrahedra's total angle, distance to the
nearest whole half turn, for n up to 60: it never reaches zero. Right: Koide's form's heaviest and middle masses over
the lightest against the phase delta, with the phases the gap supplies (theta, theta/2, theta/3, 2 theta) and the
observed leptons' phase."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
DI = np.degrees(np.arccos(1 / 3)); TH = 360 - 5 * DI

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
for k in range(5):
    a = np.radians(np.linspace(k * DI, (k + 1) * DI, 50))
    ax.fill(np.r_[0, np.cos(a)], np.r_[0, np.sin(a)], color=["#2a7a2a", "#4a7bd0"][k % 2], alpha=0.5, ec="white")
a = np.radians(np.linspace(5 * DI, 360, 20))
ax.fill(np.r_[0, np.cos(a)], np.r_[0, np.sin(a)], color="#c0392b")
ax.text(1.05, -0.06, f"gap {TH:.2f}°", color="#c0392b", fontsize=9)
ax.set_aspect("equal"); ax.axis("off"); ax.set_xlim(-1.2, 1.6)
ax.set_title("Five tetrahedra around an edge", fontsize=10)

ax = axes[1]
n = np.arange(1, 61)
dist = np.abs(((n * DI + 90) % 180) - 90)
ax.bar(n, dist, color="#4a7bd0")
ax.set_xlabel("number of tetrahedra around the edge"); ax.set_ylabel("degrees from a whole half turn")
ax.set_title("It never closes (proved for every number)", fontsize=10)

ax = axes[2]
d = np.radians(np.linspace(0, 30, 1501))
v = np.sort((1 + np.sqrt(2) * np.cos(d[:, None] + 2 * np.pi * np.arange(3) / 3)) ** 2, axis=1)
ok = v[:, 0] > 1e-9
ax.semilogy(np.degrees(d[ok]), v[ok, 2] / v[ok, 0], color="#c0392b", label="heaviest / lightest")
ax.semilogy(np.degrees(d[ok]), v[ok, 1] / v[ok, 0], color="#4a7bd0", label="middle / lightest")
for x, lab in ((TH, "θ"), (TH / 2, "θ/2"), (TH / 3, "θ/3"), (2 * TH, "2θ")):
    ax.axvline(x, color="#888888", ls=":"); ax.text(x, 3e5, lab, fontsize=8, ha="center")
ax.axvline(12.733, color="#2a7a2a", ls="--", label="observed leptons, 12.73°")
ax.axhline(3477.2, color="#c0392b", lw=0.6, alpha=0.5); ax.axhline(206.77, color="#4a7bd0", lw=0.6, alpha=0.5)
ax.set_xlabel("phase delta (degrees)"); ax.set_ylabel("mass ratio")
ax.legend(fontsize=7, loc="center left")
ax.set_title("Phases from the gap miss the leptons", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "edge_gap.png")
