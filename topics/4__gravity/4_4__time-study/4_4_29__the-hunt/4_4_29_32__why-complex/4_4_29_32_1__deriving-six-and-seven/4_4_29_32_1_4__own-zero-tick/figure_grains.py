"""Round 31: the first fraction grains. Left: turns of size 1 that are not whole, for each denominator n, two parts and four parts:
none at n = 2 (halves give only the whole turns), four parts first at n = 3, two parts first at n = 5. Middle: the
first four-part grain's turn (1 + 2i + 2j)/3 is the tetrahedron's dihedral turn: its powers (as angles on its own
plane) never repeat, like the gap of round 29. Right: Koide's form against the phase, with the six phases the first
grains supply (fixed before computing) and the observed leptons' phase."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from grains import two_part, four_part

fig, axes = plt.subplots(1, 3, figsize=(14, 4.4))

ax = axes[0]
ns = np.arange(2, 7)
ax.bar(ns - 0.18, [len(two_part(n)) for n in ns], 0.36, color="#4a7bd0", label="two parts")
ax.bar(ns + 0.18, [len(four_part(n)) for n in ns], 0.36, color="#2a7a2a", label="four parts")
ax.set_yscale("symlog"); ax.set_xlabel("denominator n"); ax.set_ylabel("turns of size 1 that are not whole")
ax.legend(fontsize=8)
ax.set_title("Thirds first for four parts, fifths for two", fontsize=10)

ax = axes[1]
t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color="#dddddd")
ang = np.arccos(1 / 3)
k = np.arange(0, 40)
ax.plot(np.cos(k * ang), np.sin(k * ang), ".", color="#2a7a2a", ms=6, label="(1+2i+2j)/3, 40 powers: all new")
ax.plot([1], [0], "o", color="#c0392b", ms=8, label="start")
ax.set_aspect("equal"); ax.axis("off"); ax.legend(fontsize=7, loc="lower center", bbox_to_anchor=(0.5, -0.12))
ax.set_title("The first four-part grain: the dihedral turn", fontsize=10)

ax = axes[2]
d = np.radians(np.linspace(0, 60, 1201))
v = np.sort((1 + np.sqrt(2) * np.cos(d[:, None] + 2 * np.pi * np.arange(3) / 3)) ** 2, axis=1)
ok = v[:, 0] > 1e-9
ax.semilogy(np.degrees(d[ok]), v[ok, 2] / v[ok, 0], color="#c0392b", label="heaviest / lightest")
ax.semilogy(np.degrees(d[ok]), v[ok, 1] / v[ok, 0], color="#4a7bd0", label="middle / lightest")
for x in (53.130, 36.870, 49.471, 48.190, 21.058, 23.621):
    ax.axvline(x, color="#888888", ls=":")
ax.axvline(12.733, color="#2a7a2a", ls="--", label="observed leptons, 12.73°")
ax.axhline(3477.2, color="#c0392b", lw=0.6, alpha=0.5); ax.axhline(206.77, color="#4a7bd0", lw=0.6, alpha=0.5)
ax.set_xlabel("phase delta (degrees); dotted: the first grains' phases"); ax.set_ylabel("mass ratio")
ax.legend(fontsize=7, loc="upper right")
ax.set_title("The grains' phases miss the leptons", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "first_grains.png")
