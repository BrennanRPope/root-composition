"""Round 42: harmonics. Left: the angles near the leptons' Koide phase: the measured band (tau mass error), 2/9 of a
radian inside it, and the nearest harmonics of the theory's own angles (multiples p/q with p, q up to 9 and
differences), none closer than 0.12 degrees. Right: all 370 harmonics tried between 0 and 60 degrees, with the band
too thin to see at this scale; by chance about 0.004 of them would land in it."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import itertools, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from harmonics import BASE, delta, MTAU, DTAU

lo, mid, hi = sorted(delta(MTAU + s * DTAU) for s in (-1, 0, 1))
vals = set()
for a in BASE.values():
    for p in range(1, 10):
        for q in range(1, 10):
            vals.add(round(a * p / q, 9))
for a, b in itertools.combinations(BASE.values(), 2):
    vals.add(round(abs(a - b), 9))
vals = sorted(vals)

fig, axes = plt.subplots(1, 2, figsize=(13, 4.4))
ax = axes[0]
ax.axvspan(lo, hi, color="#2a7a2a", alpha=0.4, label="leptons' phase band (0.001° wide, under the black line)")
ax.axvline(math.degrees(2 / 9), color="k", lw=1.5, label="2/9 of a radian")
near = [v for v in vals if 12.3 < v < 13.2]
for v in near:
    ax.axvline(v, color="#c0392b", lw=1.2)
ax.plot([], [], color="#c0392b", label="harmonics of the theory's angles")
ax.set_xlim(12.3, 13.2); ax.set_yticks([]); ax.set_xlabel("degrees")
ax.legend(fontsize=8, loc="upper left")
ax.set_title("Near 12.73°: 2/9 rad sits in the band;\nno harmonic of the theory's angles comes within 0.12°", fontsize=10)

ax = axes[1]
ax.hist([v for v in vals if v < 60], bins=120, color="#888")
ax.axvline(mid, color="#2a7a2a", lw=1.5, label="leptons' phase (band too thin to see)")
ax.set_xlabel("degrees"); ax.set_ylabel("harmonics tried")
ax.legend(fontsize=8)
ax.set_title("370 harmonics tried; by chance about 0.004\nwould land in the band", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "harmonics.png")
