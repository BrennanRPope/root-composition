"""Round 43: a phase along the time helix. Left: one helix step of value m turns by arg m and climbs by ln|m| (page
4.4.20's polar view); the leptons' phase, 2/9 of a radian, drawn as a turn. Middle: near 2/9 of a radian, the nearest
helix steps of whole-number cells (turns arg(a + bi), arg(a + bw), climbs ln(p/q), with a, b, p, q up to 9): the
nearest, ln(5/4), is 0.05 degrees off, and the band is 0.001 degrees wide. Right: all 14308 values tried with
whole-number rates, between 0 and a quarter turn; by chance about 0.09 would land in the band, and none does."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import math, cmath

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig = plt.figure(figsize=(15, 4.6))
ax = fig.add_subplot(1, 3, 1, projection="3d")
t = np.linspace(0, 4 * np.pi, 400)
ax.plot(np.cos(t), np.sin(t), 0.12 * t, color="#888")
ts = np.arange(0, 4 * np.pi, 2 / 9 * 6)  # every sixth step of 2/9 rad, as an illustration
ax.scatter(np.cos(ts), np.sin(ts), 0.12 * ts, color="#c0392b", s=12)
ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
ax.set_zlabel("climb, ln|m|"); ax.set_xlabel("turn, arg m")
ax.set_title("Each helix step turns by arg m and climbs by\nln|m| (dots: every sixth step of 2/9 rad)", fontsize=10)

w = complex(-0.5, math.sqrt(3) / 2)
steps = {}
for a in range(-9, 10):
    for b in range(-9, 10):
        for z in (complex(a, b), a + b * w):
            if abs(z) > 0 and abs(z.imag) > 1e-12:
                steps[round(abs(math.atan2(z.imag, z.real)), 12)] = "turn"
for p in range(1, 10):
    for q in range(1, 10):
        if p != q:
            steps[round(abs(math.log(p / q)), 12)] = "climb"
ax = fig.add_subplot(1, 3, 2)
for v, kind in steps.items():
    if 0.20 < v < 0.245:
        ax.axvline(math.degrees(v), color="#4a7bd0" if kind == "turn" else "#d08a2a", lw=1.2)
ax.axvline(math.degrees(2 / 9), color="k", lw=1.8)
ax.plot([], [], color="#4a7bd0", label="turns of whole-number cells")
ax.plot([], [], color="#d08a2a", label="climbs ln(p/q)")
ax.plot([], [], color="k", label="2/9 rad (leptons' band under it)")
ax.set_xlim(math.degrees(0.20), math.degrees(0.245)); ax.set_yticks([]); ax.set_xlabel("degrees")
ax.legend(fontsize=8, loc="upper left")
ax.set_title("Nearest helix steps: ln(5/4) is 0.05° off", fontsize=10)

ax = fig.add_subplot(1, 3, 3)
vals = set()
for v in steps:
    for n in range(1, 10):
        for d in range(1, 10):
            x = v * n / d
            if x < math.pi / 2:
                vals.add(round(x, 12))
ax.hist([math.degrees(v) for v in vals], bins=180, color="#888")
ax.axvline(math.degrees(2 / 9), color="#2a7a2a", lw=1.5, label="leptons' phase")
ax.set_xlabel("degrees"); ax.set_ylabel("values tried"); ax.legend(fontsize=8)
ax.set_title("14308 values with whole-number rates;\nabout 0.09 expected in the band, none there", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "helix_phase.png")
