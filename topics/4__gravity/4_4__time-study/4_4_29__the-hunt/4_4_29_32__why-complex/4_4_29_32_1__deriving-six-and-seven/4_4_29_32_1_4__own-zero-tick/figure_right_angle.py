"""Round 35: the right angle. Left: two tetrahedral turns about different axes, taken in both orders: the two routes
always meet at a right angle, so their sum has size root 2 (a turn with itself gives 2). Middle: hop size squared from
"both orders added": over all whole turns it is 0, 2 or 4; for the tetrahedron's turns it is 4 on one axis and always
2 on different axes. Right: the resulting three-generation masses as square roots on Koide's circle of radius root 2:
the tetrahedral table sits at 15 degrees (lightest exactly massless), the leptons at 12.73 degrees."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import math
from collections import Counter

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
from right_angle import UNITS, THIRDS, both, size2, same_axis

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
ax.set_aspect("equal")
ax.annotate("", xy=(1, 0), xytext=(0, 0), arrowprops=dict(arrowstyle="->", lw=2, color="#4a7bd0"))
ax.annotate("", xy=(0, 1), xytext=(0, 0), arrowprops=dict(arrowstyle="->", lw=2, color="#2a7a2a"))
ax.annotate("", xy=(1, 1), xytext=(0, 0), arrowprops=dict(arrowstyle="->", lw=2.4, color="#c0392b"))
ax.plot([1, 1, 0], [0, 1, 1], color="#999", ls=":")
ax.add_patch(plt.Rectangle((0, 0), 0.12, 0.12, fill=False, color="#555"))
ax.text(1.02, -0.1, "a then b̄", color="#4a7bd0", fontsize=9)
ax.text(-0.35, 1.05, "b̄ then a", color="#2a7a2a", fontsize=9)
ax.text(0.62, 0.82, "hop, size √2", color="#c0392b", fontsize=10, weight="bold")
ax.set_xlim(-0.5, 1.6); ax.set_ylim(-0.3, 1.4); ax.axis("off")
ax.set_title("Two tetrahedral turns, both orders:\nthe routes meet at a right angle", fontsize=10)

ax = axes[1]
call = Counter(size2(both(a, b)) for a in UNITS for b in UNITS)
csame = Counter(size2(both(a, b)) for a in THIRDS for b in THIRDS if same_axis(a, b))
cdiff = Counter(size2(both(a, b)) for a in THIRDS for b in THIRDS if not same_axis(a, b))
xs = np.array([0, 2, 4])
ax.bar(xs - 0.5, [call[x] / sum(call.values()) for x in xs], 0.5, color="#888", label="all 24 whole turns")
ax.bar(xs, [csame[x] / sum(csame.values()) for x in xs], 0.5, color="#4a7bd0", label="tetrahedral, same axis")
ax.bar(xs + 0.5, [cdiff[x] / sum(cdiff.values()) for x in xs], 0.5, color="#c0392b", label="tetrahedral, different axes")
ax.set_xticks(xs); ax.set_xlabel("hop size² (stay is 2; Koide needs 2)"); ax.set_ylabel("share of pairs")
ax.legend(fontsize=8)
ax.set_title("Different tetrahedral axes always give 2", fontsize=10)

ax = axes[2]
th = np.linspace(0, 2 * np.pi, 200)
r = math.sqrt(2)
ax.plot(1 + r * np.cos(th), r * np.sin(th), color="#bbb")
for d, col, lab in ((15, "#c0392b", "tetrahedral table, 15°: masses 0 : 1 : 13.9"),
                    (12.733, "k", "leptons, 12.73°: masses 1 : 207 : 3477")):
    k = np.arange(3)
    ax.scatter(1 + r * np.cos(np.radians(d) + 2 * np.pi * k / 3), r * np.sin(np.radians(d) + 2 * np.pi * k / 3),
               color=col, s=30 if col == "k" else 50, zorder=3, marker="o" if col == "k" else "x", label=lab)
ax.axvline(0, color="k", lw=0.5); ax.plot(1, 0, "k+")
ax.set_aspect("equal"); ax.set_ylim(-1.6, 2.3); ax.legend(fontsize=8, loc="upper center")
ax.set_xlabel("square root of mass, over the mean (horizontal reading)")
ax.set_title("Koide's 2/3 holds; the phase is 15°, not 12.73°", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "right_angle.png")
