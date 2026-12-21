"""Round 58: the charges in the quark mass count. A family's shape t (moving over staying, squared; 1 on the cone)
against its derived charge: the leptons at charge -1 and t = 1, the down-type quarks' range at -1/3, the up-type
quarks' range at +2/3. The four rules fixed before comparing are drawn as markers; none lands in both ranges. A
straight line through the leptons with a chosen slope (grey) would pass, and is shown as what the theory would have
to derive, not as a result."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, ax = plt.subplots(figsize=(10, 6))
q = np.linspace(-1.1, 0.8, 50)
ax.fill_between(q, 1 + 0.3852 * (q + 1), 1 + 0.4146 * (q + 1), color="#ccc", alpha=0.6)
ax.text(-0.95, 1.62, "a straight line with a chosen slope\n(0.385 to 0.415) would fit: not counted,\nthe theory would have to give it", fontsize=9, color="#666")
ax.plot([-1], [1], "o", color="#2a7a2a", ms=11); ax.text(-0.98, 0.93, "leptons, t = 1", fontsize=10, color="#2a7a2a")
for x, lo, hi, name in ((-1 / 3, 1.147, 1.341, "down-type quarks"), (2 / 3, 1.642, 1.691, "up-type quarks")):
    ax.plot([x, x], [lo, hi], color="#b04040", lw=9, alpha=0.5, solid_capstyle="butt")
    ax.text(x + 0.04, (lo + hi) / 2, name, fontsize=10, color="#b04040", va="center")
marks = {"S1": ("s", [(-1 / 3, 11 / 9), (2 / 3, 11 / 9)]), "S2": ("^", [(-1 / 3, 3.0), (2 / 3, 1.5)]),
         "S3": ("D", [(-1 / 3, 5 / 3), (2 / 3, 4 / 3)]), "S4": ("v", [(-1 / 3, 11 / 9), (2 / 3, 14 / 9)])}
offs = {"S1": -0.06, "S2": -0.02, "S3": 0.02, "S4": 0.06}
for name, (m, pts) in marks.items():
    xs = [p[0] + offs[name] for p in pts]; ys = [min(p[1], 2.05) for p in pts]
    ax.plot(xs, ys, m, color="#2a6ab0", ms=8, ls="none", label=name)
ax.annotate("S2 at 3.0", xy=(-1 / 3 - 0.02, 2.05), xytext=(-0.62, 2.02), fontsize=9, color="#2a6ab0",
            arrowprops=dict(arrowstyle="->", color="#2a6ab0"))
ax.set_xlabel("derived charge q (round 57)"); ax.set_ylabel("family shape t = (moving / staying)²")
ax.set_xticks([-1, -1 / 3, 2 / 3]); ax.set_xticklabels(["−1", "−1/3", "+2/3"])
ax.set_xlim(-1.15, 1.05); ax.set_ylim(0.85, 2.12)
ax.legend(loc="lower right", fontsize=9, title="rules fixed before comparing", title_fontsize=9, frameon=False)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
ax.set_title("the charges read into the quark count: none of the four rules lands in both quark ranges", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "charge_count.png")
