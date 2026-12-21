"""Round 61: the cross term on a curved dial. Left: the meeting of one third and two thirds drawn as a square of side
one split into the two shares; the cross term is the corner rectangle, one third by two thirds, area two ninths (the
product the operation adds). Right: that cross term read as an angle four ways: walked (two ninths of a radian, in the
leptons' band), the excess of a spherical right triangle with those legs (about half), and the turn round a curved
patch of those sides, taken both ways (both short of the band)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw={"width_ratios": [1, 1.5]})
a1.add_patch(plt.Rectangle((0, 0), 1, 1, fill=False, color="#999"))
a1.add_patch(plt.Rectangle((1 / 3, 0), 2 / 3, 1 / 3, color="#d07a10", alpha=0.6))
a1.plot([1 / 3, 1 / 3], [0, 1], color="#999", ls=":"); a1.plot([0, 1], [1 / 3, 1 / 3], color="#999", ls=":")
a1.text(1 / 6, -0.08, "1/3", ha="center"); a1.text(2 / 3, -0.08, "2/3", ha="center")
a1.text(-0.08, 1 / 6, "1/3", va="center", ha="right"); a1.text(2 / 3, 1 / 6, "cross term\n1/3 × 2/3 = 2/9", ha="center", va="center", fontsize=10)
a1.set_xlim(-0.2, 1.1); a1.set_ylim(-0.2, 1.1); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("the cross term is a product: an area", fontsize=11)

rows = [("C1 walked across part", 2 / 9, "#2a7a2a"),
        ("C2 spherical triangle's excess", 2 * math.atan(math.tan(1 / 6) * math.tan(1 / 3)), "#b04040"),
        ("C3 curved patch, 1/3 wide", (1 / 3) * math.sin(2 / 3), "#b04040"),
        ("C3 curved patch, 2/3 wide", (2 / 3) * math.sin(1 / 3), "#b04040")]
for i, (n, v, c) in enumerate(rows):
    y = len(rows) - 1 - i
    a2.barh(y, math.degrees(v), color=c, height=0.55)
    a2.text(math.degrees(v) + 0.15, y, "%.3f°" % math.degrees(v), va="center", fontsize=9)
a2.axvline(math.degrees(2 / 9), color="#555", ls="--"); a2.text(math.degrees(2 / 9) + 0.1, 3.55, "leptons' phase 12.73°", fontsize=9)
a2.set_yticks(range(len(rows))); a2.set_yticklabels([r[0] for r in reversed(rows)])
a2.set_xlim(0, 15.5); a2.set_ylim(-0.6, 4.0); a2.set_xlabel("angle (degrees)")
for sp in ("top", "right"):
    a2.spines[sp].set_visible(False)
a2.set_title("the cross term read as an angle on a curved dial", fontsize=11)
fig.suptitle("only the walked reading lands on two ninths; the curved-surface readings fall short", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "cross_term.png")
