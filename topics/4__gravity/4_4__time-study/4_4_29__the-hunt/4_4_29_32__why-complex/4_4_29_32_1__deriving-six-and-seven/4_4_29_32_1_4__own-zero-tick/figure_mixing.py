"""Round 60: quark mixing as the up and down twist. The sine of each reading fixed before comparing (M1 to M3; M4 is
far off the scale) against the measured sin of the Cabibbo angle and its two-uncertainty band; the tangent of two
ninths of a radian, found by looking and not counted, in grey."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

VUS, ERR = 0.22431, 0.00085
rows = [("M1 walked, two ninths of a radian", math.sin(2 / 9), "#b04040"),
        ("M2 one straight step", math.sin(math.atan(2 / 9)), "#b04040"),
        ("M3 tip height, sine two ninths", 2 / 9, "#b04040"),
        ("tangent of two ninths of a radian\n(found by looking, not counted)", math.tan(2 / 9), "#999")]
fig, ax = plt.subplots(figsize=(10, 4.2))
ax.axvspan(VUS - 2 * ERR, VUS + 2 * ERR, color="#2a7a2a", alpha=0.2)
ax.axvline(VUS, color="#2a7a2a", lw=2); ax.text(VUS + 0.0002, 3.55, "measured sin θ_C\n(two-uncertainty band)", fontsize=9, color="#2a7a2a")
for i, (name, v, c) in enumerate(rows):
    y = len(rows) - 1 - i
    ax.plot(v, y, "o", color=c, ms=10); ax.text(v + 0.0003, y - 0.3, "%.4f" % v, fontsize=9, color=c)
ax.set_yticks(range(len(rows))); ax.set_yticklabels([r[0] for r in reversed(rows)])
ax.set_xlim(0.215, 0.229); ax.set_ylim(-0.7, 4.3)
ax.set_xlabel("sine of the mixing angle (M4, the hands' relative turn, gives 0 or 0.84: off the scale)")
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
ax.set_title("the up and down twist against the Cabibbo angle: the readings fixed in advance all miss", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "mixing.png")
