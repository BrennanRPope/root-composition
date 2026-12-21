"""Round 56: the theory's own count of a quark family's shape. One axis, the angle of a family's square-root masses to
the diagonal. The four readings fixed before computing land at 45 degrees (R1 to R3: colour as alternatives, summed,
or as a process) and at one radian (R4: read inside a quark-antiquark pairing). The two quark families' ranges (round
55) lie between, apart from each other, so no single reading meets both."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, ax = plt.subplots(figsize=(11, 3.8))
ax.axvspan(48.06, 48.17, ymin=0.15, ymax=0.85, color="#e0a0a0", alpha=0.6)
ax.axvspan(52.18, 52.23, ymin=0.15, ymax=0.85, color="#b04040", alpha=0.6)
ax.text(48.115, 1.02, "down-type\nquarks", ha="center", fontsize=10, color="#b04040")
ax.text(52.205, 1.02, "up-type\nquarks", ha="center", fontsize=10, color="#b04040")
for x, lab, ha, dx in ((45.0, "R1, R2, R3\n(and the leptons)\n45°", "left", 0.25), (57.2958, "R4\none radian\n57.30°", "right", -0.25)):
    ax.axvline(x, color="#2a6ab0", lw=3)
    ax.text(x + dx, -0.5, lab, ha=ha, fontsize=10, color="#2a6ab0")
ax.set_xlim(43, 59); ax.set_ylim(-0.75, 1.3); ax.set_yticks([])
ax.set_xlabel("angle of a family's square-root masses to the diagonal (degrees)")
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
ax.set_title("the theory's own readings (blue) against the quarks (red): every reading misses both families", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "quark_count.png")
