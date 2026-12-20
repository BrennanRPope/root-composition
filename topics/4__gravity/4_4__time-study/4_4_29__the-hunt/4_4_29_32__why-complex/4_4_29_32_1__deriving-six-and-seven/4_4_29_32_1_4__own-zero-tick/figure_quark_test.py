"""Round 55: the quark test. Koide's quotient for each family at one common scale (the Z mass, one published table),
with the range the quoted uncertainties allow, against the cone's 2/3; the charged leptons for comparison; and the
same quark families at the top mass, which land where they did at the Z mass (the test does not depend on the scale)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

rows = [("charged leptons", 0.666661, 0.666661, 0.666661, "#2a7a2a"),
        ("down-type d, s, b (at the Z mass)", 0.7456, 0.7158, 0.7805, "#b04040"),
        ("down-type at the top mass", 0.7461, None, None, "#e0a0a0"),
        ("up-type u, c, t (at the Z mass)", 0.8886, 0.8807, 0.8969, "#b04040"),
        ("up-type at the top mass", 0.8883, None, None, "#e0a0a0")]
fig, ax = plt.subplots(figsize=(10, 4.6))
for i, (name, q, lo, hi, col) in enumerate(rows):
    y = len(rows) - 1 - i
    if lo is not None and hi > lo:
        ax.plot([lo, hi], [y, y], color=col, lw=6, alpha=0.35, solid_capstyle="butt")
    ax.plot(q, y, "o", color=col, ms=10)
    ax.text(q + 0.006, y + 0.22, "%.4f" % q, fontsize=9, color=col)
ax.axvline(2 / 3, color="#555", ls="--"); ax.text(2 / 3 + 0.003, -0.75, "the cone: 2/3", fontsize=9)
ax.set_yticks(range(len(rows))); ax.set_yticklabels([r[0] for r in reversed(rows)])
ax.set_xlim(0.64, 0.92); ax.set_ylim(-0.9, len(rows) - 0.4)
ax.set_xlabel("Koide's quotient Q (shaded: the range the quoted uncertainties allow)")
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
ax.set_title("the quark test, fixed before computing: both quark families miss the cone, at either scale", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "quark_test.png")
