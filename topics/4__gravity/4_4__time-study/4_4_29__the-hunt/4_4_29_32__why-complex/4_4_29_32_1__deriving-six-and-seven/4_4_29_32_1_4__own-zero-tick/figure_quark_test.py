"""Round 55: the quark test. Koide's quotient for each quark family at one common scale (the Z mass, MS-bar Yukawa
couplings from Particle Data Group 2024 inputs), with the range the quoted uncertainties allow, against the cone's
two thirds; the charged leptons for comparison."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

rows = [("charged leptons", 0.666661, 0.666661, 0.666661, "#2a7a2a"),
        ("down-type d, s, b", 0.7478, 0.7461, 0.7495, "#b04040"),
        ("up-type u, c, t", 0.8876, 0.8866, 0.8887, "#b04040")]
fig, ax = plt.subplots(figsize=(10, 3.6))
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
ax.set_title("the quark test, fixed before computing: both quark families miss Koide's cone, and each other", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "quark_test.png")
