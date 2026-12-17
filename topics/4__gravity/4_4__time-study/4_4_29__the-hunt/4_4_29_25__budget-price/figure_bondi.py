"""Figure bp2: Bondi's photon cycle (Lean: BondiCycle).

Left: energy E goes up as light and arrives as r*E; it becomes mass, falls, and gains g per unit, arriving as
r*E*(1 + g). The loop returns E unchanged only when r*(1 + g) = 1 (cycle_closes_iff). Right: energy after n laps for
loops that don't close, (r(1 + g))^n (laps_eq), against the one that does. Saved as a 256-colour palette PNG (the
repo's figure rule). Run: python3 figure_bondi.py
"""
import io
import os
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


here = os.path.dirname(os.path.abspath(__file__))
fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.6))
ax.axis("off")
ax.set_xlim(0, 10)
ax.set_ylim(0, 10)
ax.add_patch(plt.Rectangle((1, 0.6), 8, 1.4, fc="#d6eaf8", ec="black"))
ax.add_patch(plt.Rectangle((1, 8.0), 8, 1.4, fc="#fdebd0", ec="black"))
ax.text(5, 1.3, "bottom cell", ha="center", va="center", fontsize=10.5)
ax.text(5, 8.7, "top cell", ha="center", va="center", fontsize=10.5)
ax.add_patch(FancyArrowPatch((3, 2.1), (3, 7.9), arrowstyle="-|>", mutation_scale=18, color="#d4ac0d", lw=2.2))
ax.add_patch(FancyArrowPatch((7, 7.9), (7, 2.1), arrowstyle="-|>", mutation_scale=18, color="#566573", lw=2.2))
ax.text(2.8, 5, "light up\nE  →  r·E", ha="right", va="center", fontsize=10.5)
ax.text(7.2, 5, "mass falls\nr·E  →  r·E·(1 + g)", ha="left", va="center", fontsize=10.5)
ax.text(5, 5, "loop closes\nonly if\nr·(1 + g) = 1", ha="center", va="center", fontsize=11,
        bbox=dict(boxstyle="round", fc="white", ec="black"))
ax.set_title("Bondi's photon cycle", fontsize=11)

g = Fraction(1, 10)
for r, col, lab in [(Fraction(1), "#c0392b", "r = 1 (no redshift): grows"),
                    (1 / (1 + g), "#4c9a2a", "r = 1/(1 + g): closes"),
                    (Fraction(4, 5), "#2e86c1", "r = 4/5: drains")]:
    vals = [float((r * (1 + g)) ** n) for n in range(11)]
    bx.plot(range(11), vals, "o-", color=col, label=lab)
bx.set_xlabel("laps of the cycle")
bx.set_ylabel("energy, starting from 1")
bx.set_title("Drop gain g = 1/10: only one light factor keeps the energy", fontsize=11)
bx.legend(fontsize=9)
fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "bp2_bondi_cycle.png"), dpi=110)
print("wrote figures/bp2_bondi_cycle.png")
