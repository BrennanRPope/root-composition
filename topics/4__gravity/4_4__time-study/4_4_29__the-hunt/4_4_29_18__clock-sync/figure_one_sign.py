"""Figure cs-one-sign: why every mass slows its clock the same way (Lean: OneSignMass).

Energy against the number of particle-antiparticle pairs added, all with the same kept counts: pairs of positive rest
energy climb from a floor (a cheapest state exists), pairs of zero cost stay level, pairs of negative rest energy fall
with no floor (negative_pair_runs_away), so no cheapest state exists (pair_energy_nonneg). Saved as a 256-colour
palette PNG (the repo's figure rule). Run: python3 figure_one_sign.py
"""
import io
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


here = os.path.dirname(os.path.abspath(__file__))
fig, ax = plt.subplots(figsize=(7.5, 4.6))
n = list(range(11))
for m, col, lab in [(1, "#4c9a2a", "mass +1 per kind: a floor, the cheapest state"),
                    (0, "#7f8c8d", "mass 0 (light): level"),
                    (-1, "#c0392b", "mass −1 per kind: no floor, decays forever")]:
    ax.plot(n, [2 * m * k for k in n], "o-", color=col, label=lab)
ax.axhline(0, color="black", lw=0.8)
ax.set_xlabel("particle–antiparticle pairs added (kept counts unchanged)")
ax.set_ylabel("energy, in units of one kind's rest energy")
ax.set_title("Only a nonnegative mass leaves a cheapest state", fontsize=11)
ax.legend(fontsize=9, loc="lower left")
fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "cs_one_sign.png"), dpi=110)
print("wrote figures/cs_one_sign.png")
