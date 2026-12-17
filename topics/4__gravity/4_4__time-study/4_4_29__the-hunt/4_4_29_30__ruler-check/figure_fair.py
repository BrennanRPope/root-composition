"""Figure rc3: the one fair, conserved field equation, and gamma = 1 (Lean: FairFieldEquation).

Left: the general two-derivative field equation has five coefficients a, b, c, d, e. Fairness to sliding points ties
three of them (b = -a, c = a, e = -d: fair_iff); keeping energy and momentum ties one more (d = -a: conserved_iff);
one overall scale is left, the linearised Einstein equation. Right: for a still mass, every solution stretches space
across the wave exactly as much as it slows clocks (gamma_one), shown on the witness solution (gamma_one_witness).
Saved as a 256-colour palette PNG (the repo's figure rule). Run: python3 figure_fair.py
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
fig, (ax, bx) = plt.subplots(1, 2, figsize=(11.5, 4.6), gridspec_kw={"width_ratios": [1.5, 1]})
ax.axis("off")
ax.set_xlim(0, 10.6)
ax.set_ylim(0, 4.2)
rows = [("any two-derivative equation", ["a", "b", "c", "d", "e"], [], 3.6),
        ("fair to sliding points", ["a", "−a", "a", "d", "−d"], [1, 2, 4], 2.4),
        ("and keeps energy and momentum", ["a", "−a", "a", "−a", "a"], [1, 2, 3, 4], 1.2)]
for label, coeffs, tied, y in rows:
    ax.text(0.0, y, label, fontsize=10.5, va="center")
    for i, c in enumerate(coeffs):
        x = 4.6 + 0.95 * i
        fc = "#d9d9d9" if i in tied else "#7fb3d5"
        ax.add_patch(plt.Rectangle((x - 0.4, y - 0.35), 0.8, 0.7, fc=fc, ec="black"))
        ax.text(x, y, c, ha="center", va="center", fontsize=12)
    free = len(coeffs) - len(tied)
    ax.text(10.5, y, f"{free} free", ha="right", va="center", fontsize=10)
ax.text(5.0, 0.3, "one scale left: the linearised Einstein equation", ha="center", fontsize=10.5, style="italic")
ax.set_title("Two plain rules pick the field equation", fontsize=11)

bx.bar([0, 1, 2], [1, 1, 1], color=["#c0392b", "#4c9a2a", "#4c9a2a"], width=0.6)
bx.set_xticks([0, 1, 2], ["clock slows\nh₀₀", "ruler across\nthe wave, h₂₂", "ruler across\nthe wave, h₃₃"])
bx.set_ylim(0, 1.4)
bx.set_yticks([0, 1])
bx.text(1, 1.18, "equal: γ = 1, for every still source", ha="center", fontsize=10)
bx.set_title("A still mass: the solution in the Lean witness", fontsize=11)
fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "rc3_fair_equation.png"), dpi=110)
print("wrote figures/rc3_fair_equation.png")
