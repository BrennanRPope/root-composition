"""Figure rc4: energy kept, derived from reciprocity (Lean: FairFieldEquation, Dec 17, 2026).

Left: the five coefficients again. Fairness ties three (fair_iff); reciprocity, the equation being the slope of one
sync cost, ties c = e (reciprocal_iff); together they leave one scale (fair_reciprocal_iff), and keeping energy and
momentum then follows for every source (source_kept) instead of being put in. Right, the miss: axiom 7c's route.
A fair equation sends a slide and the empty table to the same answer (fair_forgets_slides), so the equation itself
can't keep every difference. Saved as a 256-colour palette PNG (the repo's figure rule). Run: python3 figure_kept.py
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
fig, (ax, bx) = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw={"width_ratios": [1.6, 1]})
ax.axis("off")
ax.set_xlim(0, 11)
ax.set_ylim(0, 5)
rows = [("any two-derivative equation", ["a", "b", "c", "d", "e"], [], 4.3),
        ("fair to sliding points", ["a", "−a", "a", "d", "−d"], [1, 2, 4], 3.1),
        ("and reciprocal (c = e)", ["a", "−a", "a", "−a", "a"], [1, 2, 3, 4], 1.9)]
for label, coeffs, tied, y in rows:
    ax.text(0.0, y, label, fontsize=10.5, va="center")
    for i, c in enumerate(coeffs):
        x = 4.8 + 0.95 * i
        fc = "#d9d9d9" if i in tied else "#7fb3d5"
        ax.add_patch(plt.Rectangle((x - 0.4, y - 0.35), 0.8, 0.7, fc=fc, ec="black"))
        ax.text(x, y, c, ha="center", va="center", fontsize=12)
    ax.text(10.9, y, f"{len(coeffs) - len(tied)} free", ha="right", va="center", fontsize=10)
ax.annotate("", xy=(6.7, 0.75), xytext=(6.7, 1.45), arrowprops=dict(arrowstyle="->", lw=1.6))
ax.text(6.7, 0.45, "so every source keeps its energy and momentum (follows, not put in)",
        ha="center", va="center", fontsize=10.5, color="#1a6e2e")
ax.set_title("Energy kept is a consequence, not an input", fontsize=12)

bx.axis("off")
bx.set_xlim(0, 6)
bx.set_ylim(0, 5)
bx.set_title("Miss: axiom 7c can't be the route", fontsize=12)
bx.add_patch(plt.Rectangle((0.3, 3.2), 1.9, 0.9, fc="#f6d7a7", ec="black"))
bx.text(1.25, 3.65, "a slide", ha="center", va="center", fontsize=10.5)
bx.add_patch(plt.Rectangle((0.3, 1.2), 1.9, 0.9, fc="#f6d7a7", ec="black"))
bx.text(1.25, 1.65, "no table", ha="center", va="center", fontsize=10.5)
bx.add_patch(plt.Circle((4.6, 2.65), 0.75, fc="#7fb3d5", ec="black"))
bx.text(4.6, 2.65, "same\nanswer", ha="center", va="center", fontsize=10)
for y0 in (3.65, 1.65):
    bx.annotate("", xy=(3.85, 2.65), xytext=(2.25, y0), arrowprops=dict(arrowstyle="->", lw=1.4))
bx.text(3.0, 0.45, "two different inputs, one mark:\nthe fair equation forgets slides", ha="center", va="center",
        fontsize=10, color="#a33")
save_small(fig, os.path.join(here, "figures", "rc4_energy_kept.png"), dpi=110, bbox_inches="tight")
