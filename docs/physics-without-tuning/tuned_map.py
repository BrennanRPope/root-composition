"""Figure for docs/PHYSICS-WITHOUT-TUNING.md: each physics model, what it rests on now, the plain
principle it could rest on, and how far that is (Dec 17, 2026). Saved as a 256-colour palette PNG.
Run: python3 tuned_map.py
"""
import io
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


GREEN, AMBER, RED = "#2ca02c", "#e6a100", "#d62728"
rows = [
    ("Speeds and the light-speed wall", "axiom 2c", "no frame is special", GREEN),
    ("Clock rate e^(-U)", "the lift", "pulls compose by the operation", GREEN),
    ("Sizes of hbar and G", "measured", "measured numbers, like c", GREEN),
    ("Complex values", "flagged 6, 7b, 7c", "a pair is read locally (proved today)", AMBER),
    ("Two cells as a product, threads", "flagged 7b, 7c", "a pair is read locally", AMBER),
    ("Space stretches as clocks slow", "cheapest fair cost", "sliding points is relabelling", AMBER),
    ("Gravitational redshift", "energy priced by clock", "energy is counted in turns", AMBER),
    ("Every mass pulls the same way", "chosen sign", "the cheapest state can't decay", AMBER),
    ("A pull is a meeting", "flagged 6", "nothing outruns the wall", AMBER),
    ("One time, three space", "three requirements", "follows if complex values do", AMBER),
    ("Particle rope (8, 1/4, coils)", "tuned to the particle list", "none found yet", RED),
]
fig, ax = plt.subplots(figsize=(11.5, 5.6))
ax.set_xlim(0, 12)
ax.set_ylim(-1.2, len(rows) + 0.4)
ax.axis("off")
ax.text(0.1, len(rows) + 0.1, "Model", weight="bold")
ax.text(4.1, len(rows) + 0.1, "Rests on now", weight="bold")
ax.text(7.2, len(rows) + 0.1, "Could rest on", weight="bold")
for i, (model, now, could, c) in enumerate(rows):
    y = len(rows) - 1 - i
    ax.add_patch(plt.Rectangle((0, y - 0.38), 12, 0.76, color=c, alpha=0.15, lw=0))
    ax.text(0.1, y, model, va="center", fontsize=10)
    ax.text(4.1, y, now, va="center", fontsize=10)
    ax.annotate("", xy=(7.05, y), xytext=(6.75, y), arrowprops=dict(arrowstyle="->", color=c, lw=2))
    ax.text(7.2, y, could, va="center", fontsize=10, color="black")
for x, (lab, c) in zip((0.1, 3.4, 7.3), (("rests on a principle or a measured number", GREEN),
                                       ("principle found, proof still to do", AMBER),
                                       ("no plain principle yet", RED))):
    ax.add_patch(plt.Rectangle((x, -1.1), 0.3, 0.3, color=c, alpha=0.5, lw=0))
    ax.text(x + 0.4, -0.95, lab, va="center", fontsize=9)
fig.tight_layout()
save_small(fig, "tuned_map.png", dpi=110)
