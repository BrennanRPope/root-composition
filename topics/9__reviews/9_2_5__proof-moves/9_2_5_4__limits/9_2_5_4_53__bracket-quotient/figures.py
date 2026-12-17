"""Figure for page 9.2.5.4.53: equal brackets glued into one number.

Two different builds of e close in on it with brackets of fractions: the series 1 + 1 + 1/2! + ... (bracket
[s_n, s_n + 1/(n·n!)]) and the compound-interest build ((1 + 1/n)^n, below e, with (1 + 1/n)^(n+1) above). The
brackets differ at every step but share a point at every step, so the two builds are equal (≈, page 9.2.5.4.3);
gluing makes them one glued number, the same object, so `=` holds between them.
Run from this folder: python3 figures.py
"""
import io
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


steps = range(1, 9)
series, compound = [], []
for n in steps:
    s = sum(1 / math.factorial(k) for k in range(n + 1))
    series.append((s, s + 1 / (n * math.factorial(n))))
    m = 2 ** n
    compound.append(((1 + 1 / m) ** m, (1 + 1 / m) ** (m + 1)))

fig, ax = plt.subplots(figsize=(8, 4))
for i, n in enumerate(steps):
    lo, hi = series[i]
    ax.plot([lo, hi], [n - 0.12, n - 0.12], color="#1f4e79", lw=4, solid_capstyle="butt",
            label="series build" if i == 0 else None)
    lo, hi = compound[i]
    ax.plot([lo, hi], [n + 0.12, n + 0.12], color="#d95f0e", lw=4, solid_capstyle="butt",
            label="compound-interest build" if i == 0 else None)
ax.axvline(math.e, color="black", lw=1, ls="--", label="the one glued number e")
ax.set_xlim(2.3, 3.2)
ax.set_ylim(0.3, 8.7)
ax.invert_yaxis()
ax.set_xlabel("brackets of fractions"); ax.set_ylabel("step")
ax.set_title("Two builds of e: different brackets, a shared point at every step, one glued number")
ax.legend(fontsize=8, loc="lower right")
save_small(fig, "figures/bracket-quotient.png", dpi=110, bbox_inches="tight")

shared = all(max(a[0], b[0]) <= min(a[1], b[1]) for a, b in zip(series, compound))
print("steps:", len(series))
print("brackets share a point at every step:", shared)
print("e inside every bracket:", all(a[0] <= math.e <= a[1] and b[0] <= math.e <= b[1] for a, b in zip(series, compound)))
