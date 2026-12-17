"""Figure for page 9.2.5.4.47: Γ with a rate, the area under t^(s-1) e^(-ct) is c^(-s) Γ(s).

Left: t^(s-1) e^(-ct) for rates c = 1/2, 1, 2 at s = 2.5; a faster rate squeezes the curve toward 0.
Right: the same curves after the ruler is stretched by c (t = u/c) and the height is scaled by c^(s-1): they all
land on the rate-one curve u^(s-1) e^(-u). The stretch multiplies the area by c and the height by c^(s-1), so the area
gains c^s in all. That is the Lean proof: a linear change of variable, then a number
taken out of the area. The printout checks the areas against c^(-s) Γ(s) with midpoint sums (s ≥ 1, where the
curve has no spike at 0 for the sum to miss).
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


def area(s, c, top=60.0, n=200000):
    """Midpoint sum of t^(s-1) e^(-ct) on [0, top]."""
    h = top / n
    return sum(((i + 0.5) * h) ** (s - 1) * math.exp(-c * (i + 0.5) * h) for i in range(n)) * h


s = 2.5
rates = ((0.5, "#9fb7cf"), (1.0, "#1f4e79"), (2.0, "#c0504d"))
fig, ax = plt.subplots(1, 2, figsize=(11, 4.4))
ts = [i / 100 for i in range(1, 1601)]
for c, col in rates:
    ax[0].plot(ts, [t ** (s - 1) * math.exp(-c * t) for t in ts], color=col, label=f"rate c = {c}")
    ax[0].fill_between(ts, [t ** (s - 1) * math.exp(-c * t) for t in ts], color=col, alpha=0.08)
ax[0].set_xlabel("t"); ax[0].set_title("t^(s-1) e^(-ct), s = 2.5: a faster rate squeezes it"); ax[0].legend(fontsize=8)
us = [i / 100 for i in range(1, 1601)]
for c, col in rates:
    ax[1].plot(us, [c ** (s - 1) * (u / c) ** (s - 1) * math.exp(-u) for u in us], color=col, lw=4 - 1.2 * rates.index((c, col)),
               alpha=0.8, label=f"c = {c}: t = u/c, height times c^(s-1)")
ax[1].set_xlabel("u = c t"); ax[1].set_title("Stretched back, all three are u^(s-1) e^(-u)"); ax[1].legend(fontsize=8)
fig.tight_layout()
save_small(fig, "figures/gamma-with-rate.png", dpi=110)

for c, _ in rates:
    a = area(s, c)
    print(f"s={s} c={c}: area = {a:.6f}   c^(-s) Gamma(s) = {c ** -s * math.gamma(s):.6f}")
for s2 in (1.0, 3.0, 4.5):
    a = area(s2, 3.0, top=40.0)
    print(f"s={s2} c=3.0: area = {a:.6f}   c^(-s) Gamma(s) = {3.0 ** -s2 * math.gamma(s2):.6f}")
