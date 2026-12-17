"""Figure for page 9.2.5.4.46: rung 5, sinh(z)/z rises.

Left: cosh on [0, z] and its average over that stretch, which is sinh(z)/z; cosh rises, so the average rises.
Right: the partial sums of 1 + z²/3! + z⁴/5! + … (every coefficient at or above 0), each one rising with z, under
sinh(z)/z itself. The printout checks y·sinh(x) ≤ x·sinh(y) on a grid of fractions, the division-free form proved
in Lean, using the same partial odd sums of exp.
Run from this folder: python3 figures.py
"""
import io
import math
from fractions import Fraction as Fr
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


def odd_part(z, n):
    """expSum z n - expSum (-z) n with fractions: the sum of (1 - (-1)^k) z^k / k! for k < n."""
    s, t = Fr(0), Fr(1)
    for k in range(n):
        if k % 2 == 1:
            s += 2 * t
        t = t * z / (k + 1)
    return s


fig, ax = plt.subplots(1, 2, figsize=(11, 4.4))
zs = [i / 100 for i in range(0, 301)]
ax[0].plot(zs, [math.cosh(z) for z in zs], color="#1f4e79", label="cosh t")
ax[0].plot(zs, [1 if z == 0 else math.sinh(z) / z for z in zs], color="#c0504d",
           label="sinh z / z = average of cosh on [0, z]")
for z in (1.0, 2.0, 3.0):
    avg = math.sinh(z) / z
    ax[0].fill_between([0, z], [avg, avg], color="#c0504d", alpha=0.08)
    ax[0].plot([0, z], [avg, avg], color="#c0504d", lw=0.6, ls="--")
ax[0].set_xlabel("t, z"); ax[0].set_title("The average of a rising curve rises"); ax[0].legend(fontsize=8)
for terms, col in ((1, "#bbbbbb"), (2, "#9fb7cf"), (3, "#5f87b0"), (4, "#2f5f8f")):
    ys = [sum(z ** (2 * j) / math.factorial(2 * j + 1) for j in range(terms)) for z in zs]
    ax[1].plot(zs, ys, color=col, lw=1, label=f"first {terms} term{'s' if terms > 1 else ''}")
ax[1].plot(zs, [1 if z == 0 else math.sinh(z) / z for z in zs], color="#c0504d", lw=1.5, label="sinh z / z")
ax[1].set_xlabel("z"); ax[1].set_title("1 + z²/3! + z⁴/5! + …: every term rises"); ax[1].legend(fontsize=8)
fig.tight_layout()
save_small(fig, "figures/sinh-over-argument.png", dpi=110)

grid = [Fr(i, 4) for i in range(0, 13)]
bad = 0
for x in grid:
    for y in grid:
        if x <= y:
            for n in (1, 2, 5, 9, 14):
                if not y * odd_part(x, n) <= x * odd_part(y, n):
                    bad += 1
print(f"y*odd(x) <= x*odd(y) on {len(grid)}x{len(grid)} fraction grid, partial sums 1,2,5,9,14 terms: failures {bad}")
for z in (0.5, 1, 2, 3):
    print(f"z={z}  sinh(z)/z = {math.sinh(z) / z:.9f}  partial odd sum/(2z) at 20 terms = "
          f"{float(odd_part(Fr(z), 20)) / (2 * z):.9f}")
