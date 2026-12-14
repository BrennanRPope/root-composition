"""Figure for page 9.2.5.4.35: the area under 1/(1 + s^2) squeezed by Gregory's polynomials.

Left: 1/(1 + s^2) on [0, 1] with Gregory's polynomials 1 - s^2 + s^4 - ... with 2, 3, 4 and 5 terms; even counts
sit below, odd counts above. Right: their areas from 0 to 1 (Gregory's partial sums at 1) closing in on pi/4.
Run from this folder: python3 figures.py
"""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

s = np.linspace(0, 1, 400)
f = 1 / (1 + s * s)

def geo(s, n):
    return sum((-1) ** j * s ** (2 * j) for j in range(n))

def greg(x, n):
    return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(n))

fig, (a, b) = plt.subplots(1, 2, figsize=(11, 4.2))
a.fill_between(s, 0, f, color="#cfe3f5", label="area = arctan 1 = π/4")
a.plot(s, f, color="#1f4e79", lw=2.5, label="1/(1 + s²)")
for n, c in [(2, "#c0504d"), (3, "#9bbb59"), (4, "#c0504d"), (5, "#9bbb59")]:
    a.plot(s, geo(s, n), color=c, lw=1.2, ls="--" if n % 2 == 0 else ":",
           label=f"{n} terms ({'below' if n % 2 == 0 else 'above'})")
a.set_xlim(0, 1); a.set_ylim(-0.1, 1.1)
a.set_xlabel("s"); a.set_title("1/(1 + s²) squeezed by 1 − s² + s⁴ − …")
a.legend(fontsize=8, loc="lower left")

ns = np.arange(1, 21)
vals = [greg(1, n) for n in ns]
b.axhline(math.pi / 4, color="#1f4e79", lw=1.5, label="π/4")
b.plot(ns, vals, "o-", color="#7f7f7f", ms=4, label="area under n terms = Gregory's sum at 1")
b.set_xlabel("n (terms)"); b.set_title("Areas of the polynomials close in on π/4")
b.legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/angle-area.png", dpi=120)
print("Gregory at 1, n = 19, 20:", round(vals[-2], 6), round(vals[-1], 6), "pi/4 =", round(math.pi / 4, 6))
