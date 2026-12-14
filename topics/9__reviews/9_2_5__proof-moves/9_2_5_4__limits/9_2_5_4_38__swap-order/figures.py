"""Figure for page 9.2.5.4.38: swap the order of one grid, giving A(R)^2 near pi/4.

Left: the wedge 0 <= y <= x <= R cut by the rays y = x·s; added row by row it gives A(R)^2/2, column by column
(over s) it gives the column areas. Right: each column area (1 - e^(-R^2(1 + s^2)))/(2(1 + s^2)) sits between
(1 - e^(-R^2))/2 and 1/2 times the angle height 1/(1 + s^2), whose area to 1 is pi/4.
Run from this folder: python3 figures.py
"""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def A(x):
    return math.sqrt(math.pi) / 2 * math.erf(x)


def area(f, lo, hi, n=20000):
    t = np.linspace(lo, hi, n + 1)
    y = f(t)
    return float(np.sum((y[1:] + y[:-1]) / 2 * (t[1:] - t[:-1])))


R = 1.5
fig, (a, b) = plt.subplots(1, 2, figsize=(11, 4.6))
a.fill([0, R, R], [0, 0, R], color="#cfe3f5", label="wedge 0 ≤ y ≤ x ≤ R")
for s in np.linspace(0, 1, 9):
    a.plot([0, R], [0, R * s], color="#1f4e79", lw=0.8)
for x in np.linspace(0, R, 9)[1:]:
    a.plot([x, x], [0, x], color="#c55a11", lw=0.8)
a.plot([], [], color="#1f4e79", lw=0.8, label="columns: rays y = x·s")
a.plot([], [], color="#c55a11", lw=0.8, label="rows: one x at a time")
a.set_xlim(0, R * 1.02); a.set_ylim(0, R * 1.02); a.set_aspect("equal")
a.set_xlabel("x"); a.set_ylabel("y")
a.set_title("One grid over the wedge, added two ways")
a.legend(fontsize=7.5, loc="upper left")

s = np.linspace(0, 1, 300)
col = (1 - np.exp(-R * R * (1 + s * s))) / (2 * (1 + s * s))
hi = 0.5 / (1 + s * s)
lo = (1 - math.exp(-R * R)) / 2 / (1 + s * s)
b.plot(s, hi, color="#7f7f7f", ls="--", label="½ · 1/(1 + s²)   (area π/8)")
b.plot(s, col, color="#1f4e79", lw=2.5, label="column area at slope s")
b.plot(s, lo, color="#c55a11", ls="--", label=f"(1 − e^(−R²))/2 · 1/(1 + s²), R = {R}")
b.set_xlabel("s"); b.set_xlim(0, 1); b.set_ylim(0, 0.55)
b.set_title("Columns sit between two angle heights")
b.legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/swap-order.png", dpi=110)

cols = area(lambda t: (1 - np.exp(-R * R * (1 + t * t))) / (2 * (1 + t * t)), 0, 1)
print(f"half square A({R})^2/2 = {A(R) ** 2 / 2:.8f}  column total = {cols:.8f}")
for r in (0.5, 1.0, 1.5, 2.5):
    print(f"R = {r}: (1 - e^(-R^2))·pi/4 = {(1 - math.exp(-r * r)) * math.pi / 4:.6f} <= A(R)^2 = {A(r) ** 2:.6f} <= pi/4 = {math.pi / 4:.6f}")
