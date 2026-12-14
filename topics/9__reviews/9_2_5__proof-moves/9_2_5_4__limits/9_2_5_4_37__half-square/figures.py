"""Figure for page 9.2.5.4.37: the bell's area A(x) grows like half a square.

Left: the square of side A(R) cut along its diagonal; the lower half is the staircase of strips A(x)·(rise of A),
so the area under A(x)·e^(-x^2) from 0 to R is A(R)^2/2. Right: one row along the ray y = x·s; the area under
x·e^(-x^2(1 + s^2)) for s from 0 to 1 equals e^(-x^2)·A(x).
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
AR = A(R)
fig, (a, b) = plt.subplots(1, 2, figsize=(11, 4.6))
a.fill([0, AR, AR], [0, 0, AR], color="#cfe3f5", label="lower half: strips A(x)·(rise of A)")
a.fill([0, 0, AR], [0, AR, AR], color="#f5d5a8", label="upper half: its mirror")
xs = np.linspace(0, R, 13)
for x0, x1 in zip(xs[:-1], xs[1:]):
    a.add_patch(plt.Rectangle((A(x0), 0), A(x1) - A(x0), A(x0), fill=False, ec="#1f4e79", lw=0.8))
a.plot([0, AR], [0, AR], color="#7f7f7f", lw=1, ls=":")
a.set_xlim(0, AR * 1.02); a.set_ylim(0, AR * 1.02); a.set_aspect("equal")
a.set_xlabel("A(x)"); a.set_ylabel("A(y)")
a.set_title(f"Half the square of side A({R}) = {AR:.4f}")
a.legend(fontsize=7.5, loc="upper left")

x = 1.2
s = np.linspace(0, 1, 300)
b.plot(s, x * np.exp(-x * x * (1 + s * s)), color="#1f4e79", lw=2.5, label=f"x·e^(−x²(1 + s²)), x = {x}")
b.fill_between(s, 0, x * np.exp(-x * x * (1 + s * s)), color="#cfe3f5")
b.set_xlabel("s"); b.set_xlim(0, 1); b.set_ylim(0, None)
b.set_title("One row along y = x·s: area e^(−x²)·A(x)")
b.legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/half-square.png", dpi=110)

half = area(lambda t: np.array([A(v) for v in t]) * np.exp(-t * t), 0, R, 4000)
row = area(lambda t: x * np.exp(-x * x * (1 + t * t)), 0, 1)
print(f"area under A·e^(-x^2) from 0 to {R} = {half:.8f}  A({R})^2/2 = {AR * AR / 2:.8f}")
print(f"row at x = {x}: area = {row:.10f}  e^(-x^2)·A(x) = {math.exp(-x * x) * A(x):.10f}")
