"""Figures for page 9.2.5.4.54: complex numbers from the constructive reals.

Panel 1: an F-shaped patch in the plane of numbers, turned a quarter turn J. A turn-and-stretch map (multiplying by
a + bi) gives the same picture whether it is done before or after J; a shear does not. The maps that keep the
quarter turn this way are exactly the complex numbers.
Panel 2: a bracket of fractions pinning a number above 0 (here the series bracket of e), and its reciprocal
bracket, made by flipping each end (1/hi, 1/lo); the products of matching points are 1 at every step.
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

F = [(0, 0), (0, 3), (2, 3), (2, 2.4), (0.6, 2.4), (0.6, 1.8), (1.6, 1.8), (1.6, 1.2), (0.6, 1.2), (0.6, 0), (0, 0)]

def apply(m, pts):
    (a, b), (c, d) = m
    return [(a * x + b * y, c * x + d * y) for x, y in pts]

def mul(m, n):
    (a, b), (c, d) = m
    (e, f), (g, h) = n
    return ((a * e + b * g, a * f + b * h), (c * e + d * g, c * f + d * h))

J = ((0, -1), (1, 0))
TS = ((0.8, -0.5), (0.5, 0.8))      # a + bi with a = 0.8, b = 0.5
SH = ((1, 0.7), (0, 1))             # a shear

fig, axes = plt.subplots(1, 2, figsize=(11, 4.6))
ax = axes[0]
for m, col, name in [(TS, "#1f4e79", "turn-and-stretch (a + bi)"), (SH, "#d95f0e", "shear")]:
    one = apply(mul(J, m), F)   # m first, then J
    two = apply(mul(m, J), F)   # J first, then m
    ax.plot(*zip(*one), color=col, lw=2.5, label=f"{name}: map, then quarter turn")
    ax.plot(*zip(*two), color=col, lw=1.5, ls="--", label=f"{name}: quarter turn, then map")
ax.plot(*zip(*F), color="gray", lw=1, label="the patch")
ax.set_aspect("equal"); ax.set_xlim(-4, 6); ax.axhline(0, color="#999", lw=0.5); ax.axvline(0, color="#999", lw=0.5)
ax.set_title("Keeps the quarter turn: the two orders agree only for a + bi", fontsize=10)
ax.legend(fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.1), ncol=2)

ax = axes[1]
steps = range(1, 5)
for n in steps:
    s = sum(1 / math.factorial(k) for k in range(n + 1))
    lo, hi = s, s + 1 / (n * math.factorial(n))
    ax.plot([lo, hi], [n, n], color="#1f4e79", lw=4, solid_capstyle="butt", label="a number's bracket" if n == 1 else None)
    ax.plot([1 / hi, 1 / lo], [n, n], color="#d95f0e", lw=4, solid_capstyle="butt", label="its reciprocal: ends flipped" if n == 1 else None)
ax.axvline(math.e, color="#1f4e79", lw=0.8, ls="--"); ax.axvline(1 / math.e, color="#d95f0e", lw=0.8, ls="--")
ax.set_xlim(0.2, 3.1); ax.set_yticks(list(steps)); ax.invert_yaxis()
ax.set_xlabel("brackets of fractions"); ax.set_ylabel("step")
ax.set_title("A number above 0 and its inverse, bracket by bracket", fontsize=10)
ax.legend(fontsize=8, loc="lower center")
save_small(fig, "figures/complex-from-constructive-reals.png", dpi=110, bbox_inches="tight")

def commutes(m):
    return all(abs(u - v) < 1e-12 for r1, r2 in zip(mul(m, J), mul(J, m)) for u, v in zip(r1, r2))
print("turn-and-stretch commutes with the quarter turn:", commutes(TS))
print("shear commutes with the quarter turn:", commutes(SH))
ok = True
for n in steps:
    s = sum(1 / math.factorial(k) for k in range(n + 1))
    lo, hi = s, s + 1 / (n * math.factorial(n))
    ok = ok and abs(lo * (1 / lo) - 1) < 1e-12 and 1 / hi <= 1 / lo
print("reciprocal brackets ordered and a matching product is 1 at every step:", ok)
