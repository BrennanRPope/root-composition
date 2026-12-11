"""Pictures for 9.2.5.3.4, proof golf hole five: Euler's theorem. Run: python3 figures.py (needs matplotlib, numpy).

euler_shuffle.png (a = 3, n = 10)
  Left: the 10-step turn. The places sharing no factor with 10 are 1, 3, 7, 9 (green), so phi(10) = 4. Times 3,
  each goes to another green place and no two land together: 1 -> 3 -> 9 -> 7 -> 1. Multiplying by 3 only reshuffles
  the green places.
  Right: so the product of the green places is the same before and after, 1*3*7*9 = 189 = 3*9*1*7. The after-product
  is also 3^4 times the before-product, so 3^4 * 189 = 189 mod 10, and 189 shares no factor with 10, so 3^4 = 81 = 1
  mod 10.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GREEN, GREY, GOLD = "#1e8449", "#9aa0a6", "#c99a06"
A, N = 3, 10
units = [x for x in range(N) if gcd(x, N) == 1]

fig, (a1, a2) = plt.subplots(1, 2, figsize=(13, 5.6), gridspec_kw={"width_ratios": [1, 1.1]})

def pos(j):
    t = np.pi / 2 - 2 * np.pi * j / N
    return np.cos(t), np.sin(t)

th = np.linspace(0, 2 * np.pi, 300)
a1.plot(np.cos(th), np.sin(th), color=GREY, lw=1)
for j in range(N):
    x, y = pos(j)
    u = j in units
    a1.plot(x, y, "o", color=GREEN if u else GREY, ms=16 if u else 7, alpha=0.85 if u else 1)
    a1.text(1.2 * x, 1.2 * y, str(j), ha="center", va="center", fontsize=13, color="black" if u else GREY)
for u in units:
    v = A * u % N
    (x0, y0), (x1, y1) = pos(u), pos(v)
    a1.annotate("", (0.86 * x1, 0.86 * y1), (0.86 * x0, 0.86 * y0),
                arrowprops=dict(arrowstyle="->", color=GOLD, lw=2, connectionstyle="arc3,rad=0.25"))
a1.set_xlim(-1.45, 1.45); a1.set_ylim(-1.45, 1.45); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("Times 3 on the 10-step turn: 1 → 3 → 9 → 7 → 1\nthe coprime places are only reshuffled", fontsize=13)

before = units
after = [A * u % N for u in units]
P = prod(before)
assert prod(after) == P and sorted(after) == before and pow(A, len(units), N) == 1
a2.axis("off")
lines = [
    ("before:  1 · 3 · 7 · 9 = %d" % P, "black"),
    ("after:   3 · 9 · 1 · 7 = %d   (same places, new order)" % prod(after), "black"),
    ("after is also 3⁴ · (1 · 3 · 7 · 9), mod 10", GOLD),
    ("so 3⁴ · 189 ≡ 189 (mod 10)", "black"),
    ("189 shares no factor with 10: cancel it", "black"),
    ("3⁴ = 81 ≡ 1 (mod 10)", GREEN),
]
for i, (t, c) in enumerate(lines):
    a2.text(0.02, 0.88 - i * 0.15, t, fontsize=15, color=c, transform=a2.transAxes,
            weight="bold" if c == GREEN else "normal")
a2.set_title("Multiply them all, before and after", fontsize=13)

fig.tight_layout()
fig.savefig(OUT / "euler_shuffle.png", dpi=110)
print("wrote euler_shuffle.png")
