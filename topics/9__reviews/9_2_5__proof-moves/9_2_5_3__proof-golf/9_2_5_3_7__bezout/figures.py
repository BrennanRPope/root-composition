"""Pictures for 9.2.5.3.7, proof golf: Bezout by the least. Run: python3 figures.py (needs matplotlib, numpy).

bezout.png (a = 12, b = 42)
  Left: the grid of x (across) and y (down) with 12x + 42y written in each cell. The positive numbers that turn up
  are all multiples of 6, and the least of them, 6 (gold), turns up at x = -3, y = 1 (and other places).
  Right: the made numbers on a line from 0 to 84: exactly the multiples of 6. Dividing 42 by the least, 6, leaves
  remainder 0; if it left a remainder, that remainder would be made too and smaller than 6, so 6 wasn't the least.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, GREEN, GREY = "#c99a06", "#1e8449", "#9aa0a6"
A, B = 12, 42
G = gcd(A, B)
xs, ys = range(-6, 7), range(-2, 3)

fig, (a1, a2) = plt.subplots(1, 2, figsize=(14, 5.4), gridspec_kw={"width_ratios": [1.35, 1]})
for i, y in enumerate(ys):
    for j, x in enumerate(xs):
        v = A * x + B * y
        col = GOLD if v == G else (GREEN if v > 0 else "white")
        a1.add_patch(plt.Rectangle((j, -i), 1, 1, facecolor=col, edgecolor=GREY, alpha=0.85 if v > 0 else 1))
        a1.text(j + 0.5, -i + 0.5, str(v), ha="center", va="center", fontsize=9,
                color="white" if v == G else "black", weight="bold" if v == G else "normal")
for j, x in enumerate(xs):
    a1.text(j + 0.5, 1.25, str(x), ha="center", fontsize=10, color=GREY)
for i, y in enumerate(ys):
    a1.text(-0.3, -i + 0.5, str(y), va="center", ha="right", fontsize=10, color=GREY)
a1.text(len(xs) / 2, 1.75, "x", ha="center", fontsize=11, color=GREY)
a1.text(-1.0, -len(ys) / 2 + 1, "y", va="center", fontsize=11, color=GREY)
a1.set_xlim(-1.3, len(xs) + 0.2); a1.set_ylim(-len(ys) + 0.8, 2.1); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("12x + 42y: positive values green, the least (6) gold", fontsize=13)

made = sorted({A * x + B * y for x in range(-20, 21) for y in range(-20, 21) if 0 < A * x + B * y <= 84})
assert made == list(range(G, 85, G)) and min(made) == G
a2.plot([0, 86], [0, 0], color=GREY, lw=1)
for n in range(0, 85):
    if n in made:
        a2.plot(n, 0, "o", color=GOLD if n == G else GREEN, ms=12 if n == G else 8)
    elif n % 6 == 0 or n in (A, B):
        pass
for n in (G, A, B, 84):
    a2.text(n, -0.25, str(n), ha="center", fontsize=11)
a2.annotate("", (B, 0.18), (0, 0.18), arrowprops=dict(arrowstyle="-", color=GOLD, lw=1))
for k in range(1, 8):
    a2.plot([k * G] * 2, [0.12, 0.24], color=GOLD, lw=1)
a2.text(B / 2, 0.36, "42 = 7 × 6, remainder 0", ha="center", fontsize=12, color=GOLD)
a2.set_xlim(-3, 89); a2.set_ylim(-0.6, 0.7); a2.axis("off")
a2.set_title("what 12 and 42 make: every multiple of 6, nothing else", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "bezout.png", dpi=110)
print("made (0, 84]:", made)
print("least positive:", G, "= 12*(-3) + 42*1 =", A * -3 + B * 1)
print("wrote bezout.png")
