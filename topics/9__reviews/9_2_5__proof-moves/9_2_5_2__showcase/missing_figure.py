"""Picture for the three moves the showcase found missing (9.2.5.2). Run: python3 missing_figure.py (matplotlib, numpy).

figures/missing.png, three panels:
  drop: z·conj(w) as an arrow; its first part ac + bd is the shadow on the horizontal axis, never longer than the
        arrow, whose length squared is (a² + b²)(c² + d²). That is Cauchy–Schwarz.
  discriminate: the parabola X² − sX + ab with s = a + b crosses zero at a and b; the middle is s/2, and the
        discriminant s² − 4ab is the square of the gap 2a − s. Real roots make it a square, so 4ab ≤ s².
  descent: √2 = p/q would give p = 2r and q² = 2r², so √2 = q/r with 0 < r < q: a smaller witness every time.
        The bars are an illustration of a ladder going down (the heights are not from √2); the naturals have a floor,
        so the ladder can't go on.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
(HERE / "figures").mkdir(exist_ok=True)
fig, ax = plt.subplots(1, 3, figsize=(14, 4.6))

# drop
a, b, c, d = 2.0, 1.0, 1.0, 1.5
x, y = a * c + b * d, b * c - a * d
A = ax[0]
A.annotate("", xy=(x, y), xytext=(0, 0), arrowprops=dict(arrowstyle="->", lw=2.2, color="C0"))
A.plot([0, x], [0, 0], lw=5, color="C1", alpha=0.7)
A.plot([x, x], [0, y], ls="--", color="gray")
size = np.hypot(x, y)
t = np.linspace(-0.5, 0.5, 100)
A.plot(size * np.cos(t), size * np.sin(t), color="C0", alpha=0.3)
A.text(x / 2, 0.15, "first part ac + bd", color="C1", ha="center")
A.text(x * 0.35, y * 0.55 - 0.35, "z·conj(w)\nsize² = (a²+b²)(c²+d²)", color="C0")
A.text(x + 0.1, y / 2, "dropped part\nbc − ad", color="gray", fontsize=9)
A.set_title("drop: a part is at most the whole")
A.set_aspect("equal"); A.axhline(0, color="k", lw=0.5); A.set_xlim(-0.3, 4.6); A.set_ylim(-2.6, 1.2)

# discriminate
a, b = 1.0, 3.0
s, p = a + b, a * b
X = np.linspace(-0.2, 4.2, 300)
B = ax[1]
B.plot(X, X * X - s * X + p, color="C0")
B.axhline(0, color="k", lw=0.5)
B.plot([a, b], [0, 0], "o", color="C3")
B.axvline(s / 2, color="gray", ls=":")
B.annotate("", xy=(a, -0.5), xytext=(s / 2, -0.5), arrowprops=dict(arrowstyle="<->", color="C1"))
B.text((a + s / 2) / 2, -0.85, "half the gap", color="C1", ha="center")
B.text(0.05, 2.5, "X² − (a+b)X + ab\nroots a, b\n(a+b)² − 4ab = (a − b)² ≥ 0", fontsize=9)
B.set_title("discriminate: real roots make it a square")
B.set_ylim(-1.6, 4.2)

# descent
C = ax[2]
q = [12, 8, 5, 3, 2, 1]
C.bar(range(len(q)), q, color="C2", alpha=0.7)
for i in range(len(q) - 1):
    C.annotate("", xy=(i + 1, q[i + 1] + 0.3), xytext=(i, q[i] + 0.3),
               arrowprops=dict(arrowstyle="->", color="k"))
C.axhline(0, color="k", lw=1.2)
C.text(len(q) - 1.4, 3.0, "floor:\nno natural\nbelow 1", ha="center")
C.set_xticks([]); C.set_ylabel("size of the witness")
C.set_title("descent: each witness gives a smaller one")
fig.tight_layout()
fig.savefig(HERE / "figures" / "missing.png", dpi=110)
print("drop: first part", x, "<= size", round(size, 4), ":", x <= size)
print("discriminate: (a+b)^2 - 4ab =", s * s - 4 * p, "= (a-b)^2 =", (a - b) ** 2)
