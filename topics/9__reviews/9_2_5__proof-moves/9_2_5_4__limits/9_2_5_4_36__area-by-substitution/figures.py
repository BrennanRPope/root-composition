"""Figure for page 9.2.5.4.36: turning keeps the angle area, and three turns give Machin's identity.

Left: the area under 1/(1 + s^2), shaded on [0, 1/5], [1/5, 5/12] and [5/12, 120/119]; each turn carries one
stretch onto the next with the same area. Right: the matching rays from the origin, at angles A(1/5), 2A(1/5),
4A(1/5), with the diagonal (slope 1) just short of the last by A(1/239).
Run from this folder: python3 figures.py
"""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

A = math.atan
s = np.linspace(0, 1.1, 400)
fig, (a, b) = plt.subplots(1, 2, figsize=(11, 4.4))
a.plot(s, 1 / (1 + s * s), color="#1f4e79", lw=2.5, label="1/(1 + s²)")
spans = [(0, 1 / 5, "#cfe3f5", "0 to 1/5"), (1 / 5, 5 / 12, "#9ec5e8", "1/5 to 5/12 (turn by 1/5)"),
         (5 / 12, 120 / 119, "#f5d5a8", "5/12 to 120/119 (turn by 5/12)")]
for lo, hi, col, lab in spans:
    x = np.linspace(lo, hi, 200)
    a.fill_between(x, 0, 1 / (1 + x * x), color=col, label=f"{lab}: area {A(hi) - A(lo):.4f}")
a.axvline(1, color="#7f7f7f", ls=":", lw=1)
a.text(1.0, 0.05, " s = 1", color="#7f7f7f", fontsize=8)
a.set_xlim(0, 1.1); a.set_ylim(0, 1.05); a.set_xlabel("s")
a.set_title("Each turn carries a stretch onto one of equal area")
a.legend(fontsize=7.5, loc="lower left")

t = np.linspace(0, math.pi / 2, 200)
b.plot(np.cos(t), np.sin(t), color="#bbbbbb", lw=1)
for ang, lab, col in [(A(1 / 5), "angle A(1/5)", "#1f4e79"), (2 * A(1 / 5), "2·A(1/5): slope 5/12", "#2e75b6"),
                      (4 * A(1 / 5), "4·A(1/5): slope 120/119", "#c55a11"), (math.pi / 4, "slope 1: π/4", "#548235")]:
    b.plot([0, math.cos(ang)], [0, math.sin(ang)], color=col, lw=2, label=lab)
b.set_aspect("equal"); b.set_xlim(-0.05, 1.05); b.set_ylim(-0.05, 1.05)
b.set_title("4·A(1/5) overshoots π/4 by A(1/239)")
b.legend(fontsize=8, loc="lower left")
fig.tight_layout()
fig.savefig("figures/turned-areas.png", dpi=120)
print("A(1/5) =", round(A(1 / 5), 8), " area 1/5 to 5/12 =", round(A(5 / 12) - A(1 / 5), 8))
print("4A(1/5) - A(1/239) =", round(4 * A(1 / 5) - A(1 / 239), 10), " pi/4 =", round(math.pi / 4, 10))
