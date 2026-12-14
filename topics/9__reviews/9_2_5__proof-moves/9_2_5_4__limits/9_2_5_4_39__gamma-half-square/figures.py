"""Figure for page 9.2.5.4.39: Γ(1/2)² = π.

A(R)², the square of the bell's area out to R, climbs between (1 - e^(-R^2))·pi/4 and pi/4; the gap closes as R grows,
so the square of the area to infinity is pi/4 and Γ(1/2)² = (2·A(∞))² = pi.
Run from this folder: python3 figures.py
"""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def A(x):
    return math.sqrt(math.pi) / 2 * math.erf(x)


R = np.linspace(0, 3, 400)
fig, ax = plt.subplots(figsize=(7.5, 4.4))
ax.axhline(math.pi / 4, color="#7f7f7f", ls="--", label="π/4 (upper bound)")
ax.plot(R, [A(r) ** 2 for r in R], color="#1f4e79", lw=2.5, label="A(R)², bell area squared")
ax.plot(R, (1 - np.exp(-R * R)) * math.pi / 4, color="#c55a11", ls="--", label="(1 − e^(−R²))·π/4 (lower bound)")
ax.set_xlabel("R"); ax.set_xlim(0, 3); ax.set_ylim(0, 0.85)
ax.set_title("The bell's area squared closes in on π/4, so Γ(1/2)² = π")
ax.legend(fontsize=8, loc="lower right")
fig.tight_layout()
fig.savefig("figures/gamma-half-square.png", dpi=110)

for r in (1, 2, 3, 4):
    print(f"R = {r}: gap pi/4 - (1 - e^(-R^2))·pi/4 = {math.exp(-r * r) * math.pi / 4:.3e}  A(R)^2 = {A(r) ** 2:.12f}")
print(f"pi/4 = {math.pi / 4:.12f}  Gamma(1/2)^2 = {math.gamma(0.5) ** 2:.12f}  pi = {math.pi:.12f}")
