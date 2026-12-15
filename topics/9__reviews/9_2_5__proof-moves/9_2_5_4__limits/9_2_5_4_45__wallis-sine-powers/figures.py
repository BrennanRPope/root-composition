"""Figure for page 9.2.5.4.45: rung 4 by Wallis, the quarter turn walked by fractions.

Walk the quarter circle by the half-angle slope s from 0 to 1: the point is (κ, σ) = ((1 − s²)/(1 + s²), 2s/(1 + s²)),
and the angle grows at rate ρ = 2/(1 + s²). Then I_m, the area under σ^m·ρ for s from 0 to 1, is the sine power
area over the quarter turn, using fractions only. Left: the walk, at equal steps in s. Right: I_m falling with m,
I_0 = π/2, I_1 = 1, and the reduction (m + 1)·I_m = (m + 2)·I_(m+2).
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def sig(s):
    return 2 * s / (1 + s * s)


def kap(s):
    return (1 - s * s) / (1 + s * s)


def rho(s):
    return 2 / (1 + s * s)


def area(m, steps=20000):
    h = 1 / steps
    return sum(sig((i + 0.5) * h) ** m * rho((i + 0.5) * h) for i in range(steps)) * h


fig, ax = plt.subplots(1, 2, figsize=(11, 4.4))
t = [i / 200 for i in range(201)]
ax[0].plot([math.cos(a * math.pi / 2) for a in t], [math.sin(a * math.pi / 2) for a in t], color="#bbbbbb")
for i in range(11):
    s = i / 10
    ax[0].plot([0, kap(s)], [0, sig(s)], color="#1f4e79", lw=0.8)
    ax[0].plot(kap(s), sig(s), "o", ms=4, color="#c0504d")
ax[0].set_aspect("equal"); ax[0].set_title("The quarter turn at s = 0, 0.1, …, 1 (fractions only)")
ax[0].set_xlabel("κ = (1 − s²)/(1 + s²)"); ax[0].set_ylabel("σ = 2s/(1 + s²)")
ms = list(range(0, 13))
I = [area(m) for m in ms]
ax[1].plot(ms, I, "o", color="#1f4e79", label="I_m = area under σ^m·ρ")
ax[1].plot(ms, [math.sqrt(math.pi / (2 * (m + 1))) for m in ms], "-", color="#4f9d69", lw=1,
           label="√(π/(2(m + 1))), for scale")
ax[1].set_xlabel("m"); ax[1].set_title("Sine powers over the quarter turn fall with m"); ax[1].legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/wallis-sine-powers.png", dpi=110)

print(f"I_0 {I[0]:.9f}  pi/2 {math.pi / 2:.9f}")
print(f"I_1 {I[1]:.9f}  1")
for m in range(0, 10):
    print(f"m={m:2d}  (m+1) I_m {(m + 1) * I[m]:.9f}  (m+2) I_(m+2) {(m + 2) * I[m + 2]:.9f}  I_(m+1) <= I_m {I[m + 1] <= I[m]}")
for s in (0, 0.3, 0.7, 1):
    print(f"s={s}  kappa^2 + sigma^2 = {kap(s) ** 2 + sig(s) ** 2:.12f}")
