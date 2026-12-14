"""Figure for page 9.2.5.4.40: the root of a number, and Γ(1/2) = √π.

pi is a number given by brackets, not a fraction. At step k take the halving square root (page 24) of the bracket's
lower end and of its upper end; the running highest lower root and lowest upper root close in on √pi = Γ(1/2).
The brackets for pi here are stand-ins, pi ± 2^(-k), for illustration.
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction


def root_cuts(T, k, q=2):
    lo, hi = Fraction(0), 1 + T
    for _ in range(k):
        mid = (lo + hi) / 2
        if mid ** q <= T:
            lo = mid
        else:
            hi = mid
    return lo, hi


PI = Fraction(math.pi)
steps = list(range(1, 25))
los, his, run_lo, run_hi = [], [], [], []
best_lo, best_hi = Fraction(0), Fraction(10)
for k in steps:
    X_lo, X_hi = PI - Fraction(1, 2 ** k), PI + Fraction(1, 2 ** k)
    a = root_cuts(max(Fraction(0), X_lo), k)[0]
    b = root_cuts(X_hi, k)[1]
    best_lo, best_hi = max(best_lo, a), min(best_hi, b)
    los.append(float(a)); his.append(float(b)); run_lo.append(float(best_lo)); run_hi.append(float(best_hi))

fig, ax = plt.subplots(figsize=(7.5, 4.4))
ax.axhline(math.sqrt(math.pi), color="#7f7f7f", ls="--", label="√π = Γ(1/2)")
ax.step(steps, run_hi, where="post", color="#c55a11", lw=2.2, label="upper end: root of π's upper end")
ax.step(steps, run_lo, where="post", color="#1f4e79", lw=2.2, label="lower end: root of π's lower end")
ax.set_xlabel("step k"); ax.set_ylim(1.2, 2.4); ax.set_xlim(1, 14)
ax.set_title("Roots of π's two bracket ends close in on √π")
ax.legend(fontsize=8, loc="upper right")
fig.tight_layout()
fig.savefig("figures/root-of-number.png", dpi=110)

for k in (4, 8, 12, 16, 20, 24):
    i = k - 1
    print(f"step {k:2d}: [{run_lo[i]:.10f}, {run_hi[i]:.10f}]  width {run_hi[i] - run_lo[i]:.3e}")
print(f"sqrt(pi) = {math.sqrt(math.pi):.10f}  Gamma(1/2) = {math.gamma(0.5):.10f}")
