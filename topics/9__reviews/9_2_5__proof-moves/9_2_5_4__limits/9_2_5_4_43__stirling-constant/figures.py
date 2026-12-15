"""Figure for page 9.2.5.4.43: the shared end of rung 4.

w(n) = 16^n·(n!)^4 / (n·((2n)!)^2) is the Wallis ratio. Once a route pins it between π and (1 + 1/(k + 1))·π at
n = N(k) with N(k) ≥ k + 1, the Stirling gaps force e^(2C) = 2π: log w(n) = 2·(2d(n) − d(2n)) − log 2 exactly,
and the gaps d settle on C. Left: w(n) closing in on π. Right: 2·(2d(n) − d(2n)) closing in on 2C = log(2π).
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def d(n):
    return math.lgamma(n + 1) - (n + 0.5) * math.log(n) + n


def logw(n):
    return n * math.log(16) + 4 * math.lgamma(n + 1) - math.log(n) - 2 * math.lgamma(2 * n + 1)


ns = list(range(1, 41))
w = [math.exp(logw(n)) for n in ns]
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
ax[0].fill_between(ns, [math.pi] * len(ns), [(1 + 1 / n) * math.pi for n in ns], color="#f2c4c3",
                   label="between π and (1 + 1/n)·π (the Wallis pin)")
ax[0].plot(ns, w, "o", ms=3, color="#1f4e79", label="Wallis ratio w(n)")
ax[0].axhline(math.pi, ls="--", color="#555555")
ax[0].set_xlabel("n"); ax[0].set_title("A route pins the Wallis ratio near π"); ax[0].legend(fontsize=8)
ax[1].plot(ns, [2 * (2 * d(n) - d(2 * n)) for n in ns], "o", ms=3, color="#1f4e79",
           label="2·(2d(n) − d(2n)) = log w(n) + log 2")
ax[1].axhline(math.log(2 * math.pi), ls="--", color="#c0504d", label="2C = log(2π)")
ax[1].set_xlabel("n"); ax[1].set_title("So the gaps settle on C = log √(2π)"); ax[1].legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/stirling-constant.png", dpi=110)

for n in (1, 2, 5, 10, 40):
    lw = logw(n)
    print(f"n={n:3d}  pi {math.pi:.9f} <= w(n) {math.exp(lw):.9f} <= (1+1/n)pi {(1 + 1 / n) * math.pi:.9f}"
          f"  {math.pi <= math.exp(lw) <= (1 + 1 / n) * math.pi}"
          f"  identity gap {abs(lw - (2 * (2 * d(n) - d(2 * n)) - math.log(2))):.2e}")
