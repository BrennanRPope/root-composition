"""Figure for page 9.2.5.4.41: the Stirling step (Robbins' bound).

R(n) = (n + 1/2)·log(1 + 1/n) − 1 sits between the floor 1/(3(2n + 1)²) (the first two terms of log's atanh series)
and the ceiling 1/(12n) − 1/(12(n + 1)) (every later 1/(2k + 1) set to 1/3, a geometric series). Left: the three on a
log scale. Right: the ceiling telescopes, so the running sum of R stays under 1/12 − 1/(12(N + 1)) and Stirling's
remainder log n! − (n + 1/2)·log n + n − log √(2π) sits between 1/(12n + 1) and 1/(12n).
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ns = list(range(1, 41))
R = [(n + 0.5) * math.log1p(1 / n) - 1 for n in ns]
floor = [1 / (3 * (2 * n + 1) ** 2) for n in ns]
ceil = [1 / (12 * n) - 1 / (12 * (n + 1)) for n in ns]

d = [math.lgamma(n + 1) - (n + 0.5) * math.log(n) + n - 0.5 * math.log(2 * math.pi) for n in ns]

fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
ax[0].axhline(1, color="#c0504d", label="ceiling 1/(12n) − 1/(12(n+1))")
ax[0].plot(ns, [r / c for r, c in zip(R, ceil)], "o-", ms=3, color="#1f4e79", label="(n + ½)·log(1 + 1/n) − 1")
ax[0].plot(ns, [f / c for f, c in zip(floor, ceil)], "o-", ms=3, color="#4f9d69", label="floor 1/(3(2n+1)²)")
ax[0].set_xlabel("n"); ax[0].set_ylabel("as a share of the ceiling")
ax[0].set_title("One step, pinned between two fractions"); ax[0].legend(fontsize=8)
ax[1].axhline(1, color="#c0504d", label="1/(12n)")
ax[1].plot(ns, [x * 12 * n for x, n in zip(d, ns)], "o", ms=3, color="#1f4e79",
           label="log n! − (n+½)log n + n − log√(2π)")
ax[1].plot(ns, [12 * n / (12 * n + 1) for n in ns], "-", color="#4f9d69", label="1/(12n + 1)")
ax[1].set_xlabel("n"); ax[1].set_ylabel("as a share of 1/(12n)")
ax[1].set_title("The steps add up to Stirling's remainder"); ax[1].legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/stirling-step.png", dpi=130)

for n in (1, 2, 5, 10, 40):
    i = n - 1
    print(f"n={n:3d}  floor {floor[i]:.6e} <= R {R[i]:.6e} <= ceiling {ceil[i]:.6e}  "
          f"{floor[i] <= R[i] <= ceil[i]}")
for n in (1, 2, 5, 10, 40):
    i = n - 1
    print(f"n={n:3d}  1/(12n+1) {1/(12*n+1):.6e} < remainder {d[i]:.6e} < 1/(12n) {1/(12*n):.6e}  "
          f"{1/(12*n+1) < d[i] < 1/(12*n)}")
