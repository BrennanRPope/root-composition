"""Figure for page 9.2.5.4.42: Stirling's formula with Robbins' remainder.

d(n) = log n! − (n + 1/2)·log n + n. Left: the gaps d(n) settle on one number C, staying between C + 1/(12n + 1)
and C + 1/(12n). Right: the telescope: the total fall d(1) − d(n) stays between the floor staircase's drop
1/13 − 1/(12n + 1) and the ceiling staircase's drop 1/12 − 1/(12n), because every single step does.
C = log √(2π) is drawn for reference; proving that value is the next rung.
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ns = list(range(1, 31))
d = [math.lgamma(n + 1) - (n + 0.5) * math.log(n) + n for n in ns]
C = 0.5 * math.log(2 * math.pi)

fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
ax[0].fill_between(ns, [C + 1 / (12 * n + 1) for n in ns], [C + 1 / (12 * n) for n in ns], color="#f2c4c3",
                   label="between C + 1/(12n + 1) and C + 1/(12n)")
ax[0].plot(ns, d, "o", ms=3, color="#1f4e79", label="d(n) = log n! − (n + ½)·log n + n")
ax[0].axhline(C, ls="--", color="#555555", label="C (= log √(2π), next rung)")
ax[0].set_xlabel("n"); ax[0].set_title("The gaps settle on one number")
ax[0].legend(fontsize=8)
fall = [d[0] - x for x in d]
ax[1].plot(ns, fall, "o", ms=3, color="#1f4e79", label="total fall d(1) − d(n)")
ax[1].plot(ns, [1 / 12 - 1 / (12 * n) for n in ns], "-", color="#c0504d", label="ceiling drop 1/12 − 1/(12n)")
ax[1].plot(ns, [1 / 13 - 1 / (12 * n + 1) for n in ns], "-", color="#4f9d69", label="floor drop 1/13 − 1/(12n + 1)")
ax[1].set_xlabel("n"); ax[1].set_title("The steps telescope")
ax[1].legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/stirling-remainder.png", dpi=130)

for n in (1, 2, 5, 10, 30):
    i = n - 1
    lo, hi = C + 1 / (12 * n + 1), C + 1 / (12 * n)
    print(f"n={n:3d}  C + 1/(12n+1) {lo:.9f} <= d(n) {d[i]:.9f} <= C + 1/(12n) {hi:.9f}  {lo <= d[i] <= hi}")
for n in (2, 5, 10, 30):
    i = n - 1
    a, b = 1 / 13 - 1 / (12 * n + 1), 1 / 12 - 1 / (12 * n)
    print(f"n={n:3d}  floor drop {a:.9f} <= fall {fall[i]:.9f} <= ceiling drop {b:.9f}  {a <= fall[i] <= b}")
