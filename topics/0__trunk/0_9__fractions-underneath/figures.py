"""0.9 Fractions underneath: the page's picture (matplotlib only).

Left: exact turns with fraction parts, t = k/N for N = 6 (dots) and N = 24 (small dots), filling the circle; the
eighth turn (cos = sin) is marked and no dot lands on it. Right: how close exact fractions come to three smooth
values (half light speed, the eighth turn, Tsirelson's 2√2) as the denominator grows: the gap falls toward 0, never
reaching it.

Second picture (e-trapped.png): n unit steps of the operation at dial 1/n give low n = (1 + 1/n)^n (rising) and
its partner up n = (1 + 1/n)^(n+1) (falling); e sits between them, and the gap stays under 4/n (Lean `e_trapped`).
"""
from fractions import Fraction as F
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

os.makedirs("figures", exist_ok=True)


def turn(t):
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def sp(t):
    return 2 * t / (1 + t * t)


fig, (a, b) = plt.subplots(1, 2, figsize=(11, 5))
th = [i / 400 * 2 * math.pi for i in range(401)]
a.plot([math.cos(x) for x in th], [math.sin(x) for x in th], color="#bbbbbb", lw=1, label="the smooth circle (a limit)")
for N, sz, col, lab in ((24, 8, "#7aa6d6", "fraction turns, t = k/24"), (6, 40, "#1f4e8c", "fraction turns, t = k/6")):
    ts = [F(k, N) for k in range(-N, N + 1)]
    pts = [turn(t) for t in ts] + [turn(1 / t) for t in ts if t != 0] + [(-1, 0)]
    a.scatter([float(c) for c, s in pts], [float(s) for c, s in pts], s=sz, color=col, label=lab, zorder=3)
r = math.sqrt(0.5)
a.scatter([r], [r], marker="x", s=90, color="#c0392b", zorder=4, label="eighth turn: no fraction lands here")
a.set_aspect("equal")
a.set_title("Exact turns with fraction parts fill the circle")
a.legend(loc="upper center", bbox_to_anchor=(0.5, -0.06), fontsize=8, ncol=2)
a.set_xlim(-1.15, 1.15); a.set_ylim(-1.15, 1.15)

Ns = [2 ** j for j in range(2, 13)]
half = [min(abs(float(sp(F(k, N))) - 0.5) for k in range(N)) for N in Ns]
eighth = [min(abs(float(turn(F(k, N))[0] - turn(F(k, N))[1])) for k in range(N)) for N in Ns]
tsir = [abs(round(2 * math.sqrt(2) * N) / N - 2 * math.sqrt(2)) for N in Ns]
b.loglog(Ns, half, "o-", label="speed closest to half light speed")
b.loglog(Ns, eighth, "s-", label="turn closest to the eighth turn (|cos − sin|)")
b.loglog(Ns, tsir, "^-", label="fraction closest to 2√2 (Tsirelson)")
b.loglog(Ns, [2 / N for N in Ns], "k--", lw=1, label="2/N, the bound proved in Lean")
b.set_xlabel("denominator N")
b.set_ylabel("gap to the smooth value")
b.set_title("Smooth values are limits: the gap shrinks, never 0")
b.legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/fractions-underneath.png", dpi=130)
print("wrote figures/fractions-underneath.png")

fig, ax = plt.subplots(figsize=(7, 4.5))
ns = list(range(1, 41))
lo = [float((1 + F(1, n)) ** n) for n in ns]
hi = [float((1 + F(1, n)) ** (n + 1)) for n in ns]
ax.fill_between(ns, lo, hi, color="#d6e4f5", label="the fraction interval [low n, up n]")
ax.plot(ns, lo, "o-", ms=3, color="#1f4e8c", label="low n = (1 + 1/n)^n: n steps of the operation at dial 1/n")
ax.plot(ns, hi, "s-", ms=3, color="#c0392b", label="up n = (1 + 1/n)^(n+1)")
ax.axhline(math.e, color="k", lw=1, ls="--", label="e: the one point every interval holds (a limit)")
ax.set_xlabel("n")
ax.set_ylim(1.9, 4.1)
ax.set_title("e trapped between fractions; the gap stays under 4/n")
ax.legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/e-trapped.png", dpi=130)
print("wrote figures/e-trapped.png")
