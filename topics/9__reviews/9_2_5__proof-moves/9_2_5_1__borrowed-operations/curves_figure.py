"""Picture for hull, push and bisect (9.2.5.1). Run: python3 curves_figure.py (matplotlib, numpy).

figures/curves.png, three panels:
  hull: a quadratic Bézier curve and its three control points, all above a floor; the curve stays above the floor
        (hull_bezier_below), Brennan's "curve never goes below a certain length".
  push: a loop of 12 points once round a circle, and the same loop pushed through z -> z^2; the unwrapped angle
        climbs one full turn, then two (turnSum 64 -> 128 in Lean).
  bisect: x^3 - 2 sampled at x = i/8; halving the interval [0, 2] keeps the half with the sign change and lands
        on 1.25 < cube root of 2 < 1.375 (crossAt ... = 10 in Lean).
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
(HERE / "figures").mkdir(exist_ok=True)
fig, ax = plt.subplots(1, 3, figsize=(14, 4.6))

# hull
P = np.array([[0, 2.0], [1.2, 1.1], [3, 3.0]])
t = np.linspace(0, 1, 200)[:, None]
B = (1 - t) ** 2 * P[0] + 2 * t * (1 - t) * P[1] + t ** 2 * P[2]
A = ax[0]
A.fill(P[:, 0], P[:, 1], color="C0", alpha=0.12)
A.plot(P[:, 0], P[:, 1], "o--", color="C0", alpha=0.6, label="control points")
A.plot(B[:, 0], B[:, 1], color="C1", lw=2.5, label="Bézier curve")
A.axhline(1.0, color="C3", ls="-", lw=1.2, label="floor M = 1")
A.legend(loc="upper left", fontsize=9)
A.set_title("hull: the curve stays in its control points' band")
A.set_ylim(0.5, 3.4)
lowest = B[:, 1].min()

# push
pts = np.array([0, 5, 11, 16, 21, 27, 32, 37, 43, 48, 53, 59])
def unwrap_turns(angles, p):
    steps = [((angles[(i + 1) % len(angles)] - angles[i] + p // 2) % p) - p // 2 for i in range(len(angles))]
    return np.concatenate([[0], np.cumsum(steps)])
C1 = ax[1]
u1 = unwrap_turns(pts, 64) / 64
u2 = unwrap_turns(2 * pts, 64) / 64
C1.plot(range(13), u1, "o-", label="loop: 1 turn")
C1.plot(range(13), u2, "s-", label="pushed through z²: 2 turns")
C1.set_xlabel("point along the loop"); C1.set_ylabel("turns so far (unwrapped)")
C1.legend(loc="upper left", fontsize=9)
C1.set_title("push: through zᵐ the turn count times m")

# bisect
D = ax[2]
f = lambda x: x ** 3 - 2
X = np.linspace(0, 2, 200)
D.plot(X, f(X), color="C0")
D.axhline(0, color="k", lw=0.5)
i = np.arange(17)
D.plot(i / 8, f(i / 8), ".", color="gray")
lo, hi, level = 0, 16, 0
while hi > lo + 1:
    D.plot([lo / 8, hi / 8], [-2.4 - 0.35 * level] * 2, color="C2", lw=4, alpha=0.8)
    mid = (lo + hi) // 2
    if mid ** 3 <= 1024:
        lo = mid
    else:
        hi = mid
    level += 1
D.plot([lo / 8, hi / 8], [-2.4 - 0.35 * level] * 2, color="C3", lw=4)
D.set_title("bisect: halve, keep the sign change")
D.text(0.05, 4.5, "bars: the interval after each halving", fontsize=9, color="C2")
fig.tight_layout()
fig.savefig(HERE / "figures" / "curves.png", dpi=110)
print("hull: lowest point of the curve", round(lowest, 4), ">= floor 1:", lowest >= 1)
print("push: turn counts", u1[-1], u2[-1])
print("bisect: crossing between", lo / 8, "and", hi / 8, "| index", lo)
