"""Pictures for 9.2.5.3.12, proof golf: AM–GM for n numbers in moves. Run: python3 figures.py (needs matplotlib).

am-gm.png
  Left: a 2 × 8 rectangle and a 5 × 5 square have the same perimeter (the same mean side, 5), and the square holds more
  (16 against 25). Right: the move behind the proof. The curve y = t³ sits above its tangent line at the old mean a.
  For the numbers 2, 8 and then x = 2 joining: the old mean is a = 5, the new mean is b = 4, and the tangent at a,
  read at b, is a²·x = 50, under b³ = 64. The gap is what the move proves is never negative.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path
from fractions import Fraction as Fr

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY, BLUE = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6", "#2e6fb5"

def mean(l): return Fr(sum(l), len(l))
def prod(l):
    p = 1
    for v in l: p *= v
    return p

# exact checks: AM–GM and the tangent identity on small lists
for l in ([1, 2, 6], [2, 8], [2, 8, 2], [3, 3, 3, 3], [0, 5, 7], [1, 4, 9, 16]):
    assert prod(l) <= mean(l) ** len(l)
for t in ([2, 8], [1, 2, 6], [0, 5]):
    for x in (0, 1, 2, 7):
        n, a, b = len(t), mean(t), mean([x] + t)
        assert (n + 1) * b - n * a == x
        assert a ** n * x <= b ** (n + 1)

fig, (ax, bx) = plt.subplots(1, 2, figsize=(12, 5.4))
ax.add_patch(plt.Rectangle((0, 0), 8, 2, facecolor="#e8f4ec", edgecolor=GREEN, lw=2))
ax.text(4, 1, "2 × 8 = 16", ha="center", va="center", fontsize=13, color=GREEN)
ax.add_patch(plt.Rectangle((1.5, 3), 5, 5, facecolor="#fbf3dc", edgecolor=GOLD, lw=2))
ax.text(4, 5.5, "5 × 5 = 25", ha="center", va="center", fontsize=13, color=GOLD)
ax.text(4, -0.9, "same perimeter, same mean side 5: the square holds the most", ha="center", fontsize=10.5, color=GREY)
ax.set_xlim(-0.5, 8.5); ax.set_ylim(-1.4, 8.6); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("product ≤ mean to the power: 2·8 ≤ 5²", fontsize=13)

a, b, x = 5.0, 4.0, 2.0
ts = [i / 50 for i in range(0, 351)]
bx.plot(ts, [t ** 3 for t in ts], color=BLUE, lw=2.2, label="y = t³")
tan = lambda t: a ** 3 + 3 * a ** 2 * (t - a)
bx.plot(ts, [tan(t) for t in ts], color=GREEN, lw=1.8, ls="--", label="tangent at the old mean a = 5")
bx.plot([a], [a ** 3], "o", color=GREEN)
bx.plot([b, b], [tan(b), b ** 3], color=RED, lw=3)
bx.plot([b], [tan(b)], "o", color=GREEN); bx.plot([b], [b ** 3], "o", color=BLUE)
bx.annotate("tangent at b: a²·x = 25·2 = 50", (b, tan(b)), (0.4, 20), fontsize=10.5, color=GREEN,
            arrowprops=dict(arrowstyle="->", color=GREEN))
bx.annotate("curve at b: b³ = 64", (b, b ** 3), (0.4, 110), fontsize=10.5, color=BLUE,
            arrowprops=dict(arrowstyle="->", color=BLUE))
bx.text(b + 0.12, (tan(b) + b ** 3) / 2, "gap ≥ 0", color=RED, fontsize=11, va="center")
bx.set_xlim(0, 7); bx.set_ylim(-60, 200)
bx.set_xlabel("t"); bx.legend(loc="upper left", fontsize=9.5, frameon=False)
bx.set_title("x = 2 joins 2, 8: mean moves 5 → 4, and 2·8·2 = 32 ≤ 50 ≤ 64", fontsize=11.5)
fig.tight_layout()
fig.savefig(OUT / "am-gm.png", dpi=110)
print("AM–GM holds on the sample lists; (n+1)·b − n·a = x and a^n·x ≤ b^(n+1) on the samples")
print("picture: 2·8 = 16 ≤ 25; x = 2 joins: a = 5, b = 4, a²x = 50 ≤ 64, product 32")
print("wrote am-gm.png")
