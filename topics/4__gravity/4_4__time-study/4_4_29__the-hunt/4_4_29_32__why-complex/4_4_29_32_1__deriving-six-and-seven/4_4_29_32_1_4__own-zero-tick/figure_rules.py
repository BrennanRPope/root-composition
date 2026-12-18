"""Figure for 4.4.29.32.1.4 round 7: a reading that sends no signal is an expected value (Lean: OwnZeroTick, section J).

Two collections with the same mix, sum of v v^T = 2 I: {(1, 1), (1, -1)} and {(1, 0), (1, 0), (0, 1), (0, 1)}.
Left: the parallelogram law G(u + v) + G(u - v) = 2 G(u) + 2 G(v), which no signalling forces on any reading.
Middle: the two collections. Right: the totals of a quadratic reading, (x + y)^2, agree (4 and 4); the quartic
reading (x + y)^4 tells them apart (16 and 4), so it would signal. Saved as a 256-colour palette PNG.
Run: python3 figure_rules.py
"""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
A, B = "#7fb3d5", "#f6b26b"
pair = [(1, 1), (1, -1)]
four = [(1, 0), (1, 0), (0, 1), (0, 1)]
quad = lambda v: (v[0] + v[1]) ** 2
quart = lambda v: (v[0] + v[1]) ** 4

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
u, v = (2.0, 0.4), (0.6, 1.4)
pts = [(0, 0), u, (u[0] + v[0], u[1] + v[1]), v, (0, 0)]
ax.plot([p[0] for p in pts], [p[1] for p in pts], color="0.5", lw=1.5)
ax.annotate("", xy=(u[0] + v[0], u[1] + v[1]), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=A, lw=2.5))
ax.annotate("", xy=u, xytext=v, arrowprops=dict(arrowstyle="-|>", color=B, lw=2.5))
ax.text(1.0, 1.25, "u + v", color=A, fontsize=11); ax.text(1.62, 0.95, "u − v", color=B, fontsize=11)
ax.text(1.0, 0.0, "u", fontsize=11); ax.text(0.12, 0.75, "v", fontsize=11)
ax.text(1.3, -0.7, "G(u + v) + G(u − v) = 2 G(u) + 2 G(v)\nforced by no signal, so G is quadratic:\nan expected value",
        ha="center", fontsize=10)
ax.set_xlim(-0.3, 2.9); ax.set_ylim(-1.3, 2.1); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("the reading's one rule", fontsize=11)

ax = axes[1]
for x, y in pair:
    n = math.hypot(x, y)
    ax.annotate("", xy=(x / n, y / n), xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=A, lw=2.5))
for (x, y), off in zip(four, (0.0, 0.06, 0.0, 0.06)):
    ax.annotate("", xy=(x * 0.85 + off * y, y * 0.85 + off * x), xytext=(off * y, off * x),
                arrowprops=dict(arrowstyle="-|>", color=B, lw=2.0))
t = [k / 60 * 2 * math.pi for k in range(61)]
ax.plot([math.cos(s) for s in t], [math.sin(s) for s in t], color="0.6", ls="--", lw=1)
ax.text(0, -1.35, "same mix: Σ v vᵀ = 2 I for both", ha="center", fontsize=10, color="0.35")
ax.text(0.85, 0.95, "two values", color=A, fontsize=10); ax.text(-1.45, 0.55, "four values", color=B, fontsize=10)
ax.set_xlim(-1.6, 1.6); ax.set_ylim(-1.6, 1.4); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("two collections nothing here tells apart", fontsize=11)

ax = axes[2]
rows = [("(x + y)²\nexpected value", sum(map(quad, pair)), sum(map(quad, four))),
        ("(x + y)⁴\nquartic", sum(map(quart, pair)), sum(map(quart, four)))]
for i, (name, ta, tb) in enumerate(rows):
    ax.bar(i * 3, ta, color=A, width=0.9); ax.bar(i * 3 + 1, tb, color=B, width=0.9)
    ax.text(i * 3, ta + 0.3, str(ta), ha="center"); ax.text(i * 3 + 1, tb + 0.3, str(tb), ha="center")
ax.set_xticks([0.5, 3.5]); ax.set_xticklabels([r[0] for r in rows])
ax.text(0.5, 7.5, "equal: no signal", ha="center", fontsize=10)
ax.text(3.5, 18.0, "16 against 4:\nthe far reading shows here", ha="center", fontsize=10)
ax.set_ylim(0, 21); ax.spines[["top", "right"]].set_visible(False); ax.set_ylabel("total reading")
ax.set_title("totals over each collection", fontsize=11)

fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "reading_rules.png"))
print("wrote figures/reading_rules.png")
