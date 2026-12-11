"""Pictures for 9.2.5.3.10, proof golf: the pigeonhole principle in moves. Run: python3 figures.py (needs matplotlib).

pigeonhole.png
  Left: the helix with n = 3 steps per turn, the whole numbers 0 to 17 wound onto it. The three columns (seams) are
  the three holes: remainder 0, 1, 2. Four numbers, 2, 7, 11 and 15, are marked; four pigeons, three columns, so two
  of them (2 and 11, gold) stand in one column, three whole turns apart.
  Right: the same as holes: each column's pigeons stacked. Three holes hold four pigeons, so one holds two.
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, GREEN, GREY, BLUE = "#c99a06", "#1e8449", "#9aa0a6", "#2e6fb5"
n, P, TOP = 3, [2, 7, 11, 15], 17
cols = {}
for p in P:
    cols.setdefault(p % n, []).append(p)
shared = [c for c, v in cols.items() if len(v) > 1]
assert len(P) > n and shared == [2] and cols[2] == [2, 11]

fig = plt.figure(figsize=(14, 6.4))
ax = fig.add_subplot(1, 2, 1, projection="3d")
ts = [i / 40 for i in range(TOP * 40 + 1)]
ax.plot([math.cos(2 * math.pi * t / n) for t in ts], [math.sin(2 * math.pi * t / n) for t in ts],
        [t / n for t in ts], color=GREY, lw=1)
for c in range(n):
    x, y = math.cos(2 * math.pi * c / n), math.sin(2 * math.pi * c / n)
    ax.plot([x, x], [y, y], [0, TOP / n], color=GOLD if c in shared else GREY, lw=2 if c in shared else 0.8,
            ls="-" if c in shared else ":")
    ax.text(1.35 * x, 1.35 * y, -0.4, f"column {c}", fontsize=10, color=GOLD if c in shared else GREY, ha="center")
for k in range(TOP + 1):
    x, y, z = math.cos(2 * math.pi * k / n), math.sin(2 * math.pi * k / n), k / n
    if k in P:
        col = GOLD if k % n in shared else BLUE
        ax.scatter([x], [y], [z], s=120, color=col, depthshade=False)
        ax.text(x * 1.18, y * 1.18, z, str(k), fontsize=12, color=col, weight="bold")
    else:
        ax.scatter([x], [y], [z], s=10, color=GREY, depthshade=False)
ax.set_axis_off(); ax.view_init(elev=14, azim=-60)
ax.set_title("2, 7, 11, 15 wound on the 3-helix: 2 and 11 share column 2", fontsize=13)

a2 = fig.add_subplot(1, 2, 2)
for c in range(n):
    a2.add_patch(plt.Rectangle((c * 1.4, 0), 1, 2.6, facecolor="white", edgecolor=GOLD if c in shared else GREY,
                               lw=2.5 if c in shared else 1.2))
    a2.text(c * 1.4 + 0.5, -0.35, f"hole {c}\n(remainder {c})", ha="center", va="top", fontsize=11)
    for j, p in enumerate(cols.get(c, [])):
        a2.add_patch(plt.Circle((c * 1.4 + 0.5, 0.5 + j * 1.0), 0.36, color=GOLD if c in shared else BLUE))
        a2.text(c * 1.4 + 0.5, 0.5 + j * 1.0, str(p), ha="center", va="center", fontsize=13, color="white",
                weight="bold")
a2.text(2 * 1.4 + 0.5, 3.0, "11 − 2 = 9 = 3 turns", ha="center", fontsize=12, color=GOLD)
a2.set_xlim(-0.4, 4.2); a2.set_ylim(-1.3, 3.5); a2.set_aspect("equal"); a2.axis("off")
a2.set_title("4 pigeons, 3 holes: one hole holds two", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "pigeonhole.png", dpi=110)
print("columns:", {c: cols.get(c, []) for c in range(n)})
print("shared column:", shared[0], "holds", cols[shared[0]], "difference", cols[2][1] - cols[2][0], "= 3 turns of 3")
print("wrote pigeonhole.png")
