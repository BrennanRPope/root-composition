"""Pictures for 9.2.5.3.3, proof golf hole four: the Chinese remainder theorem. Run: python3 figures.py (needs
matplotlib).

crt_turnings.png (m = 3, n = 5)
  Left, the two turnings: walk 0, 1, 2, ... and keep its place on a 3-step turn (row) and a 5-step turn (column).
  The walk winds diagonally round the 3 × 5 grid (a torus: the edges wrap) and fills all 15 cells before it repeats,
  because 3 and 5 share no factor.
  Right, the lone steps: 10 is one notch on the 3-turn and whole turns on the 5-turn; 6 is the other way round. The
  place (2, 3) is 2 lone steps of the first kind plus 3 of the second, 2·10 + 3·6 = 38, which is 8 mod 15.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GREEN, GREY, BLUE, GOLD, RED = "#1e8449", "#9aa0a6", "#2e86c1", "#c99a06", "#c0392b"
M, N = 3, 5

fig, (a1, a2) = plt.subplots(1, 2, figsize=(14, 5.4), gridspec_kw={"width_ratios": [1.15, 1]})

# Left: the walk on the 3 x 5 torus grid
special = {10: GOLD, 6: BLUE, 8: GREEN}
for x in range(M * N):
    r, c = x % M, x % N
    col = special.get(x, "white")
    a1.add_patch(plt.Rectangle((c, M - 1 - r), 1, 1, fc=col, ec=GREY, alpha=0.35 if x in special else 1))
    a1.text(c + 0.5, M - 1 - r + 0.5, str(x), ha="center", va="center", fontsize=15)
for x in range(M * N - 1):
    r0, c0, r1, c1 = x % M, x % N, (x + 1) % M, (x + 1) % N
    if c1 == c0 + 1 and r1 == r0 + 1:
        a1.annotate("", (c1 + 0.3, M - 1 - r1 + 0.7), (c0 + 0.7, M - 1 - r0 + 0.3),
                    arrowprops=dict(arrowstyle="->", color=GREY, lw=1))
a1.set_xlim(-0.6, N); a1.set_ylim(-0.4, M + 0.2); a1.set_aspect("equal"); a1.axis("off")
for c in range(N):
    a1.text(c + 0.5, -0.25, f"{c}", ha="center", fontsize=11, color=GREY)
for r in range(M):
    a1.text(-0.3, M - 1 - r + 0.5, f"{r}", va="center", fontsize=11, color=GREY)
a1.text(N / 2, -0.55 + 0.1, "place on the 5-step turn", ha="center", fontsize=10, color=GREY)
a1.set_title("Two turnings: 0 to 14 fill the 3 × 5 grid once each", fontsize=13)

# Right: two clocks and the lone steps
def clock(ax, cx, k, label, marks):
    th = np.linspace(0, 2 * np.pi, 200)
    ax.plot(cx + np.cos(th), np.sin(th), color=GREY, lw=1)
    for j in range(k):
        a = np.pi / 2 - 2 * np.pi * j / k
        ax.plot(cx + np.cos(a), np.sin(a), "o", color=GREY, ms=5)
        ax.text(cx + 1.22 * np.cos(a), 1.22 * np.sin(a), str(j), ha="center", va="center", fontsize=10, color=GREY)
    for pos, colr, txt, dy in marks:
        a = np.pi / 2 - 2 * np.pi * pos / k
        ax.plot(cx + np.cos(a), np.sin(a), "o", color=colr, ms=12, alpha=0.8)
    ax.text(cx, -1.6, label, ha="center", fontsize=12)

clock(a2, 0, M, "3-step turn", [(10 % M, GOLD, "", 0), (6 % M, BLUE, "", 0)])
clock(a2, 3, N, "5-step turn", [(10 % N, GOLD, "", 0), (6 % N, BLUE, "", 0)])
a2.text(1.5, 1.75, "10: one notch on 3, whole turns on 5", ha="center", color=GOLD, fontsize=12)
a2.text(1.5, 1.45, "6: whole turns on 3, one notch on 5", ha="center", color=BLUE, fontsize=12)
a2.text(1.5, -2.15, "place (2, 3): 2·10 + 3·6 = 38 ≡ 8 (mod 15)", ha="center", color=GREEN, fontsize=13)
a2.set_xlim(-1.6, 4.6); a2.set_ylim(-2.4, 2.0); a2.set_aspect("equal"); a2.axis("off")
a2.set_title("The lone steps", fontsize=13)

assert (10 % 3, 10 % 5, 6 % 3, 6 % 5, 38 % 15) == (1, 0, 0, 1, 8)
fig.tight_layout()
fig.savefig(OUT / "crt_turnings.png", dpi=110)
print("wrote crt_turnings.png")
