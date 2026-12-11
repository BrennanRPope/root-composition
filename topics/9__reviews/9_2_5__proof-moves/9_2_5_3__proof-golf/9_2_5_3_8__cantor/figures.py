"""Pictures for 9.2.5.3.8, proof golf: Cantor's diagonal in moves. Run: python3 figures.py (needs matplotlib).

cantor.png
  Left: a table of 0/1 sequences, one row per index (any table will do; this one is fixed so the picture repeats).
  The diagonal (gold) is read off and every bit flipped; the flipped diagonal (bottom row) differs from row a at
  column a (red ring), so it is no row of the table.
  Right: the flip a -> 1 - a is the operation on dial -2 with 1 (a + 1 - 2a). It is the mirror about 1/2: 0 and 1
  swap places, and the only point it keeps is 1/2, which is not a whole number. So it moves every bit.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"
N = 8
rows = [[(r * 37 + c * 11 + r * c) % 3 % 2 for c in range(N)] for r in range(N)]
diag = [rows[i][i] for i in range(N)]
flip = [1 + d - 2 * d * 1 for d in diag]          # d ◯[-2] 1 = d + 1 - 2d = 1 - d
assert all(flip[i] != rows[i][i] for i in range(N)) and all(flip != r for r in rows)

fig, (a1, a2) = plt.subplots(1, 2, figsize=(14, 6.2), gridspec_kw={"width_ratios": [1.15, 1]})
for r in range(N):
    for c in range(N):
        on = r == c
        a1.add_patch(plt.Rectangle((c, -r), 1, 1, facecolor=GOLD if on else ("#e8f4ec" if rows[r][c] else "white"),
                                   edgecolor=GREY, alpha=0.9 if on else 1))
        a1.text(c + 0.5, -r + 0.5, str(rows[r][c]), ha="center", va="center", fontsize=13,
                color="white" if on else "black", weight="bold" if on else "normal")
    a1.text(-0.3, -r + 0.5, f"row {r}", ha="right", va="center", fontsize=11, color=GREY)
for c in range(N):
    a1.text(c + 0.5, 1.25, str(c), ha="center", fontsize=11, color=GREY)
    a1.add_patch(plt.Rectangle((c, -N - 0.6), 1, 1, facecolor=GREEN, edgecolor=GREY))
    a1.text(c + 0.5, -N - 0.1, str(flip[c]), ha="center", va="center", fontsize=13, color="white", weight="bold")
    a1.annotate("", (c + 0.5, -N + 0.45), (c + 0.5, -c + 0.05),
                arrowprops=dict(arrowstyle="->", color=GOLD, lw=0.8, alpha=0.5))
a1.text(-0.3, -N - 0.1, "flipped\ndiagonal", ha="right", va="center", fontsize=11, color=GREEN)
a1.set_xlim(-2.2, N + 0.2); a1.set_ylim(-N - 0.9, 1.8); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("flip the diagonal: the new row differs from row a at column a", fontsize=13)

a2.plot([-1.6, 2.6], [0, 0], color=GREY, lw=1)
for x in (-1, 0, 1, 2):
    a2.plot(x, 0, "o", color=GREEN if x in (0, 1) else GREY, ms=11)
    a2.text(x, -0.22, str(x), ha="center", fontsize=13)
a2.plot([0.5, 0.5], [-0.6, 0.9], color=RED, ls="--", lw=1.2)
a2.text(0.5, 1.0, "mirror at 1/2\n(not a whole number)", ha="center", fontsize=12, color=RED)
for x in (-1, 0):
    a2.annotate("", (1 - x, 0.12), (x, 0.12),
                arrowprops=dict(arrowstyle="<->", color=GOLD, lw=1.4, connectionstyle="arc3,rad=-0.5"))
a2.text(0.5, -0.65, "flip: a ↦ a + 1 + (−2)·a·1 = 1 − a  (the operation, dial −2)", ha="center", fontsize=13)
a2.set_xlim(-2, 3); a2.set_ylim(-0.9, 1.4); a2.axis("off")
a2.set_title("the flip is the operation on dial −2: it moves every whole number", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "cantor.png", dpi=110)
print("diagonal:", diag)
print("flipped: ", flip)
print("differs from every row at its own column:", all(flip[i] != rows[i][i] for i in range(N)))
print("wrote cantor.png")
