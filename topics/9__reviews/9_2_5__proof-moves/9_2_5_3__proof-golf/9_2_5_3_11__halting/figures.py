"""Pictures for 9.2.5.3.11, proof golf: the halting problem in moves. Run: python3 figures.py (needs matplotlib).

halting.png
  A table of programs: row p, column q, H when program p halts on input q and L when it loops forever (any table will
  do; this one is fixed so the picture repeats). A checker that filled it in correctly would let us build the contrary
  program d: on input q it does the opposite of the diagonal entry (q on q). d's row is the flipped diagonal, so it
  differs from every row at that row's own column, and d's own entry would have to be its own opposite.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"
N = 6
tab = [[(r * 7 + c * 2 + r * c) % 5 % 2 for c in range(N)] for r in range(N)]   # 1 = halts, 0 = loops
diag = [tab[i][i] for i in range(N)]
contrary = [1 - x for x in diag]
assert all(contrary != row for row in tab)
lab = {1: "H", 0: "L"}

fig, ax = plt.subplots(figsize=(9.5, 6.6))
for r in range(N):
    for c in range(N):
        on = r == c
        ax.add_patch(plt.Rectangle((c, -r), 1, 1, facecolor=GOLD if on else ("#e8f4ec" if tab[r][c] else "#f4f4f4"),
                                   edgecolor=GREY))
        ax.text(c + 0.5, -r + 0.5, lab[tab[r][c]], ha="center", va="center", fontsize=13,
                color="white" if on else "black", weight="bold" if on else "normal")
    ax.text(-0.3, -r + 0.5, f"program {r}", ha="right", va="center", fontsize=11, color=GREY)
    ax.add_patch(plt.Rectangle((N + 0.3, -r), 1, 1, facecolor="white", edgecolor=GREY, ls=":"))
for c in range(N):
    ax.text(c + 0.5, 1.2, f"input {c}", ha="center", fontsize=10, color=GREY)
    ax.add_patch(plt.Rectangle((c, -N - 0.4), 1, 1, facecolor=GREEN, edgecolor=GREY))
    ax.text(c + 0.5, -N + 0.1, lab[contrary[c]], ha="center", va="center", fontsize=13, color="white", weight="bold")
ax.text(N + 0.8, 1.2, "input d", ha="center", fontsize=10, color=RED, weight="bold")
ax.add_patch(plt.Rectangle((N + 0.3, -N - 0.4), 1, 1, facecolor="white", edgecolor=RED, lw=2.5))
ax.text(N + 0.8, -N + 0.1, "?", ha="center", va="center", fontsize=16, color=RED, weight="bold")
ax.text(-0.3, -N + 0.1, "contrary d", ha="right", va="center", fontsize=11, color=RED, weight="bold")
ax.text(N / 2 + 0.5, -N - 1.1, "d does the opposite of the gold diagonal; on its own input it would halt exactly when it loops",
        ha="center", fontsize=10.5, color=GREY)
ax.set_xlim(-2.2, N + 1.6); ax.set_ylim(-N - 1.4, 1.7); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("H = halts, L = loops forever: the contrary program is no row", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "halting.png", dpi=110)
print("diagonal:", "".join(lab[x] for x in diag))
print("contrary:", "".join(lab[x] for x in contrary))
print("contrary is no row:", all(contrary != row for row in tab))
print("wrote halting.png")
