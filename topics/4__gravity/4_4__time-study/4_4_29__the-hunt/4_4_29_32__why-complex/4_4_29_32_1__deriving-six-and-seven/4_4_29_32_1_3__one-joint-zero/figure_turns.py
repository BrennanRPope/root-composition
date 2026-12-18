"""Round 14 figure for 4.4.29.32.1.3: a record turns the way its cells do; a conjugating placement turns backwards."""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small


def turn(z, ang):
    c, s = math.cos(ang), math.sin(ang)
    return (c * z[0] - s * z[1], s * z[0] + c * z[1])


def arrow(ax, z, colour, label, ls="-"):
    ax.annotate("", xy=z, xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=colour, lw=2.2, ls=ls))
    ax.text(z[0] * 1.12, z[1] * 1.12, label, color=colour, ha="center", va="center", fontsize=10)


A = (math.cos(0.3), math.sin(0.3))
B = (math.cos(0.5), math.sin(0.5))
q = math.pi / 2
fig, axs = plt.subplots(1, 3, figsize=(15, 5.2))
for ax in axs:
    ax.set_xlim(-1.5, 1.5); ax.set_ylim(-1.5, 1.5); ax.set_aspect("equal")
    ax.axhline(0, color="0.8", lw=0.8); ax.axvline(0, color="0.8", lw=0.8); ax.set_xticks([]); ax.set_yticks([])

# Panel 1: the record's A-columns before the turn: A scaled by each part of B.
ax = axs[0]
arrow(ax, A, "tab:blue", "A")
arrow(ax, (A[0] * B[0] * 0.6, A[1] * B[0] * 0.6), "tab:purple", "A·y₁ (pair corner)")
ax.set_title("Before: the record's corners that hold A's parts\n(A scaled by each part of B)", fontsize=11)

# Panel 2: turn A by i; every corner holding A's parts turns by the same quarter turn.
ax = axs[1]
At = turn(A, q)
arrow(ax, A, "0.6", "A")
arrow(ax, At, "tab:blue", "iA")
arrow(ax, (At[0] * B[0] * 0.6, At[1] * B[0] * 0.6), "tab:purple", "iA·y₁")
ax.annotate("", xy=turn((0.45, 0), 0.3 + q * 0.8), xytext=(0.45 * math.cos(0.3), 0.45 * math.sin(0.3)), arrowprops=dict(arrowstyle="->", color="tab:green", connectionstyle="arc3,rad=0.4"))
ax.set_title("Turn A by i: the record's A corners turn\nthe same quarter turn (record_turns_with_cell)", fontsize=11)

# Panel 3: miss, a placement that conjugates B: turning B by i turns its corners by -i.
ax = axs[2]
Bt = turn(B, q)
Bc = (Bt[0], -Bt[1])
arrow(ax, B, "0.6", "B")
arrow(ax, Bt, "tab:orange", "iB")
arrow(ax, (B[0], -B[1]), "tab:pink", "conj(B)", ls="--")
arrow(ax, Bc, "tab:red", "conj(iB)")
ax.set_title("Miss: a conjugating placement records\nthe turn of B backwards (−i instead of i)", fontsize=11)

fig.suptitle("Round 14: a meeting picks items without changing them, so a record turns the way its cells do", fontsize=12)
fig.tight_layout(rect=[0, 0, 1, 0.92])
save_small(fig, pathlib.Path(__file__).with_name("figures") / "turns.png")
