"""Round 15 figure for 4.4.29.32.1.3: a meeting's record keeps both cells; the size placement loses the sign; the
count, one number, loses a cell at the value that absorbs everything on its dial."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axs = plt.subplots(1, 3, figsize=(15, 5.2))

# Panel 1: the record's corners for cells (1, 1) and for both flipped (-1, -1).
ax = axs[0]
corners = ["A alone", "B alone", "pair A·B"]
before = [1, 1, 1]
flipped = [-1, -1, 1]
xs = range(len(corners))
ax.bar([x - 0.18 for x in xs], before, width=0.34, color="tab:blue", label="cells 1, 1")
ax.bar([x + 0.18 for x in xs], flipped, width=0.34, color="tab:orange", label="both flipped, −1, −1")
ax.axhline(0, color="0.5", lw=0.8)
ax.set_xticks(list(xs)); ax.set_xticklabels(corners); ax.set_ylim(-1.5, 1.5)
ax.legend(loc="lower left", fontsize=9)
ax.set_title("The record keeps both cells: the side corners\nsee the flip the pair corner misses", fontsize=11)

# Panel 2: the placement. The pick places a value as itself (one to one); the size map folds the sign away.
ax = axs[1]
t = [x / 10 for x in range(-15, 16)]
ax.plot(t, t, color="tab:blue", lw=2.2, label="pick: ρ(a) = a, one to one")
ax.plot(t, [abs(x) for x in t], color="tab:red", lw=2, ls="--", label="size map: ρ(a) = |a|, loses the sign")
ax.plot([-1, 1], [1, 1], "o", color="tab:red")
ax.axhline(0, color="0.8", lw=0.8); ax.axvline(0, color="0.8", lw=0.8)
ax.set_xlabel("a"); ax.set_ylabel("placement ρ(a)")
ax.legend(loc="lower right", fontsize=9)
ax.set_title("The pick places a value as itself; the size map\ngroups but sends −1 and 1 to the same mark", fontsize=11)

# Panel 3: the count a ∘₁ b as a line in a, for several b; slope 1 + b, flat at b = -1.
ax = axs[2]
a = [x / 10 for x in range(-20, 21)]
for b, c in [(1, "tab:green"), (0, "tab:blue"), (-0.5, "tab:purple"), (-1, "tab:red")]:
    ax.plot(a, [x + b + x * b for x in a], color=c, lw=2.4 if b == -1 else 1.6, label=f"b = {b}: slope {1 + b:g}")
ax.plot([0, 1], [-1, -1], "o", color="tab:red")
ax.axhline(0, color="0.8", lw=0.8); ax.axvline(0, color="0.8", lw=0.8)
ax.set_ylim(-3, 4); ax.set_xlabel("a"); ax.set_ylabel("count a ∘₁ b")
ax.legend(loc="upper left", fontsize=9)
ax.set_title("Bound: the count, one number, forgets a\nwhere the slope 1 + k·b is 0 (b = −1 on dial 1)", fontsize=11)

fig.suptitle("Round 15: a meeting picks items as they are, so its record loses nothing; only its count can", fontsize=12)
fig.tight_layout(rect=[0, 0, 1, 0.92])
save_small(fig, pathlib.Path(__file__).with_name("figures") / "keeps.png")
