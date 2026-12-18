"""Round 8 figure for 4.4.29.32.1.3: a meeting read as axiom 1's combined pick; its zero; its grouping."""
import itertools
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, ax = plt.subplots(1, 3, figsize=(15, 5.2))

# Panel 1: A (2 items) meets B (3 items) on dial k = 2: sides plus tagged pairs, 2 + 3 + 2·2·3 = 17.
a, b, k = 2, 3, 2
p = ax[0]
for i in range(a):
    p.scatter(0, i, s=160, color="tab:blue")
for j in range(b):
    p.scatter(1, j, s=160, color="tab:orange")
marks = ["o", "s"]
for t in range(k):
    for i in range(a):
        for j in range(b):
            p.scatter(2.6 + j + 0.28 * t, i + 0.28 * t, s=110, marker=marks[t], color="tab:purple" if t else "tab:green")
p.text(0, -0.9, "A alone\n(1b)", ha="center", fontsize=10)
p.text(1, -0.9, "B alone\n(1b)", ha="center", fontsize=10)
p.text(3.9, -0.9, "one of each, k = 2 kinds\n(1c)", ha="center", fontsize=10)
p.text(2.6, 3.3, "record: 2 + 3 + 2·2·3 = 17 = 2 ∘₂ 3", fontsize=11)
p.set_xlim(-0.6, 6.0); p.set_ylim(-1.5, 3.8); p.axis("off")
p.set_title("A meeting read as a combined pick")

# Panel 2: the empty cell meets B. Combined pick gives B back; pairs alone give nothing.
p = ax[1]
bs = list(range(0, 7))
p.plot(bs, [0 + x + k * 0 * x for x in bs], "o-", color="tab:green", label="combined pick: ∅ ∘ₖ B = B")
p.plot(bs, [k * 0 * x for x in bs], "s--", color="tab:red", label="pairs alone: k·0·b = 0")
p.plot(bs, [1 * 1 * x for x in bs], "^:", color="0.5", label="pairs alone, k = 1: one point, not ∅, gives B")
p.set_xlabel("size of B"); p.set_ylabel("size of the record")
p.legend(fontsize=9, loc="upper left")
p.set_title("The zero: ∅ leaves B alone only with the side picks")

# Panel 3: three cells. Both groupings list the same seven corners: k^(m-1) kinds on a corner of m cells.
p = ax[2]
pos = {"A": (0, 0), "B": (2, 0), "C": (1, 1.7)}
names = ["A", "B", "C"]
for r in range(1, 4):
    for S in itertools.combinations(names, r):
        x = sum(pos[n][0] for n in S) / r
        y = sum(pos[n][1] for n in S) / r
        lab = "".join(S).lower()
        kinds = "" if r == 1 else (" · k" if r == 2 else " · k²")
        col = ["tab:blue", "tab:green", "tab:purple"][r - 1]
        p.scatter(x, y, s=1400 if r == 1 else 1000, color=col, alpha=0.25)
        p.text(x, y, lab + kinds, ha="center", va="center", fontsize=11)
p.text(1, -0.85, "(a ∘ₖ b) ∘ₖ c = a ∘ₖ (b ∘ₖ c)\n= a + b + c + k(ab + ac + bc) + k²abc", ha="center", fontsize=10)
p.text(1, 2.35, "a triple's two kinds swap places\nbetween the groupings", ha="center", fontsize=10)
p.set_xlim(-0.7, 2.7); p.set_ylim(-1.3, 2.8); p.axis("off")
p.set_title("Grouping: the same seven corners either way")

fig.suptitle("Round 8: records are values, read from axiom 1", fontsize=13)
fig.tight_layout(rect=[0, 0, 1, 0.93])
save_small(fig, "figures/combine.png", dpi=100, bbox_inches="tight")
