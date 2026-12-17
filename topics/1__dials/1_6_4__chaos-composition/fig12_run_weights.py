"""Figure 12 (Dec 15, 2026): a composite is a weighted average of the start point and the centres.
Maps A (slope 1/2) and A' (slope 1/3) share centre a; B (slope 1/2) has centre b.
Composite f_w = f_w1 o f_w2 o ... ; the letter at position j adds (stretch before it)*(1 - slope) to its centre's weight."""
from fractions import Fraction as F
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

MAPS = {"A": (F(1, 2), "a"), "A′": (F(1, 3), "a"), "B": (F(1, 2), "b")}
WORDS = [("A A′ B A", "runs [A A′][B][A]"), ("A′ A B A", "swap inside a run: same map"),
         ("A B A′ A", "move a letter across a boundary: new map")]
COL = {"a": "#3b6fb6", "b": "#e08a2c", "x": "#9a9a9a"}

def weights(word):
    S, W, runs = F(1), {"a": F(0), "b": F(0)}, []
    for letter in word.split():
        s, c = MAPS[letter]
        if runs and runs[-1][0] == c:
            runs[-1][2] = S * s
        else:
            runs.append([c, S, S * s])
        W[c] += S * (1 - s); S *= s
    return S, W, runs

fig, ax = plt.subplots(figsize=(8, 3.2))
for row, (word, note) in enumerate(WORDS):
    y = len(WORDS) - 1 - row
    S, W, runs = weights(word)
    left = F(0)
    for c, before, after in runs:            # one segment per run, width = before - after
        ax.barh(y, float(before - after), left=float(left), color=COL[c], edgecolor="white", height=0.55)
        ax.text(float(left + (before - after) / 2), y, f"→{c}\n{before - after}", ha="center", va="center",
                color="white", fontsize=8)
        left += before - after
    ax.barh(y, float(S), left=float(left), color=COL["x"], edgecolor="white", height=0.55)
    ax.text(float(left + S / 2), y, f"x\n{S}", ha="center", va="center", color="white", fontsize=7)
    ax.text(-0.02, y, word, ha="right", va="center", fontsize=10)
    ax.text(1.02, y, f"a: {W['a']}, b: {W['b']}\n{note}", ha="left", va="center", fontsize=8)
ax.set_xlim(0, 1); ax.set_ylim(-0.6, len(WORDS) - 0.4)
ax.set_yticks([]); ax.set_xlabel("weight (all weights add to 1)")
ax.set_title("Each run toward a centre adds one weight: stretch before the run − stretch after it", fontsize=10)
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
fig.tight_layout()
fig.savefig("figures/fig12-run-weights.png", dpi=110, bbox_inches="tight")
