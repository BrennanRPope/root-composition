"""Round 13 figure for 4.4.29.32.1.3: two complex cells (two parts each) met by the combined pick, seen through the lift."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

rows = ["1", "k·x₁", "k·x₂"]
cols = ["1", "k·y₁", "k·y₂"]
fig, ax = plt.subplots(1, 2, figsize=(13, 5.2), gridspec_kw={"width_ratios": [1, 1.1]})
p = ax[0]
colour = {(0, 0): "0.85", "A": "tab:blue", "B": "tab:orange", "AB": "tab:purple"}
for i in range(3):
    for j in range(3):
        if i == 0 and j == 0:
            c, lab = "0.85", "1\nnothing picked"
        elif i == 0:
            c, lab = "tab:orange", f"k·y{'₁₂'[j-1]}\nB alone"
        elif j == 0:
            c, lab = "tab:blue", f"k·x{'₁₂'[i-1]}\nA alone"
        else:
            c, lab = "tab:purple", f"k²·x{'₁₂'[i-1]}y{'₁₂'[j-1]}\npair"
        p.add_patch(Rectangle((j, 2 - i), 1, 1, color=c, alpha=0.3))
        p.text(j + 0.5, 2.5 - i, lab, ha="center", va="center", fontsize=10)
for j, t in enumerate(cols):
    p.text(j + 0.5, 3.15, t, ha="center", fontsize=11)
for i, t in enumerate(rows):
    p.text(-0.15, 2.5 - i, t, ha="right", va="center", fontsize=11)
p.set_xlim(-0.8, 3.1); p.set_ylim(-0.1, 3.5); p.axis("off"); p.set_aspect("equal")
p.set_title("1 + k·(record) = (1 + k·x) ⊗ (1 + k·y)")

q = ax[1]
q.axis("off")
lines = [
    ("Two complex cells, x = x₁ + x₂ i and y = y₁ + y₂ i, met by the combined pick:", "k"),
    ("", "k"),
    ("record parts: x₁, x₂ (A alone), y₁, y₂ (B alone),", "k"),
    ("and x₁y₁, x₁y₂, x₂y₁, x₂y₂ in each of k kinds (pairs)", "tab:purple"),
    ("", "k"),
    ("the purple corner is axiom 7's four-product record (C120)", "tab:purple"),
    ("the empty cell gives back the other cell's parts", "k"),
    ("three cells group, part by part", "k"),
    ("", "k"),
    ("not a complex number: the product x·y is one mix", "tab:red"),
    ("of the four (round 3), so 'same set' means same kind,", "tab:red"),
    ("a cell with more parts, not the same two parts", "tab:red"),
]
for n, (t, c) in enumerate(lines):
    q.text(0, 1 - n * 0.075, t, fontsize=11, color=c, va="top")
q.set_title("What the record holds")
fig.suptitle("Round 13, complex case: the record is the tensor product of the lifted cells", fontsize=13)
fig.tight_layout(rect=[0, 0, 1, 0.93])
save_small(fig, "figures/combine_parts.png", dpi=100, bbox_inches="tight")
