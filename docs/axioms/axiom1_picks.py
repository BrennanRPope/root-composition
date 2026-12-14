# Picture for the axiom 1 proposal: a ∘ₖ b counted as picks.
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
a, b = 3, 2
fig, axes = plt.subplots(1, 2, figsize=(10, 5.2))
def grid(ax, k, title):
    ax.set_title(title, fontsize=11)
    cs = {"none": "#dddddd", "A": "#e8a33d", "B": "#4c8fd6", "AB": "#6cbf6c"}
    for i in range(a + 1):
        for j in range(b + 1):
            kind = "none" if i == 0 and j == 0 else "A" if j == 0 else "B" if i == 0 else "AB"
            if kind == "AB":
                for t in range(k):
                    ax.add_patch(Rectangle((i + 0.08 + 0.12 * t, j + 0.08 + 0.12 * t), 0.7, 0.7,
                                           facecolor=cs[kind], edgecolor="k", lw=0.8))
            else:
                ax.add_patch(Rectangle((i + 0.08, j + 0.08), 0.84, 0.84, facecolor=cs[kind],
                                       edgecolor="k", lw=0.8, hatch="//" if kind == "none" else None))
    ax.text(0.5, -0.35, "pick\nnothing", ha="center", va="top", fontsize=8)
    for i in range(1, a + 1): ax.text(i + 0.5, -0.2, f"a{i}", ha="center", va="top", fontsize=9)
    for j in range(1, b + 1): ax.text(-0.2, j + 0.5, f"b{j}", ha="right", va="center", fontsize=9)
    ax.set_xlim(-1, a + 1.6); ax.set_ylim(-1.1, b + 1.2); ax.set_aspect("equal"); ax.axis("off")
grid(axes[0], 1, "Dial 1: pick from A, from B, or one of each\n3 + 2 + 3·2 = 11 = (1+3)(1+2) − 1")
grid(axes[1], 2, "Dial 2: each 'one of each' pick in 2 kinds\n3 + 2 + 2·3·2 = 17")
fig.text(0.5, 0.02, "orange: from A only · blue: from B only · green: one of each · grey corner: 'nothing', taken away",
         ha="center", fontsize=9)
plt.tight_layout(rect=(0, 0.05, 1, 0.97)); plt.savefig("axiom1_picks.png", dpi=130)
