"""Page 9.2.5.8: the Cauchy product's staircase and the peel. Run: python3 figures.py (writes figures/, 256 colours)."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from matplotlib.patches import Rectangle

here = os.path.dirname(os.path.abspath(__file__))
N = 6
fig, axes = plt.subplots(1, 2, figsize=(10, 4.8))
for ax, peel in zip(axes, [False, True]):
    for i in range(N):
        for j in range(N):
            s = i + j
            col = "#e9eef5" if s != 4 else ("#f3c27a" if (peel and i == 0) else "#7aa7e6")
            ax.add_patch(Rectangle((i, j), 1, 1, facecolor=col, edgecolor="white", lw=2))
            if s == 4:
                ax.text(i + 0.5, j + 0.5, "f%d·g%d" % (i, j), ha="center", va="center", fontsize=8)
    ax.set_xlim(0, N); ax.set_ylim(0, N); ax.set_aspect("equal")
    ax.set_xticks([k + 0.5 for k in range(N)]); ax.set_xticklabels(["f%d" % k for k in range(N)])
    ax.set_yticks([k + 0.5 for k in range(N)]); ax.set_yticklabels(["g%d" % k for k in range(N)])
    for sp in ax.spines.values():
        sp.set_visible(False)
    if not peel:
        ax.set_title("coefficient of q⁴ in f·g: the staircase i + j = 4", fontsize=10)
    else:
        ax.add_patch(Rectangle((1, 0), N - 1, N, fill=False, edgecolor="#555555", lw=1.5, ls="--"))
        ax.set_title("peel f's constant term off: f0·g4, plus the staircase\nof (tail f)·g one step lower (dashed)", fontsize=10)
fig.tight_layout()
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
out = os.path.join(here, "figures", "staircase-and-peel.png")
save_small(fig, out, dpi=110)
print("wrote", out)
