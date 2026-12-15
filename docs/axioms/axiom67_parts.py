# Picture for the axioms 6 and 7 proposal: a pull is a meeting (6); records are values (7a);
# meeting nothing changes nothing (7b); and what follows from them with axiom 2b.
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
fig, axes = plt.subplots(1, 4, figsize=(15, 4.2))
BLUE, GREY, ORANGE = "#2a6fdb", "#999999", "#d0661a"
def frame(ax, title):
    ax.set_xlim(-0.5, 3.5); ax.set_ylim(-1.3, 1.6); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=11)
def cell(ax, x, y, label, color=BLUE, w=0.7):
    ax.add_patch(FancyBboxPatch((x - w/2, y - 0.3), w, 0.6, boxstyle="round,pad=0.05", fc="white", ec=color, lw=2))
    ax.text(x, y, label, ha="center", va="center", fontsize=13, color=color)
def arrow(ax, a, b, color=GREY):
    ax.annotate("", xy=b, xytext=a, arrowprops=dict(arrowstyle="->", color=color, lw=2))

ax = axes[0]; frame(ax, "6  a pull is a meeting\n(the pull on a cell is it meeting its neighbours)")
cell(ax, 0, 1, "left"); cell(ax, 1.5, 1, "cell"); cell(ax, 3, 1, "right")
arrow(ax, (0.4, 0.75), (1.2, 0.15)); arrow(ax, (2.6, 0.75), (1.8, 0.15)); arrow(ax, (1.5, 0.65), (1.5, 0.2))
cell(ax, 1.5, -0.2, "meet", ORANGE, w=0.9)
arrow(ax, (1.5, -0.55), (1.5, -1.05), ORANGE); ax.text(1.5, -1.2, "next tick", ha="center", fontsize=10, color=ORANGE)

ax = axes[1]; frame(ax, "7a  records are values\n(a meeting's record is a value of the same kind)")
cell(ax, 0.5, 1, "a"); cell(ax, 2.5, 1, "b")
arrow(ax, (0.8, 0.65), (1.3, 0.05)); arrow(ax, (2.2, 0.65), (1.7, 0.05))
cell(ax, 1.5, -0.25, "a meet b", BLUE, w=1.3)
ax.text(1.5, -1.0, "one set, one zero each", ha="center", fontsize=10, color=GREY)

ax = axes[2]; frame(ax, "7b  meeting nothing changes nothing\n(like a \u2218 0 = a)")
cell(ax, 0.5, 1, "a"); cell(ax, 2.5, 1, "empty", GREY, w=0.9)
arrow(ax, (0.8, 0.65), (1.3, 0.05)); arrow(ax, (2.2, 0.65), (1.7, 0.05))
cell(ax, 1.5, -0.25, "a", BLUE)
ax.text(1.5, -1.0, "= meetings group + lose nothing", ha="center", fontsize=10, color=GREY)

ax = axes[3]; frame(ax, "what follows (proved, not assumed)\nwith axiom 2b, own zero")
for y, t in ((1.1, "turns are multiplications  (2b)"), (0.45, "a tick is one of those turns  (2b + 6)"),
             (-0.2, "two cells combine as a product  (2b + 7a + 7b)"), (-0.85, "complex values  (C82)")):
    ax.text(-0.3, y, "\u2713 " + t, ha="left", va="center", fontsize=11, color="#2e7d32")
plt.tight_layout(); plt.savefig("axiom67_parts.png", dpi=130)
