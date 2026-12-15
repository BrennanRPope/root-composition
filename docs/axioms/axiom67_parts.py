# Picture for axioms 6 and 7: a pull is a meeting (6); records are values (7a); meetings group (7b);
# meetings lose nothing (7c); and what follows from them with axiom 2b.
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
fig, axes = plt.subplots(1, 5, figsize=(19, 4.2))
BLUE, GREY, ORANGE, GREEN = "#2a6fdb", "#999999", "#d0661a", "#2e7d32"
def frame(ax, title):
    ax.set_xlim(-0.5, 3.5); ax.set_ylim(-1.3, 1.6); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=11)
def cell(ax, x, y, label, color=BLUE, w=0.7):
    ax.add_patch(FancyBboxPatch((x - w/2, y - 0.3), w, 0.6, boxstyle="round,pad=0.05", fc="white", ec=color, lw=2))
    ax.text(x, y, label, ha="center", va="center", fontsize=13, color=color)
def arrow(ax, a, b, color=GREY):
    ax.annotate("", xy=b, xytext=a, arrowprops=dict(arrowstyle="->", color=color, lw=2))

ax = axes[0]; frame(ax, "6  a pull is a meeting\n(a cell's pull is it meeting its neighbours)")
cell(ax, 0, 1, "left"); cell(ax, 1.5, 1, "cell"); cell(ax, 3, 1, "right")
arrow(ax, (0.4, 0.75), (1.2, 0.15)); arrow(ax, (2.6, 0.75), (1.8, 0.15)); arrow(ax, (1.5, 0.65), (1.5, 0.2))
cell(ax, 1.5, -0.2, "meet", ORANGE, w=0.9)
arrow(ax, (1.5, -0.55), (1.5, -1.05), ORANGE); ax.text(1.5, -1.2, "next tick", ha="center", fontsize=10, color=ORANGE)

ax = axes[1]; frame(ax, "7a  records are values\n(a meeting's record is a value too)")
cell(ax, 0.5, 1, "a"); cell(ax, 2.5, 1, "b")
arrow(ax, (0.8, 0.65), (1.3, 0.05)); arrow(ax, (2.2, 0.65), (1.7, 0.05))
cell(ax, 1.5, -0.25, "a meet b", BLUE, w=1.3)
ax.text(1.5, -1.0, "one set, one zero each", ha="center", fontsize=10, color=GREY)

ax = axes[2]; frame(ax, "7b  meetings group\n(the brackets don't matter)")
cell(ax, 1.5, 1.0, "(a meet b) meet c", BLUE, w=2.6)
ax.text(1.5, 0.25, "=", ha="center", va="center", fontsize=18)
cell(ax, 1.5, -0.5, "a meet (b meet c)", BLUE, w=2.6)

ax = axes[3]; frame(ax, "7c  meetings lose nothing\n(different values, different marks)")
cell(ax, 0.5, 1, "a"); cell(ax, 2.5, 1, "a'", ORANGE)
arrow(ax, (0.5, 0.65), (0.5, 0.05)); arrow(ax, (2.5, 0.65), (2.5, 0.05), ORANGE)
cell(ax, 0.5, -0.25, "mark a"); cell(ax, 2.5, -0.25, "mark a'", ORANGE, w=0.9)
ax.text(1.5, -0.25, "≠", ha="center", va="center", fontsize=18)

ax = axes[4]; frame(ax, "what follows (proved, not assumed)\nwith axioms 2b and 2c")
for y, t in ((1.1, "turns are multiplications  (2b)"), (0.5, "a tick is one of those turns  (2b + 2c + 6)"),
             (-0.1, "two cells combine as a product\n    (2b + 7a + 7b + 7c)"), (-0.85, "meeting nothing changes nothing\n    (7b + 7c, given 2b + 7a)")):
    ax.text(-0.4, y, "✓ " + t, ha="left", va="center", fontsize=10.5, color=GREEN)
plt.tight_layout(); plt.savefig("axiom67_parts.png", dpi=110)
