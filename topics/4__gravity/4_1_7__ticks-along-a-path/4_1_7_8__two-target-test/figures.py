"""Picture for 4.1.7.8 (the two-target test). Run by hand: python3 figures.py (needs matplotlib)."""
import pathlib
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
from figure_save import save_small, overlapping_words

INK, HIGH, LOW, NEUTRON, MISS, SOFT, CLOCKS = "#1b1b1b", "#b3541e", "#1f5fa8", "#2e7d32", "#c62828", "#f3efe6", "#5b3a8c"

fig = plt.figure(figsize=(6.4, 9.6))
top = fig.add_axes([0.03, 0.47, 0.94, 0.50]); top.set_xlim(0, 10); top.set_ylim(0, 10); top.axis("off")

def clock(ax, x, y, colour, hand):
    ax.add_patch(Circle((x, y), 0.62, fc="white", ec=colour, lw=3, zorder=3))
    ax.plot([x, x + hand[0]], [y, y + hand[1]], color=colour, lw=3, zorder=4, solid_capstyle="round")
    ax.plot([x, x], [y, y + 0.42], color=colour, lw=2, zorder=4, solid_capstyle="round")

# the two roads, and the neutron that takes both
top.plot([2.6, 7.4], [8.2, 8.2], color=HIGH, lw=5, solid_capstyle="round")
top.plot([2.6, 7.4], [5.0, 5.0], color=LOW, lw=5, solid_capstyle="round")
for (x0, y0, x1, y1) in [(1.3, 5.0, 2.6, 8.2), (1.3, 5.0, 2.6, 5.0), (7.4, 8.2, 8.7, 5.0), (7.4, 5.0, 8.7, 5.0)]:
    top.plot([x0, x1], [y0, y1], color=NEUTRON, lw=2.5, ls=(0, (4, 2)), zorder=2)
top.add_patch(Circle((1.3, 5.0), 0.2, fc=NEUTRON, ec="none", zorder=5))
top.add_patch(Circle((8.7, 5.0), 0.2, fc=NEUTRON, ec="none", zorder=5))
clock(top, 5.0, 8.2, HIGH, (0.36, 0.20)); clock(top, 5.0, 5.0, LOW, (0.40, 0.0))
top.text(5.0, 9.35, "high road: more ticks", ha="center", va="center", fontsize=17, color=HIGH, weight="bold")
top.text(5.0, 3.85, "low road: fewer ticks", ha="center", va="center", fontsize=17, color=LOW, weight="bold")
top.text(1.25, 6.95, "neutron splits", ha="center", va="center", fontsize=15, color=NEUTRON, rotation=68)
top.text(8.75, 6.95, "meets again", ha="center", va="center", fontsize=15, color=NEUTRON, rotation=-68)

# one count, read twice
top.add_patch(FancyBboxPatch((2.9, 1.95), 4.2, 1.0, boxstyle="round,pad=0.12", fc=SOFT, ec=INK, lw=2))
top.text(5.0, 2.45, "one tick count", ha="center", va="center", fontsize=19, weight="bold", color=INK)
for x in (2.2, 7.8):
    top.add_patch(FancyArrowPatch((5.0 + (x - 5.0) * 0.45, 1.75), (x, 0.95), arrowstyle="-|>", mutation_scale=22, lw=2.2, color=INK))
top.text(2.2, 0.45, "clock gap", ha="center", va="center", fontsize=17, color=INK)
top.text(7.8, 0.45, "arrow gap", ha="center", va="center", fontsize=17, color=INK)

# the number both read: ticks gained per metre, as a share of g/c^2
low = fig.add_axes([0.10, 0.07, 0.84, 0.30])
low.set_xlim(-0.12, 1.22); low.set_ylim(0, 4); low.set_yticks([])
for side in ("left", "right", "top"): low.spines[side].set_visible(False)
low.set_xticks([0, 0.5, 1.0]); low.set_xticklabels(["0", "half", "g / c²"], fontsize=15)
low.set_title("Ticks gained per metre up", fontsize=18, weight="bold", pad=10)
low.plot([0.989, 1.001], [2.6, 2.6], color=NEUTRON, lw=16, solid_capstyle="butt")
low.text(0.94, 2.6, "neutron\n(measured)", ha="right", va="center", fontsize=15, color=NEUTRON)
low.plot([1.0, 1.0], [0.9, 1.9], color=CLOCKS, lw=4)
low.text(0.94, 1.4, "clocks\n(measured)", ha="right", va="center", fontsize=15, color=CLOCKS)
low.plot([0, 0], [0.5, 3.0], color=MISS, lw=5)
low.text(0.05, 3.45, "a count without\nheight: no gap", ha="left", va="center", fontsize=16, color=MISS, weight="bold")

assert not overlapping_words(fig), overlapping_words(fig)
save_small(fig, HERE / "tt1_one_count.png", dpi=110)
