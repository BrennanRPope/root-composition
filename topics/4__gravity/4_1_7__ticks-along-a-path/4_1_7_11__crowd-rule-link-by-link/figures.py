"""The picture for 4.1.7.11 (the crowd rule, link by link). Run by hand: python3 figures.py (needs matplotlib)."""
import pathlib
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
Q, R, INK, SOFT, GREY, PAPER = "#f47230", "#257de0", "#0b0b0b", "#5f5e5a", "#a8a69f", "#fcfcfb"

# cl1: what each place reads, carried along the links, and the same crowd run past. Angles in degrees, by hand.
ZEROS = [0, 70, -50, 130, 20, -100]   # how far each place's zero is turned
ARROW, STAGGER = 35, -48
fig, ax = plt.subplots(figsize=(9.2, 8.6), facecolor=PAPER)
ax.set_xlim(-1.0, 11.2); ax.set_ylim(-1.0, 10.4); ax.set_aspect("equal"); ax.axis("off")
at = lambda angle, r: (r * np.sin(np.radians(angle)), r * np.cos(np.radians(angle)))

def dial(x, y, zero, arrow, color):
    ax.add_patch(plt.Circle((x, y), .68, fc="white", ec=GREY, lw=1.4, zorder=3))
    if zero is not None:
        a, b = at(zero, .68), at(zero, .47)
        ax.plot([x + a[0], x + b[0]], [y + a[1], y + b[1]], color=INK, lw=4, zorder=4)
    u = at(arrow, .46)
    ax.annotate("", (x + u[0], y + u[1]), (x - u[0] * .8, y - u[1] * .8), arrowprops=dict(arrowstyle="-|>", color=color, lw=2.6, mutation_scale=17), zorder=5)

def heading(y, title, line):
    ax.text(5.1, y, title, ha="center", fontsize=14.5, weight="bold", color=INK)
    ax.text(5.1, y - .52, line, ha="center", fontsize=11.6, color=SOFT)

heading(9.9, "Compared outright", "What each place reads, against its own zero (the black mark). The readings differ, so nobody can say.")
heading(6.3, "Carried along the links", "The link says how the two zeros are turned. Carried over, each arrow matches the one it finds.")
heading(2.7, "The same thing, as it runs past", "At one moment of yours it is out of step from place to place. That stagger makes an electron's stripes.")
for i, zero in enumerate(ZEROS):
    x = 2.04 * i
    dial(x, 8.1, 0, ARROW - zero, Q)
    dial(x, 4.5, zero, ARROW, R)
    dial(x, .9, None, ARROW + STAGGER * i, R)
    if i + 1 < len(ZEROS):
        ax.text(x + 1.02, 8.1, "?", ha="center", va="center", fontsize=17, color=Q, weight="bold")
        ax.plot([x + .68, x + 1.36], [4.5, 4.5], color=R, lw=5, solid_capstyle="butt", zorder=1)
ax.text(5.1, -.5, "(here every zero has been set alike)", ha="center", fontsize=10.5, color=SOFT)
fig.subplots_adjust(.01, .01, .99, .99)
save_small(fig, HERE / "cl1_carried_along_links.png", dpi=130)
