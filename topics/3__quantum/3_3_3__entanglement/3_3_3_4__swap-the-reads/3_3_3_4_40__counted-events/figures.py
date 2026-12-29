"""The picture of 3.3.3.4.40: a shared event moves both clocks alike, so it takes a third clock to close a gap."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 5, "tools"))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, BLUE, ORANGE = "#1f2430", "#2a78d6", "#eb6834"


def clock(ax, x, y, count, color):
    ax.add_patch(plt.Circle((x, y), .5, fc="white", ec=color, lw=3, zorder=3))
    ax.text(x, y, str(count), ha="center", va="center", fontsize=20, color=INK, zorder=4)


def events(ax, p, q, how_many, color):
    dx, dy = q[0] - p[0], q[1] - p[1]
    length = (dx * dx + dy * dy) ** .5
    for i in range(how_many):
        off = (i - (how_many - 1) / 2) * .16
        ax.plot([p[0] - off * dy / length, q[0] - off * dy / length], [p[1] + off * dx / length, q[1] + off * dx / length], color=color, lw=3, zorder=1)


fig, (left, right) = plt.subplots(1, 2, figsize=(11, 5.2))
left.set_title("Two clocks alone: the gap can't close", fontsize=14, color=INK)
clock(left, 1, 3.2, 5, BLUE), clock(left, 4, 3.2, 3, ORANGE)
events(left, (1, .9), (4, .9), 4, BLUE)
clock(left, 1, .9, 9, BLUE), clock(left, 4, .9, 7, ORANGE)
left.text(2.5, 3.2, "before", ha="center", va="center", fontsize=12, color=INK)
left.text(2.5, 1.5, "after four shared events", ha="center", fontsize=12, color=INK)
left.text(2.5, -.15, "each event adds one to both", ha="center", fontsize=12, color=INK)
right.set_title("Three clocks: the two behind share more events", fontsize=14, color=INK)
A, B, C = (1, .9), (4, .9), (2.5, 3.3)
events(right, A, B, 5, ORANGE), events(right, A, C, 1, BLUE), events(right, B, C, 1, BLUE)
clock(right, *A, 3, ORANGE), clock(right, *B, 3, ORANGE), clock(right, *C, 5, BLUE)
right.text(3.2, 3.3, "ahead", va="center", fontsize=12, color=INK)
right.text(2.5, 1.5, "many", ha="center", fontsize=12, color=INK)
right.text(1.3, 2.3, "few", ha="center", fontsize=12, color=INK), right.text(3.7, 2.3, "few", ha="center", fontsize=12, color=INK)
right.text(2.5, -.15, "that is all a pull does here", ha="center", fontsize=12, color=INK)
for ax in (left, right):
    ax.set_xlim(0, 5), ax.set_ylim(-.5, 4.2), ax.set_aspect("equal"), ax.axis("off")
fig.tight_layout()
save_small(fig, os.path.join(HERE, "figures", "ce1_shared_events.png"), dpi=110)
