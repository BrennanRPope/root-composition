"""Picture for 4.1.7.9 (the level-ground test). Run by hand: python3 figures.py (needs matplotlib)."""
import math
import pathlib
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
HERE = pathlib.Path(__file__).parent / "figures"
HERE.mkdir(exist_ok=True)
from figure_save import save_small, overlapping_words

TIME, SPACE, INK, SOFT, PAPER = "#257de0", "#f47230", "#0b0b0b", "#6b6a66", "#fcfcfb"
fig = plt.figure(figsize=(10, 11.6), facecolor=PAPER)
top = fig.add_axes([0.07, 0.40, 0.86, 0.47]); top.set_facecolor(PAPER)
# A crowd that runs at three fifths of light's speed: a = 5/4, stagger 3/4. One whole turn is 6 ticks here.
A, S, TURN, R = 1.25, 0.75, 6.0, 0.36
COLS, ROWS, NOW = range(0, 13), range(0, 7), 0
def arrow(x, t, colour, width, z):
    turn = 2*math.pi*(A*t - S*x)/TURN
    dx, dy = R*math.sin(turn), R*math.cos(turn)
    top.annotate("", (x+dx, t+dy), (x-dx, t-dy), arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.42", lw=width, color=colour, shrinkA=0, shrinkB=0), zorder=z)
for t in ROWS:
    for x in COLS:
        if t != NOW: arrow(x, t, "#c9c8c2", 1.1, 1)
for x in COLS:
    arrow(x, NOW, SPACE, 2.3, 3)
top.plot([0.6*t for t in (-0.0, 6.75)], [0, 6.75], color=TIME, lw=2, alpha=.35, zorder=1)
for t in ROWS:
    if t: arrow(0.6*t, t, TIME, 2.3, 4)
top.set_xlim(-0.9, 13.0); top.set_ylim(-1.75, 7.0); top.set_aspect("equal"); top.axis("off")
top.annotate("", (8, -0.78), (0, -0.78), arrowprops=dict(arrowstyle="<->", color=SPACE, lw=1.6, shrinkA=0, shrinkB=0))
top.text(4, -1.03, "one whole turn along the row: one stripe", ha="center", va="top", color=INK, fontsize=12.5)
top.annotate("", (12.75, 6.4), (12.75, 0.5), arrowprops=dict(arrowstyle="-|>", color=SOFT, lw=1.2)); top.text(12.95, 3.4, "time", rotation=90, va="center", color=SOFT, fontsize=11)
top.text(12.3, -1.03, "place", ha="right", va="top", color=SOFT, fontsize=11)
fig.text(0.07, 0.967, "One count of ticks, read two ways", fontsize=21, color=INK, weight="bold", va="top")
fig.text(0.07, 0.932, "An arrow at every place, all alike for whoever runs along with them.", fontsize=13, color=SOFT, va="top")
def key(x, y, colour, head, words):
    fig.patches.append(plt.Rectangle((x, y-0.021), 0.007, 0.024, transform=fig.transFigure, color=colour))
    fig.text(x+0.016, y, head, fontsize=13, color=INK, weight="bold", va="top"); fig.text(x+0.016, y-0.020, words, fontsize=11.5, color=INK, va="top", linespacing=1.35)
key(0.07, 0.897, TIME, "Along time: run with one arrow", "It turns more slowly than an arrow at rest. Relativity.")
key(0.53, 0.897, SPACE, "Along space: stop, look down the row", "The arrows are out of step, in a ripple. Quantum theory.")
# Below: the two readings against measurements
left = fig.add_axes([0.07, 0.10, 0.36, 0.19]); right = fig.add_axes([0.53, 0.10, 0.40, 0.19])
for ax in (left, right):
    ax.set_facecolor(PAPER); ax.set_yticks([])
    for side in ("left", "right", "top"): ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color("#b9b8b2"); ax.tick_params(colors=SOFT, labelsize=10.5)
left.set_xlim(92.5, 101); left.set_ylim(0, 3); left.set_xlabel("ticks of a clock at about a third of light's speed,\nfor each 100 of one at rest", color=SOFT, fontsize=10.5)
left.plot([94.1146], [2.1], "o", ms=10, color=TIME); left.text(94.5, 2.1, "the count: 94.11", va="center", fontsize=11.5, color=INK)
left.plot([94.1146], [1.25], "D", ms=8, color=INK); left.text(94.5, 1.25, "measured, lithium ions: the same,\nto 5 parts in a billion", va="center", fontsize=11.5, color=INK)
left.plot([100], [0.4], "x", ms=9, mew=2, color=SOFT); left.text(99.7, 0.4, "clocks that never slow ", va="center", ha="right", fontsize=11, color=SOFT)
right.set_xlim(5.17, 5.97); right.set_ylim(0, 3); right.set_xlabel("spacing of an electron's stripes at about 50 kilovolts,\nin picometres (band: one percent)", color=SOFT, fontsize=10.5)
right.axvspan(5.3734*.99, 5.3734*1.01, color="#e9e8e2", lw=0)
right.plot([5.35531], [2.1], "o", ms=10, color=SPACE); right.text(5.445, 2.1, "the count: 5.36", va="center", fontsize=11.5, color=INK)
right.plot([5.37338], [1.25], "D", ms=8, color=INK); right.text(5.445, 1.25, "measured, through silicon: 5.37", va="center", fontsize=11.5, color=INK)
for w in (5.25030, 5.46241, 5.48474, 5.87931): right.plot([w], [0.4], "x", ms=9, mew=2, color=SOFT)
right.text(5.51, 0.4, "rivals with a\nwrong stagger", va="center", fontsize=11, color=SOFT)
fig.text(0.07, 0.345, "The same two readings, against measurements", fontsize=15, color=INK, weight="bold", va="top")
fig.text(0.07, 0.022, "Above: drawn for three fifths of light's speed, with one turn every six ticks. Below: exact numbers from checks.py.", fontsize=10, color=SOFT)
assert not overlapping_words(fig)
save_small(fig, HERE / "lg1_one_count_two_readings.png", dpi=110, facecolor=PAPER)
