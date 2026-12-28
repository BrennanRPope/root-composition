"""The picture of 3.3.3.4.38: paths sorted by their last event, and the events a straight clock has heard of."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 5, "tools"))
from figure_save import overlapping_words, save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, SOFT, GRID, BLUE, ORANGE, GREEN = "#1f2430", "#5d6472", "#c9cdd6", "#2a78d6", "#eb6834", "#1baf7a"
P = lambda u, v: (v - u, u + v)
fig, (a, b) = plt.subplots(1, 2, figsize=(14, 7))
S = 6
for ax in (a, b):
    ax.plot(*zip(P(0, 0), P(S, 0), P(S, S), P(0, S), P(0, 0)), color=GRID, lw=1.5, zorder=1)
events = [(.6, 1.1), (1.5, 3.9), (2.4, .7), (2.1, 2.3), (3.3, 5.0), (3.7, 2.9), (4.6, 4.2), (5.2, 1.6), (.9, 5.3), (5.4, 5.5)]
for e in events: a.scatter(*P(*e), s=130, color=GRID, zorder=3)
def path(points, color, off=0):
    q = [P(0, 0)] + [P(*e) for e in points] + [P(S, S)]
    a.plot([x + off for x, _ in q], [y for _, y in q], color=color, lw=2.4, zorder=2)
    for e in points: a.scatter(*P(*e), s=130, color=color, zorder=4)
    a.scatter(*P(*points[-1]), s=430, facecolor="none", edgecolor=color, lw=2.4, zorder=5)
path([(.6, 1.1), (1.5, 3.9)], BLUE); path([(2.4, .7), (5.2, 1.6)], ORANGE); path([(2.1, 2.3), (3.7, 2.9), (4.6, 4.2)], GREEN)
a.set_title("Every path has one last event", fontsize=17, color=INK, loc="left", pad=22)
a.text(-6, -1.5, "Three of the paths an arrow can take to the reading.\nSort them all by their last event (ringed): each event\nbehind the reading is then counted once.", fontsize=12.5, color=INK, va="top")
for u in range(S):
    for v in range(S): b.scatter(*P(u + .5, v + .5), s=110, color=ORANGE, zorder=3)
b.plot([0, 0], [0, 2 * S], color=BLUE, lw=3, zorder=2)
for n in range(S + 1): b.plot([-.28, .28], [2 * n] * 2, color=BLUE, lw=3, zorder=4)
b.set_title("Six ticks, and thirty-six events heard of", fontsize=17, color=INK, loc="left", pad=22)
b.text(-6, -1.5, "Blue: the clock's own ticks since the start.\nOrange: every event it has heard of since then.\nThe count is the ticks squared. It isn't the time.", fontsize=12.5, color=INK, va="top")
for ax in (a, b):
    ax.text(.45, 2 * S + .25, "the reading", fontsize=13, weight="bold", color=INK); ax.scatter(0, 2 * S, s=90, color=INK, zorder=6)
    ax.text(.45, -.5, "the start", fontsize=12, color=SOFT); ax.scatter(0, 0, s=50, color=SOFT, zorder=6)
    ax.set_xlim(-6.6, 6.6); ax.set_ylim(-4, 13); ax.set_aspect("equal"); ax.axis("off")
fig.subplots_adjust(left=.02, right=.98, top=.9, bottom=.01, wspace=.02)
if words := overlapping_words(fig):
    raise SystemExit(f"words on top of each other: {words}")
save_small(fig, os.path.join(HERE, "figures", "le1_one_last_event.png"), dpi=110)
