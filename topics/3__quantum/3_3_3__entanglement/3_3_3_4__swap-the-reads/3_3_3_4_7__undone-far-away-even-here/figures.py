"""3.3.3.4.7 figure: an exchange here, undone by a turn far away."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from tables import times, flip, exchange, undo
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE = "#191919", "#666666", "#1f6fc4", "#d9620f"; ROW = ["#cfe3fb", "#fbdcc8", "#d3f0e4"]
plt.rcParams.update({"font.size": 11, "text.color": INK})
t = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]; s = exchange(t, 0, 1); b = times(s, flip(undo(t, 0, 1))); assert b == [[9 * x for x in r] for r in t]
fig, a = plt.subplots(figsize=(13, 4.7))
def table(x0, m, rows, title, tag):
    for i, r in enumerate(m):
        for j, v in enumerate(r):
            a.add_patch(plt.Rectangle((x0 + j, 2 - i), .94, .94, fc=ROW[rows[i]], ec="white")); a.text(x0 + j + .47, 2 - i + .47, str(v).replace("-", "−"), ha="center", va="center", fontsize=14)
        a.text(x0 - .18, 2 - i + .47, "ABC"[i], ha="right", va="center", color=GREY)
    a.text(x0 + 1.47, 3.32, title, ha="center", fontsize=12); a.text(x0 + 1.47, -.28, tag, ha="center", va="top", color=GREY)
def go(x, colour, words): a.annotate("", (x + 1.75, 1.47), (x, 1.47), arrowprops=dict(arrowstyle="-|>", color=colour, lw=2.6)); a.text(x + .87, 1.7, words, ha="center", va="bottom", color=colour)
table(0, t, [0, 1, 2], "The table of the tie", "rows: answers here\ncolumns: answers far away")
go(3.25, BLUE, "exchange\nA and B here"); table(5.7, s, [1, 0, 2], "A and B have traded rows", "if names don't matter,\nthey have traded counts")
go(8.95, ORANGE, "turn\nfar away"); table(11.4, b, [0, 1, 2], "The same table, nine times over", "if only the table counts,\nthe counts are back too")
a.text(7.2, -1.35, "The far turn can't show here, because the write order never does. So the counts of A and B were the same from the start.", ha="center", va="top", fontsize=12)
a.set_xlim(-.7, 14.6); a.set_ylim(-1.9, 3.8); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/eh1_undone.png"), dpi=125)
