"""3.3.3.4.8 figure: a long arrow split far away, and the equal cells counted here."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from places import split
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE = "#191919", "#666666", "#1f6fc4", "#d9620f"; SOFT = {BLUE: "#cfe3fb", ORANGE: "#fbdcc8"}
plt.rcParams.update({"font.size": 11, "text.color": INK})
x = (1, 2); cells = [sum(k[0] == s for k in split(x)) for s in (0, 1)]; assert cells == [1, 4]
fig, a = plt.subplots(figsize=(13, 5)); ROWS = [(2.75, BLUE, "A"), (0, ORANGE, "B")]
for (y, c, n), length in zip(ROWS, x):
    a.annotate("", (.6 + 1.1 * length, y + 1), (.6, y + 1), arrowprops=dict(arrowstyle="-|>", color=c, lw=3.4, shrinkA=0, shrinkB=0)); a.text(.35, y + 1, n, ha="right", va="center", fontsize=14, color=c)
    a.text(.6 + .55 * length, y + .72, f"arrow {length}", ha="center", va="top", color=GREY)
    for i in range(length):
        for j in range(length): a.add_patch(plt.Rectangle((6.2 + 1.05 * i, y + .5 * (2 - length) + 1.05 * j), 1, 1, fc=SOFT[c], ec=c, lw=1.6)); a.text(6.7 + 1.05 * i, y + .5 * (2 - length) + .5 + 1.05 * j, "1", ha="center", va="center", color=c, fontsize=13)
    for i in range(length * length): a.add_patch(plt.Circle((12 + .62 * i, y + 1), .23, fc=c, ec="none"))
    a.text(12 - .23, y + .55, "1 run in 5" if length == 1 else "4 runs in 5", va="top", color=GREY)
def go(p, words): a.annotate("", (p + 1.9, 2.35), (p, 2.35), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=2)); a.text(p + .95, 2.55, words, ha="center", va="bottom", color=GREY)
go(3.55, "split\nfar away"); go(9.35, "trade any two,\nundo it elsewhere")
for p, t in ((1.7, "Two answers, two arrows"), (7.2, "Every arrow is 1 long"), (12.9, "Every cell as often")): a.text(p, 5.35, t, ha="center", fontsize=12.5)
a.text(7.4, -.65, "The split can't show here, because the write order never does. So the odds were one to four all along: the squares of one and two.", ha="center", va="top", fontsize=12)
a.set_xlim(-.2, 15); a.set_ylim(-1.3, 5.8); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/sf1_split.png"), dpi=125)
