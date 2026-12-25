"""3.3.3.4.4 figures: a future and the end outside it; the runs that change, and why the tally doesn't."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, PALE = "#191919", "#666666", "#257de0", "#f47230", "#fde9dd"
plt.rcParams.update({"font.size": 11, "text.color": INK})

fig, a = plt.subplots(figsize=(10.5, 5))
a.fill([2, -.6, 4.6], [0, 3.3, 3.3], color=PALE, zorder=0); a.plot([-.6, 2, 4.6], [3.3, 0, 3.3], color=ORANGE, lw=1.4, zorder=1)
a.text(2, 3.02, "the future of the choice", ha="center", color=ORANGE)
pts = {"y": (2, 0), "p": (1.2, 1.7), "q": (2.9, 2.2), "x": (6.4, .35), "r": (-1.6, .5), "s": (7.6, 2.3)}
for u, v in (("y", "p"), ("y", "q"), ("r", "p"), ("x", "s")):
    a.annotate("", pts[v], pts[u], arrowprops=dict(arrowstyle="-|>", color="#9a9a9a", lw=1.5, shrinkA=13, shrinkB=13))
a.annotate("", pts["x"], pts["y"], arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.4, ls="--", shrinkA=13, shrinkB=13)); a.text(4.2, .02, "the pair's tie", color=ORANGE, ha="center", va="top")
for k, (x, y) in pts.items(): a.plot(x, y, "o", ms=23, color=ORANGE if k == "y" else BLUE if k == "x" else "white", mec=INK, mew=1.4, zorder=3)
a.text(2, -.38, "near end: the setting is chosen here", ha="center", va="top"); a.text(6.4, -.05, "far end: its value must move\nin some runs, its odds never do", ha="center", va="top")
a.text(5.9, 2.75, "Out here every tally\nstays the same", ha="center", color=BLUE)
a.set_xlim(-2.3, 8.6); a.set_ylim(-1, 3.5); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/of1_outside_the_future.png"), dpi=125); plt.close(fig)

fig, a = plt.subplots(figsize=(11.5, 4.9)); before, after, n = 288, 49, 338
for top, cut, name in ((3.5, before, "Near end set\nto (1, 0)"), (1.2, after, "Near end set\nto (1, 1)")):
    a.text(-62, top, name, ha="right", va="center")
    for row, coin in enumerate(("heads", "tails")):
        y = top - row * .75 + .05
        for lo, hi, yes in ((0, cut, row == 0), (cut, n, row == 1)): a.add_patch(plt.Rectangle((lo, y), hi - lo, .6, fc=BLUE if yes else "#dedede", ec="white", lw=2))
        a.text(-6, y + .3, coin, ha="right", va="center", color=GREY)
    a.text(n + 8, top + .3, "far end says yes in\n338 of 676 starts", va="center", color=BLUE)
for x in (after, before): a.plot([x, x], [.3, 4.3], color=ORANGE, lw=1.5, ls="--")
a.annotate("", (before, 4.45), (after, 4.45), arrowprops=dict(arrowstyle="<->", color=ORANGE, lw=1.6)); a.text((before + after) / 2, 4.55, "239 of 338: here the far value changes", ha="center", va="bottom", color=ORANGE)
a.text(n / 2, .12, "In the heads row 239 starts go from yes (blue) to no (grey), in the tails row 239 go from no to yes.", ha="center", va="top", color=GREY)
a.set_xlim(-135, 460); a.set_ylim(-.35, 5); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/of2_moves_that_cancel.png"), dpi=125)
