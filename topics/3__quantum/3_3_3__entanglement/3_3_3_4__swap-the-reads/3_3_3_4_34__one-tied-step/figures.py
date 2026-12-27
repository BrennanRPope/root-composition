"""3.3.3.4.34 figure. ot1: a floor of own readings, where any pull hides its order, and the same floor with one tied step, where only a straight pull does."""
import os, sys, pathlib, runpy
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE, BLUE, ORANGE = "#191919", "#666666", "#d8d8d8", "#1f6fc4", "#d9620f"
plt.rcParams.update({"font.size": 16, "text.color": INK})
checks = runpy.run_path(os.path.join(here, "checks.py"), run_name="figures")
tick, here_first, there_first, square = checks["tick"], checks["here_first"], checks["there_first"], checks["BENT"]["square"]
straight = lambda d, e: d + e
NEAR, FAR, TIE = (0, 0, 2, 1), (0, 1, 1, 2), (2, 0)
own = [[a + b for b in FAR] for a in NEAR]
tied = [[v + ((i, j) == TIE) for j, v in enumerate(row)] for i, row in enumerate(own)]
NAMES = ("before", "now", "left", "right")

fig, axes = plt.subplots(1, 2, figsize=(12, 8.2)); fig.subplots_adjust(left=.01, right=.99, top=.86, bottom=.01, wspace=.04)
for ax, table, title in zip(axes, (own, tied), ("Each clock keeps its own readings", "One step belongs to both")):
    ax.set_xlim(-1.75, 4.6); ax.set_ylim(-3.35, 5.75); ax.axis("off"); ax.set_aspect("equal")
    ax.text(-1.6, 5.5, title, fontsize=19)
    for i in range(4):
        ax.text(-.12, 3.5 - i, f"{NAMES[i]}  {NEAR[i]}", ha="right", va="center", color=BLUE, fontsize=15); ax.text(i + .5, 4.1, f"{NAMES[i]}\n{FAR[i]}", ha="center", color=GREY, fontsize=15, linespacing=1.25)
        for j in range(4):
            mark = table is tied and (i, j) == TIE
            ax.add_patch(plt.Rectangle((j + .04, 3.04 - i), .92, .92, fc=ORANGE if mark else str(round(.95 - .06 * own[i][j], 2)), ec="none"))
            ax.text(j + .5, 3.5 - i, table[i][j], ha="center", va="center", fontsize=19, color="white" if mark else INK)
    ax.text(-1.6, 4.1, "here", color=BLUE, fontsize=15); ax.text(2, 5.0, "far away", color=GREY, ha="center", fontsize=15)
    for k, (word, pull) in enumerate((("straight pull", straight), ("bent pull", square))):
        a, b = here_first(tick(pull), table), there_first(tick(pull), table); y = -1.15 - .85 * k
        ax.text(-1.6, y, word, fontsize=17); ax.text(1.75, y, a, ha="center", fontsize=19); ax.text(3.35, y, b, ha="center", fontsize=19)
        ax.text(4.05, y, "same" if a == b else "shows", fontsize=15, color=GREY if a == b else ORANGE)
        assert (a == b) == (k == 0 or table is own)
    ax.text(1.75, -.45, "here first", ha="center", color=GREY, fontsize=14); ax.text(3.35, -.45, "there first", ha="center", color=GREY, fontsize=14)
    ax.plot([-1.6, 4.55], [-.62, -.62], color=PALE, lw=1.5)
axes[0].text(-1.6, -3.3, "Each number is its row plus its column.\nEvery pull with its own zero hides its order.", color=GREY, fontsize=15, va="bottom", linespacing=1.3)
axes[1].text(-1.6, -3.3, "The orange number is one more than that.\nOnly straight pulls still hide it on every such table.", color=GREY, fontsize=15, va="bottom", linespacing=1.3)
fig.text(.02, .935, "Which clock ticked first?", fontsize=23)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "ot1_one_tied_step.png"), dpi=105)
