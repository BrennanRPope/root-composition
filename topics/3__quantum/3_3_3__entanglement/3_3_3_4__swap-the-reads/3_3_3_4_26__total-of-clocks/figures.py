"""3.3.3.4.26 figure. tc1: three clocks that pull on each other weave round their total, which runs straight; give one clock a rest and the total bends."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, COLORS = "#191919", "#666666", ("#1f6fc4", "#d9620f", "#1d8a5b")
plt.rcParams.update({"font.size": 16, "text.color": INK})


def run(rest, ticks=130, strength=.004):
    """Three clocks, each pulling each: next = 2 now - before + rest + pull. They start a third of a turn apart."""
    rate = np.sqrt(3 * strength); start = lambda t: np.cos(rate * t + 2 * np.pi * np.arange(3) / 3) + .022 * t
    x = [start(0), start(1)]
    for _ in range(ticks - 1): x.append(2 * x[-1] - x[-2] + np.array(rest) + strength * (x[-1].sum() - 3 * x[-1]))
    return np.array(x)


fig, axes = plt.subplots(2, 1, figsize=(8.4, 10)); fig.subplots_adjust(left=.03, right=.97, top=.95, bottom=.06, hspace=.14)
straight = run((0, 0, 0)).mean(1)
for ax, title, rest, words in ((axes[0], "Pulls alone: the middle runs straight", (0, 0, 0), "Whatever the clocks do to each other,\nthe total never feels it."), (axes[1], "One clock has a rest: the middle bends", (0, .0011, 0), "Only a rest moves the total.")):
    x = run(rest); t = np.arange(len(x)); ax.axis("off"); ax.set_title(title, loc="left", fontsize=20)
    if any(rest): ax.plot(t, straight, color=GREY, lw=1.6, ls=(0, (4, 4)))
    for k, color in enumerate(COLORS): ax.plot(t, x[:, k], color=color, lw=2.6)
    ax.plot(t, x.mean(1), color=INK, lw=5); ax.set_xlim(0, len(x) - 1); ax.set_ylim(x.min() - .1, x.max() + .25); ax.text(0, x.max() + .1, words, va="top", linespacing=1.4)
fig.text(.03, .02, "Three clocks, tick by tick. Black: their total, shared out equally.", color=GREY)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures", "tc1_three_clocks_and_their_total.png"), dpi=105)
