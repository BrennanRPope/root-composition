"""Figure for page 9.2.5.4.58: the log of a number X from X's own cuts.

Left: log X as the area under 1/x from 1 to X; the strip between a lower and an upper cut is all that is unknown. Right: that
strip, cut by cut, against the bound (distance of the cuts)/(floor). X is the square root of 2, cut by halving [1, 2].
Run from this folder: python3 figures.py
"""
from pathlib import Path
import sys; sys.path.append(str(next(p / "tools" for p in Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
INK, SOFT, BLUE, ORANGE, GREEN = "#191919", "#666666", "#257de0", "#d9622b", "#2c8a4b"


def style():
    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5, "text.color": INK, "axes.labelcolor": SOFT, "xtick.color": SOFT, "ytick.color": SOFT, "axes.edgecolor": "#bbbbbb"})
    return plt


def plain(ax, title):
    ax.spines[["top", "right"]].set_visible(False); ax.set_title(title, loc="left", fontsize=12)


if __name__ == "__main__":
    cuts = [(1.0, 2.0)]
    for _ in range(12):
        lo, hi = cuts[-1]; mid = (lo + hi)/2; cuts.append((mid, hi) if mid*mid <= 2 else (lo, mid))
    gap = np.array([np.log(h) - np.log(l) for l, h in cuts]); bound = np.array([(h - l)/1.0 for l, h in cuts])
    print("log X between the logs of the cuts:", all(np.log(l) <= np.log(2)/2 <= np.log(h) for l, h in cuts))
    print("strip at most (distance)/(floor):", bool((gap <= bound).all()))
    plt = style(); from figure_save import save_small
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.6), facecolor="white")
    g = np.linspace(.8, 2.1, 300); left.plot(g, 1/g, color=INK, lw=1.8); l, h = cuts[2]
    s = np.linspace(1, l, 100); left.fill_between(s, 0, 1/s, color=BLUE, alpha=.35, lw=0); s = np.linspace(l, h, 60); left.fill_between(s, 0, 1/s, color=ORANGE, alpha=.6, lw=0)
    left.text((1 + l)/2, .35, "log of the\nlower cut", ha="center"); left.annotate("still open", ((l + h)/2, .5), (1.72, .85), arrowprops={"arrowstyle": "-", "color": SOFT}); left.set_xticks([1, l, h, 2], ["1", "lower", "    upper", "2"]); left.set_ylim(0, 1.3); left.set_yticks([0, .5, 1])
    plain(left, "log X is the area under 1/x from 1 to X.\nTwo cuts of X leave one strip open")
    n = np.arange(len(cuts)); right.semilogy(n, bound, color=SOFT, lw=1.5, ls="--"); right.semilogy(n, gap, color=ORANGE, lw=2, marker="o", ms=6, mec="white")
    right.text(7.2, 1.35e-2, "distance of the cuts ÷ floor", color=INK); right.text(5.6, 1.7e-3, "the strip", ha="right"); right.set_xlabel("cut number"); right.set_ylabel("area"); right.minorticks_off()
    plain(right, "The strip closes as the cuts of X do")
    fig.tight_layout(w_pad=3); save_small(fig, "figures/log-of-number.png", dpi=130)
