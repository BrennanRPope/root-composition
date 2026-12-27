"""Figure for page 9.2.5.4.59: the area under a falling weight times a curve that both rises and falls.

Left: a wave, and the same wave with a ramp added, which only rises. Right: how far the sampled sum is from the area as the grid
gets finer. The printout checks that the tilted wave rises and that the two areas subtract to the right one.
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


def weight(t): return np.sqrt(1 - t)
def wave(t): return np.cos(9*t)
def integral(f, n=200000): t = (np.arange(n) + .5)/n; return float(np.mean(f(t)))


if __name__ == "__main__":
    speed, depth = 9.0, 1.0; t = np.linspace(0, 1, 801); ramp = lambda t: speed*t + depth
    print("the tilted wave only rises, and is never negative:", bool((np.diff(wave(t) + ramp(t)) >= 0).all() and (wave(t) + ramp(t) >= 0).all()))
    whole = integral(lambda t: weight(t)*wave(t)); parts = integral(lambda t: weight(t)*(wave(t) + ramp(t))) - integral(lambda t: weight(t)*ramp(t))
    print("the two areas subtract to the area: %s" % (abs(whole - parts) < 1e-6))
    grids = 2**np.arange(2, 13); error = [abs(np.mean(weight(np.arange(n)/n)*wave(np.arange(n)/n)) - whole) for n in grids]
    print("the samples settle:", bool(all(b < a for a, b in zip(error, error[1:]))))
    plt = style(); from figure_save import save_small
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.6), facecolor="white")
    left.plot(t, wave(t), color=BLUE, lw=2); left.plot(t, wave(t) + ramp(t), color=ORANGE, lw=2); left.plot([.87, .8], [6.7, 8.55], color=SOFT, lw=1); left.plot(t, ramp(t), color=SOFT, lw=1.5, ls="--")
    left.text(.42, 1.35, "the curve"); left.text(.98, 5.6, "with the\nramp added", ha="right"); left.text(.28, 4.4, "the ramp", color=SOFT, ha="right"); left.set_xlabel("t")
    plain(left, "Add a ramp as steep as the steepest fall,\nand the curve only rises")
    right.loglog(grids, error, color=GREEN, lw=2, marker="o", ms=6, mec="white"); right.set_xlabel("boxes in the grid"); right.set_ylabel("distance from the area")
    plain(right, "The sampled sums settle to the area")
    fig.tight_layout(w_pad=3); save_small(fig, "figures/weighted-area.png", dpi=130)
