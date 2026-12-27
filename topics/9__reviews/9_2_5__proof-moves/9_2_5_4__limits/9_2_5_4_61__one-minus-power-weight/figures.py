"""Figure for page 9.2.5.4.61: the weights (1 - x^p)^a, and how close twice their cosine areas come to the floor.

Left: five weights with p at least 1 and a from 0 to 1; each falls to 0 and bends down. Right: twice the size of the area over the floor
v(1 - e^-v)/|z|^2, smallest over u from 0 to 60, against v. It never goes below 1. The printout checks this and one weight with a
above 1 that bends up near its end.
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


NODES, WEIGHTS = np.polynomial.legendre.leggauss(300)
T = (NODES + 1)/2; X = 1 - (1 - T)**4; DX = 2*(1 - T)**3*WEIGHTS  # crowds the points toward x = 1, where the weight is steep


def area(p, a, u, v):
    """Twice the cosine area of (1 - x^p)^a at z = u - iv."""
    return 2*np.sum((1 - X**p)**a*np.cos((u - 1j*v)*X)*DX)


def floor(u, v): return v*(1 - np.exp(-v))/(u*u + v*v)


PAIRS = [(1, 1, SOFT), (1, .5, GREEN), (2, .5, BLUE), (4, .25, ORANGE), (4, 1, "#8a4fbf")]


def concave(p, a):
    y = (1 - np.linspace(0, 1, 401)**p)**a; return bool((y[1:-1]*2 - y[2:] - y[:-2] >= -1e-12).all())


if __name__ == "__main__":
    vs = np.array([.1, .2, .4, .8, 1.5, 3, 6]); us = np.linspace(0, 60, 1201)
    curves = {(p, a): np.array([min(abs(area(p, a, u, v))/floor(u, v) for u in us) for v in vs]) for p, a, _ in PAIRS}
    print("every weight shown bends down:", all(concave(p, a) for p, a, _ in PAIRS)); print("(1 - x^2)^2 bends down:", concave(2, 2))
    print("twice the area over floor at least 1 everywhere tried:", all((c >= 1).all() for c in curves.values()))
    plt = style(); from figure_save import save_small
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.7), facecolor="white"); x = np.linspace(0, 1, 500)
    for p, a, color in PAIRS:
        name = "p = %g, a = %s" % (p, {1: "1", .5: "1/2", .25: "1/4"}[a])
        left.plot(x, (1 - x**p)**a, color=color, lw=2, label=name); right.loglog(vs, curves[p, a], color=color, lw=2, marker="o", ms=5.5, mec="white", label=name)
    left.set_xlabel("x"); left.set_ylabel("weight"); left.legend(frameon=False, loc="lower left"); plain(left, "(1 − xᵖ)ᵃ for p ≥ 1 and a from 0 to 1:\nfalling, and bending down")
    right.axhline(1, color=INK, lw=1); right.text(6, 1.06, "the floor", ha="right"); right.set_ylim(.8, None); right.set_xlabel("v, the distance from the line"); right.set_ylabel("twice the area ÷ floor, at its smallest"); right.minorticks_off()
    plain(right, "None of them comes closer to zero\nthan the one floor they share")
    fig.tight_layout(w_pad=3); save_small(fig, "figures/one-minus-power-weight.png", dpi=130)
