"""Figure for page 9.2.5.4.60: how large twice the cosine area of a falling, concave weight must be off the real line.

The weight is the square root of 1 - x^2. Left: twice the size of its area at z = u - iv along three lines v, with the floor the
theorem gives. Right: the whole-step total closing in on twice the area as the steps shrink. The printout checks the floor on a grid.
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


def steps(n, z):
    j = np.arange(1, n + 1); return (1 + 2*np.sum(np.sqrt(np.maximum(0, 1 - (j/n)**2))*np.cos(z*j/n)))/n


if __name__ == "__main__":
    grid = [(u, v) for u in np.linspace(0, 40, 161) for v in (.05, .2, .5, 1, 2, 4, 8)]
    print("twice the area is at least the floor at all %d points: %s" % (len(grid), all(abs(area(2, .5, u, v)) >= floor(u, v) for u, v in grid)))
    plt = style(); from figure_save import save_small
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.9), facecolor="white"); u = np.linspace(1, 16, 600)
    for v, color, at in [(0, SOFT, 2.1e-3), (.5, BLUE, 6.5e-2), (1.5, ORANGE, 2.0e-1)]:
        y = np.array([abs(area(2, .5, x, v)) for x in u]); left.semilogy(u, np.maximum(y, 2e-4), color=color, lw=2, label="on the line, v = 0" if v == 0 else "v = %g" % v)
        if v: left.semilogy(u, floor(u, v), color=color, lw=1.3, ls="--", label="its floor")
    left.set_ylim(5e-4, 3); left.set_xlabel("u, along the line"); left.set_ylabel("twice the size of the area at z = u − iv"); left.legend(frameon=False, loc="lower center", ncol=3, bbox_to_anchor=(.5, -.42), fontsize=9.5); left.minorticks_off()
    plain(left, "Weight √(1 − x²). On the line the area reaches\nzero. Off it, twice the area stays above a floor")
    ns = 2**np.arange(2, 12)
    for z, color, name in [(5, SOFT, "z = 5"), (5 - 1.5j, ORANGE, "z = 5 − 1.5i")]:
        exact = area(2, .5, np.real(z), -np.imag(z)); right.loglog(ns, [abs(steps(n, z) - exact) for n in ns], color=color, lw=2, marker="o", ms=6, mec="white", label=name)
    right.set_xlabel("steps"); right.set_ylabel("distance from twice the area"); right.legend(frameon=False); plain(right, "The whole-step totals settle to twice the area")
    fig.tight_layout(w_pad=3); save_small(fig, "figures/cosine-area-off-the-line.png", dpi=130)
