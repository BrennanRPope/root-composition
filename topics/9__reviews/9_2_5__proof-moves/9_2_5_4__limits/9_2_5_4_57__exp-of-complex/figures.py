"""Figure for page 9.2.5.4.57: e to a complex number, and the three bounds the page proves.

Left: the curve e^x, its tangent line at c and a chord; the weighted mean of two heights lies above the curve. Right: the tip of
e^z for a small z = x + iy: the straight way from 1 to the tip is at most e^x times |z|. The printout tries the bounds on a grid.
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
    x = np.linspace(-6, 6, 241)
    print("1 + x <= e^x on the grid:", bool((1 + x <= np.exp(x) + 1e-12).all()))
    s, t, l = np.meshgrid(np.linspace(-3, 3, 25), np.linspace(-3, 3, 25), np.linspace(0, 1, 11))
    print("weighted mean of e^s and e^t at least e^mean:", bool((l*np.exp(s) + (1 - l)*np.exp(t) >= np.exp(l*s + (1 - l)*t) - 1e-12).all()))
    u, w = np.meshgrid(np.linspace(0, 2, 41), np.linspace(-7, 7, 141)); z = u + 1j*w
    print("|e^z - 1| <= e^x |z| for x >= 0:", bool((abs(np.exp(z) - 1) <= np.exp(u)*abs(z) + 1e-12).all()))
    plt = style(); from figure_save import save_small
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.6), facecolor="white")
    g = np.linspace(-1.6, 1.6, 200); a, b, m = -1.2, 1.3, .55; c = m*a + (1 - m)*b; top = m*np.exp(a) + (1 - m)*np.exp(b)
    left.plot(g, np.exp(g), color=BLUE, lw=2); left.plot(g, np.exp(c)*(1 + g - c), color=SOFT, lw=1.5, ls="--"); left.plot([a, b], [np.exp(a), np.exp(b)], color=ORANGE, lw=2, marker="o", ms=7, mec="white")
    left.plot([c, c], [np.exp(c), top], color=GREEN, lw=2.5); left.plot([c], [top], "o", color=ORANGE, ms=7, mec="white"); left.plot([c], [np.exp(c)], "o", color=BLUE, ms=7, mec="white")
    left.text(c - .08, top + .08, "weighted mean", ha="right"); left.text(1.35, 4.35, "eˣ", color=INK, ha="right"); left.text(1.6, .95, "tangent at c", color=SOFT, ha="right"); left.set_ylim(-.9, 5); left.set_xticks([a, c, b], ["s", "c", "t"])
    plain(left, "A chord of eˣ is above the curve,\nand the tangent line below it")
    x0, y0 = .28, .9; arc = np.linspace(0, 1, 100); tip = np.exp(x0 + 1j*y0); path = np.exp(arc*(x0 + 1j*y0))
    circle = np.exp(1j*np.linspace(-.25, 1.35, 200)); right.plot(circle.real, circle.imag, color="#bbbbbb", lw=1.2); right.plot(path.real, path.imag, color=BLUE, lw=2, label="turning and growing at once")
    right.plot([1, tip.real], [0, tip.imag], color=ORANGE, lw=2, label="straight from 1 to the tip"); right.plot([0, 1], [0, 0], color=SOFT, lw=1.2); right.plot([0, tip.real], [0, tip.imag], color=SOFT, lw=1.2)
    for q, name, dx in [(1, "1", .04), (tip, "$e^z$", .05)]: right.plot([np.real(q)], [np.imag(q)], "o", color=INK, ms=6, mec="white"); right.text(np.real(q) + dx, np.imag(q) - .03*(q != 1) + .02, name)
    right.set_aspect("equal"); right.axis("off"); right.legend(loc="upper center", bbox_to_anchor=(.5, 0), frameon=False, ncol=2); right.set_title("The straight way is never longer than eˣ·|z|", loc="left", fontsize=12)
    fig.tight_layout(w_pad=3); save_small(fig, "figures/exp-of-complex.png", dpi=130)
