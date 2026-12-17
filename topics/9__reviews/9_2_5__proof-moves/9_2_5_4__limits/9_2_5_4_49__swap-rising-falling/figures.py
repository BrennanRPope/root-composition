"""Figure for page 9.2.5.4.49: rows and columns of a rising-times-falling surface give the same area.

Left: the height (x·y)·e^(−(x+y)) on [0, 3] × [0, 3], a rising part (x·y) times a falling part (e^(−(x+y))),
cut into an 8 × 8 grid of cells. One cell is outlined: its floor uses the rising part at the low corner and the
falling part at the high corner (dots), its ceiling the other way round.
Right: the ceiling sum minus the floor sum over all cells, for grids of 2^n × 2^n cells: it halves with each
halving of the grid, as the two-direction telescope says (at most 2αβ(N + M) cell widths), so both the rows'
area and the columns' area are squeezed to the same number.
The printout gives the floor and ceiling sums, adding by rows and by columns, against the exact area
(1 − 4e^(−3))², known math.
Run from this folder: python3 figures.py
"""
import io
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


A, B, C, D = 0.0, 3.0, 0.0, 3.0
P = lambda x, y: x * y
Q = lambda x, y: math.exp(-(x + y))


def sums(n, by_rows):
    N = 2 ** n
    wx, wy = (B - A) / N, (D - C) / N
    xs = [A + wx * j for j in range(N + 1)]
    ys = [C + wy * i for i in range(N + 1)]
    lo = hi = 0.0
    outer, inner = (range(N), range(N))
    for u in outer:
        rlo = rhi = 0.0
        for v in inner:
            j, i = (u, v) if by_rows else (v, u)
            rlo += P(xs[j], ys[i]) * Q(xs[j + 1], ys[i + 1]) * wy * wx
            rhi += P(xs[j + 1], ys[i + 1]) * Q(xs[j], ys[i]) * wy * wx
        lo += rlo
        hi += rhi
    return lo, hi


exact = (1 - 4 * math.exp(-3)) ** 2
fig, ax = plt.subplots(1, 2, figsize=(11, 4.6))
G = 120
img = [[P(A + (B - A) * (j + 0.5) / G, C + (D - C) * (i + 0.5) / G) * Q(A + (B - A) * (j + 0.5) / G,
        C + (D - C) * (i + 0.5) / G) for j in range(G)] for i in range(G)]
ax[0].imshow(img, origin="lower", extent=[A, B, C, D], cmap="viridis")
for k in range(9):
    t = 3 * k / 8
    ax[0].axvline(t, color="white", lw=0.6, alpha=0.7)
    ax[0].axhline(t, color="white", lw=0.6, alpha=0.7)
x0, x1, y0, y1 = 3 * 2 / 8, 3 * 3 / 8, 3 * 4 / 8, 3 * 5 / 8
ax[0].plot([x0, x1, x1, x0, x0], [y0, y0, y1, y1, y0], color="#ff7f0e", lw=2)
ax[0].plot([x0], [y0], "o", color="#ff7f0e")
ax[0].plot([x1], [y1], "s", color="#ff7f0e")
ax[0].annotate("floor: rising at ●,\nfalling at ■", (x1, y1), xytext=(1.6, 2.4), color="white",
               arrowprops=dict(arrowstyle="->", color="white"))
ax[0].set_title("(x·y)·e^(−(x+y)): rising times falling, in cells")
ax[0].set_xlabel("x")
ax[0].set_ylabel("y")
ns = list(range(1, 10))
gaps = [sums(n, True)[1] - sums(n, True)[0] for n in ns]
ax[1].semilogy(ns, gaps, "o-", color="#1f4e79", label="ceiling sum − floor sum")
ax[1].semilogy(ns, [gaps[0] * 2 ** -(n - 1) for n in ns], "--", color="grey", label="halving each step")
ax[1].set_xlabel("halvings n (grid 2^n × 2^n)")
ax[1].set_title("The cell gaps add up small")
ax[1].legend()
fig.tight_layout()
save_small(fig, "figures/swap-rising-falling.png", dpi=110)

print("exact area (1 - 4e^-3)^2 = %.6f" % exact)
for n in (3, 6, 9):
    lr, hr = sums(n, True)
    lc, hc = sums(n, False)
    print("n=%d  rows: %.6f .. %.6f   columns: %.6f .. %.6f   gap %.6f" % (n, lr, hr, lc, hc, hr - lr))
