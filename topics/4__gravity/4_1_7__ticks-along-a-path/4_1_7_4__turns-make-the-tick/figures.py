"""Pictures for 4.1.7.4 (the turns make the tick). Run by hand: python3 figures.py (needs matplotlib)."""
import math, pathlib, sys
from math import comb
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY, SAND = "#1f5fa8", "#c8640f", "#5b6470", "#e9e3c9"
at = lambda right, left: (right - left, right + left)          # a place on the grid of light: across, and up in time


def grid(ax, right, left):
    for i in range(right + 1): ax.plot(*zip(at(i, 0), at(i, left)), color="#d5dae1", lw=1, zorder=0)
    for j in range(left + 1): ax.plot(*zip(at(0, j), at(right, j)), color="#d5dae1", lw=1, zorder=0)


def end_to_end(steps=12, stay=12 / 13, turn=5 / 13):
    fig, (left, right) = plt.subplots(1, 2, figsize=(12.4, 5.8), gridspec_kw=dict(width_ratios=[1, 1.15])); rng = np.random.default_rng(4)
    for color, lw, n in ((GREY, 1.1, 26), (ORANGE, 3, 1)):
        for _ in range(n):
            way, x, line = rng.integers(2) * 2 - 1, 0, [(0, 0)]
            for t in range(steps): way = -way if rng.random() < .3 else way; x += way; line.append((x, t + 1))
            left.plot(*zip(*line), color=color, lw=lw, alpha=.45 if color == GREY else 1, zorder=1 if color == GREY else 3)
    left.plot(0, 0, "o", color="black", ms=9, zorder=5); left.set_aspect("equal"); left.axis("off"); left.text(0, -1.5, "each step at the speed of light:\\ngo on, or turn".replace("\\n", "\n"), ha="center", va="top", fontsize=12.5, color=GREY); left.set_title(f"{2 ** steps:,} zigzags of {steps} steps", fontsize=13.5)
    p = 0j; pts = [p]
    for n in range(steps + 1): p += comb(steps, n) * stay ** (steps - n) * turn ** n * 1j ** n; pts.append(p)
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        if abs(b - a) > .02: right.annotate("", (b.real, b.imag), (a.real, a.imag), arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.4, mutation_scale=13, shrinkA=0, shrinkB=0))
        if i < 6: m = (a + b) / 2; off = [(-.1, .13), (.1, 0), (0, .1), (-.1, 0), (0, -.13), (.1, 0)][i]; right.text(m.real + off[0], m.imag + off[1], ("no turn", "one", "two", "three", "four", "five")[i], fontsize=11.5, color=ORANGE, ha=("right", "left", "center", "right", "center", "left")[i], va="center")
    ring = np.linspace(0, 2 * np.pi, 200); right.plot(np.cos(ring), np.sin(ring), color=BLUE, lw=1.2, ls="--"); right.annotate("", (p.real, p.imag), (0, 0), arrowprops=dict(arrowstyle="-|>", color=BLUE, lw=3.4, mutation_scale=20, shrinkA=0, shrinkB=0), zorder=6); right.plot(0, 0, "o", color="black", ms=9, zorder=7)
    pts = np.array(pts); right.set_xlim(min(pts.real.min(), -1.1) - .25, pts.real.max() + .45); right.set_ylim(min(pts.imag.min(), -1.1) - .2, pts.imag.max() + .35); right.set_aspect("equal"); right.axis("off"); right.set_title("Their arrows, end to end, by how often they turn: one arrow long", fontsize=13.5)
    fig.tight_layout(); save_small(fig, HERE / "tt1_end_to_end.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def little_squares():
    fig, axes = plt.subplots(1, 2, figsize=(12, 6.4))
    for ax, (right, left), (i, j), words in ((axes[0], (6, 6), (4, 2), "one observer: 6 and 6"), (axes[1], (9, 4), (6, 1), "another: 9 and 4")):
        grid(ax, right, left)
        for a in range(right):
            for b in range(left): ax.plot(*at(a + 1, b), "o", color=ORANGE if (a + 1, b) == (i, j) else "#e7b48a", ms=9 if (a + 1, b) == (i, j) else 5.5, zorder=4)
        ax.plot(*zip(at(0, 0), at(0, j), at(i, j), at(i, left), at(right, left)), color=ORANGE, lw=3, zorder=3); ax.plot(*zip(at(0, 0), at(right, left)), color=BLUE, lw=3, zorder=2)
        for p in (at(0, 0), at(right, left)): ax.plot(*p, "o", color="black", ms=10, zorder=5)
        ax.set_aspect("equal"); ax.axis("off"); ax.set_title(words + "\n36 places to turn back, 6 ticks", fontsize=13)
    fig.tight_layout(); save_small(fig, HERE / "tt2_little_squares.png", dpi=105, bbox_inches="tight"); plt.close(fig)


def wave(size=150, weight=-.012):
    k = np.ones((size + 1, size + 1))
    for a in range(size):
        for b in range(size): k[a + 1, b + 1] = k[a + 1, b] + k[a, b + 1] + (weight - 1) * k[a, b]
    fig, ax = plt.subplots(figsize=(8.6, 5.6)); a, b = np.meshgrid(range(size + 1), range(size + 1), indexing="ij")
    ax.pcolormesh(a - b, a + b, k, cmap="RdBu_r", vmin=-.5, vmax=.5, shading="gouraud"); ax.set_ylim(0, size); ax.set_xlim(-size, size)
    for ticks in (45, 90): x = np.linspace(-size, size, 400); y = np.sqrt(x ** 2 + ticks ** 2); ax.plot(x, y, color="black", lw=1.3, ls="--")
    ax.text(0, 30, "along a dashed line: the same number of ticks", ha="center", fontsize=11.5, color="black", bbox=dict(fc="white", ec="none", alpha=.85, pad=2)); ax.set_aspect("equal"); ax.axis("off"); save_small(fig, HERE / "tt3_wave.png", dpi=95, bbox_inches="tight"); plt.close(fig)


if __name__ == "__main__":
    end_to_end(); little_squares(); wave()
