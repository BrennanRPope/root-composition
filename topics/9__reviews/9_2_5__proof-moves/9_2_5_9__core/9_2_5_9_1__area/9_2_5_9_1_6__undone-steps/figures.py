"""Page 9.2.5.9.1.6: what layer aggregates forget when steps can be undone.
Run: python3 figures.py (writes figures/, 256 colours). Every chain and height drawn is worked out here first, on fractions."""
import os
from fractions import Fraction as Q
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from unwind import Fractions, unwind, reads_nothing, heights, on_one_line

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE = "#1f2933", "#5b6770", "#d5dade"
BLUE, GREEN, AMBER, PURPLE, RED = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0", "#b83232"
K = Fractions()


def save(fig, name):
    save_small(fig, os.path.join(here, "figures", name), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)


def arrow(ax, p, q, col, lw=2.8, undone=False, z=5, size=17):
    ax.annotate("", [float(x) for x in q], [float(x) for x in p],
                arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, ls=(0, (3, 1.6)) if undone else "-", shrinkA=0, shrinkB=0, mutation_scale=size), zorder=z)


def step(*x): return tuple(Q(c) for c in x)


# 1. The trade
a, b, c = step(1, 2), step(2, 1), step(4, -1)
assert on_one_line(K, a, b, c) and reads_nothing(K, [(a, 1), (b, -1), (c, 1), (a, -1), (b, 1), (c, -1)])
fig, axs = plt.subplots(1, 3, figsize=(14, 4.4), gridspec_kw=dict(width_ratios=[1.25, 1, 1]))
ax = axs[0]
ax.plot([0.3, 4.7], [2.7, -1.7], color=GREY, lw=1.6, ls="--", zorder=1)
for v, col, name, dx, dy in [(a, BLUE, "a", 0.12, 0.2), (b, AMBER, "b", 0.15, 0.17), (c, GREEN, "c", 0.18, 0.12)]:
    arrow(ax, (0, 0), v, col, 3.2); ax.text(float(v[0]) + dx, float(v[1]) + dy, name, color=col, fontsize=19, weight="bold")
ax.plot(0, 0, "o", color=INK, ms=6, zorder=6)
ax.set_title("three steps from one point,\ntips on one line", fontsize=14, color=INK); ax.set_xlim(-0.4, 5.1); ax.set_ylim(-1.9, 3)
for ax, order, title in [(axs[1], [(a, 1, BLUE, "a"), (b, -1, AMBER, "undo b"), (c, 1, GREEN, "c")], "a, undo b, c"),
                         (axs[2], [(c, 1, GREEN, "c"), (b, -1, AMBER, "undo b"), (a, 1, BLUE, "a")], "c, undo b, a")]:
    x, y = Q(0), Q(0)
    for v, m, col, name in order:
        nx, ny = x + m * v[0], y + m * v[1]; arrow(ax, (x, y), (nx, ny), col, 3.2, m < 0); ax.plot(float(x), float(y), "o", color=INK, ms=6, zorder=6); x, y = nx, ny
    ax.plot(float(x), float(y), "o", color=INK, ms=6, zorder=6)
    ax.set_title(title, fontsize=16, weight="bold", color=INK); ax.set_xlim(-1.4, 4.4); ax.set_ylim(-2.4, 2.4)
for ax in axs: ax.set_aspect("equal"); ax.axis("off")
fig.text(0.68, 0.03, "different walks, the same layer aggregates (dashed: undone)", ha="center", fontsize=13, color=GREEN)
save(fig, "the-trade.png")

# 2. A closed chain coming undone, row by row
w, b1, a1, b2, a2 = step(2, 1), step(1, 1), step(-1, 1), step(2, 2), step(2, -1)
chain = [(w, 1), (b1, -1), (a1, 1), (b2, -1), (a2, 1), (w, -1), (b2, 1), (a2, -1), (b1, 1), (a1, -1)]
rows = unwind(K, chain); assert rows[0] == chain and rows[-1] == [] and all(set(y) <= set(x) for x, y in zip(rows, rows[1:]))
colour = {w: RED, b1: AMBER, a1: BLUE, b2: PURPLE, a2: GREEN}


def change(x, y):
    """Where one row becomes the next: a trade of places i and i + 2, or a cancelled pair at i and i + 1."""
    if len(x) == len(y):
        i, j = [n for n in range(len(x)) if x[n] != y[n]]; assert j == i + 2 and on_one_line(K, x[i][0], x[i + 1][0], x[j][0]); return i, j, "trade"
    i = next(n for n in range(len(x) - 1) if x[:n] + x[n + 2:] == y); assert x[i][0] == x[i + 1][0]; return i, i + 1, "cancel"


fig, ax = plt.subplots(figsize=(13, 8.6)); H, W = 1.5, 1.45
for r, row in enumerate(rows):
    y0 = -r * H; left = (10 - len(row)) / 2 * W
    if r + 1 < len(rows):
        i, j, kind = change(row, rows[r + 1])
        ax.add_patch(plt.Rectangle((left + i * W - 0.68, y0 - 0.66), (j - i) * W + 1.36, 1.32, fc="#fff4d6" if kind == "trade" else "#eceff1", ec="none", zorder=0))
        ax.text(left + len(row) * W - 0.45, y0, kind, fontsize=14, va="center", color=AMBER if kind == "trade" else GREY)
    for n, (v, m) in enumerate(row):
        cx = left + n * W; s = 0.24 * m; dx, dy = float(v[0]) * s, float(v[1]) * s
        arrow(ax, (cx - dx / 1, y0 - dy / 1), (cx + dx, y0 + dy), colour[v], 3, m < 0, size=15)
    if not row: ax.text(4.5 * W, y0 + 0.2, "nothing left", fontsize=15, ha="center", va="center", color=INK, weight="bold")
ax.set_xlim(-1.1, 10 * W + 1.4); ax.set_ylim(-(len(rows) - 1) * H - 0.4, 0.85); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("ten steps with the layer aggregates of standing still (dashed: undone)", fontsize=16, color=INK, weight="bold", pad=10)
save(fig, "coming-undone.png")

# 3. Heights over the floor, and the line through w
walls, pts, edges = heights(K, chain); t = next(n for n, x in enumerate(walls) if x == w)
P, E = [pts[5], pts[7], pts[9]], [(a2, b2), (a1, b1)]           # off the floor: between undoing w (point 5) and taking w (point 9)
hs = [p[t] for p in P]; assert pts[4][t] == 0 and pts[10][t] == 0 and all(hs) and [p[t] for p in pts[:5]] == [0] * 5
for (x, y), f, h in zip(E, hs, hs[1:]): assert all(h * (y[i] - w[i]) == f * (x[i] - w[i]) for i in (0, 1))
fig, axs = plt.subplots(1, 2, figsize=(14, 5.2), gridspec_kw=dict(width_ratios=[1.2, 1]))
ax = axs[0]; xs = [0, 1, 2, 3, 4]; ys = [0.0] + [float(h) for h in hs] + [0.0]; names = ["undo w", "take a₂,\nundo b₂", "take a₁,\nundo b₁", "take w"]
ax.axhline(0, color=GREY, lw=2, zorder=1); ax.text(4.58, 0.2, "the floor", fontsize=13, color=GREY, ha="right", va="bottom")
for n in range(4):
    arrow(ax, (xs[n], ys[n]), (xs[n + 1], ys[n + 1]), [RED, GREEN, BLUE, RED][n], 3, n == 0)
    mx, my = (xs[n] + xs[n + 1]) / 2, (ys[n] + ys[n + 1]) / 2
    ax.text(mx + [-0.12, 0.42, 0.1, 0.14][n], my + [0.55, -0.55, 0.45, -0.2][n], names[n], fontsize=13, color=[RED, GREEN, BLUE, RED][n], ha=["right", "left", "left", "left"][n], va="center")
for n in range(5):
    ax.plot(xs[n], ys[n], "o", color=INK, ms=8, zorder=6)
    if n in (1, 2, 3): ax.text(xs[n] + (0.1 if n == 1 else -0.12), ys[n] + (0.45 if n == 1 else -0.25), f"height {hs[n - 1]}".replace("-", "−"), fontsize=13, color=INK, ha="left" if n == 1 else "right", va="center")
ax.set_title("the points of the walk, by height", fontsize=15, weight="bold", color=INK); ax.set_xlim(-0.5, 4.6); ax.set_ylim(-7, 2.2); ax.axis("off")
ax = axs[1]
ax.plot([-1.5, 3], [1, 1], color=PALE, lw=2.5, zorder=1); ax.plot([2, 2], [-1.5, 2.5], color=PALE, lw=2.5, zorder=1)
for v, col, name, dx, dy in [(w, RED, "w", 0.14, 0.2), (a1, BLUE, "a₁", 0, 0.25), (b1, AMBER, "b₁", 0, 0.25), (a2, GREEN, "a₂", 0.18, 0), (b2, PURPLE, "b₂", 0.18, 0)]:
    ax.plot(float(v[0]), float(v[1]), "o", color=col, ms=12, zorder=5); ax.text(float(v[0]) + dx, float(v[1]) + dy, name, fontsize=17, color=col, weight="bold", ha="center" if dx == 0 else "left", va="center")
ax.text(0.45, 0.55, "b₁ is one third as far\nfrom w as a₁", fontsize=12, color=GREY, ha="center", va="center")
ax.text(2.2, 0.1, "b₂ is half as far as a₂,\non the other side", fontsize=12, color=GREY, ha="left", va="center")
ax.set_title("the tips of the steps", fontsize=15, weight="bold", color=INK); ax.set_xlim(-1.7, 4.6); ax.set_ylim(-1.6, 2.6); ax.set_aspect("equal"); ax.axis("off")
save(fig, "heights-and-lines.png")
print("three checks on chains passed; rows:", len(rows), "| heights:", [str(h) for h in hs])
