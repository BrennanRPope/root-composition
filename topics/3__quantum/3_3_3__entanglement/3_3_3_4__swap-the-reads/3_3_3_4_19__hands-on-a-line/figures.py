"""3.3.3.4.19 figure: the tick of a line as turn, step, turn back; and where the thing that follows the path is found as the ticks go by."""
import os, sys, pathlib, math
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#e4e4e4"
plt.rcParams.update({"font.size": 14, "text.color": INK, "axes.edgecolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig = plt.figure(figsize=(8.6, 11.4)); g = fig.add_gridspec(2, 3, height_ratios=(1.25, 1), left=.1, right=.98, top=.955, bottom=.17, hspace=.2, wspace=.14)
a = fig.add_subplot(g[0, :]); a.set_title("One tick of a line: turn, step, turn back", loc="left", fontsize=17)
X = [2.6 * j for j in range(4)]; levels = (3.3, 2.2, 1.1, 0)
for j, x in enumerate(X):
    for y in levels: a.plot(x - .36, y, "o", ms=17, color=BLUE); a.plot(x + .36, y, "o", ms=17, color=ORANGE)
    a.text(x, 3.66, "cell", ha="center", color=GREY)
    for y in (2.75, .55): a.plot([x - .36, x + .36], [y, y], color=INK, lw=10, solid_capstyle="round")
    for d in (-.36, .36):
        for top in (3.3, 1.1): a.plot([x + d, x + d], [top, top - 1.1], color=SOFT, lw=3, zorder=0)
    a.plot([x - .36, x - .36], [2.2, 1.1], color=BLUE, lw=2.6, zorder=0)
    if j: a.annotate("", (X[j - 1] + .44, 1.2), (x + .28, 2.11), arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.6, shrinkA=0, shrinkB=0, mutation_scale=16))
for y, w in ((2.75, "turn"), (1.65, "step"), (.55, "turn\nback")): a.text(-.8, y, w, ha="right", va="center", fontsize=17)
a.text(-2, -.45, "Two dots a cell: how it moved (blue), and how far it stood off\nthe cell before it (orange). If nothing stepped, the two turns\nwould undo each other.", va="top", linespacing=1.35)
a.set_xlim(-2, 8.5); a.set_ylim(-1.75, 3.95); a.axis("off")
cmap = LinearSegmentedColormap.from_list("b", ["#ffffff", "#b9d3ee", BLUE, "#0b2f59"]); T = 60
for i, (k, m, w) in enumerate(((3, 1, "1/10"), (1, 1, "1/2"), (1, 2, "4/5"))):
    N = k * k + m * m; L = 2 * T + 5; c = L // 2; A, S = np.zeros(L), np.zeros(L); A[c] = 1; rows = []
    for _ in range(T + 1):
        rows.append(A ** 2 + S ** 2); P, Q = k * A - m * S, m * A + k * S; H = np.roll(Q, -1); A, S = (k * P + m * H) / N, np.roll(k * H - m * P, 1) / N
    p = fig.add_subplot(g[1, i]); p.imshow(np.array(rows)[:, c - T:c + T + 1] ** .4, origin="lower", aspect="auto", cmap=cmap, extent=(-T - .5, T + .5, -.5, T + .5), interpolation="nearest")
    t = np.array([0, T]); v = math.sqrt(m * m / N)
    for e in (1, -1): p.plot(e * t, t, color=GREY, lw=1.4, ls="--"); p.plot(e * v * t, t, color=ORANGE, lw=1.8)
    p.set_title(f"strength {w}", loc="left", fontsize=15); p.set_xlim(-T, T); p.set_ylim(0, T); p.set_xticks([-40, 0, 40]); p.set_yticks([20, 40, 60] if i == 0 else [])
    if i == 0: p.set_ylabel("ticks", color=GREY)
    if i == 1: p.set_xlabel("cells from the start", color=GREY)
fig.text(.1, .085, "Where the thing that follows the path is found, if nobody looks before.\nDashed: one cell a tick, the fastest anything goes.\nOrange: the root of the strength.", va="top", linespacing=1.35)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/hl1_turn_step_turn_back.png"), dpi=110)
