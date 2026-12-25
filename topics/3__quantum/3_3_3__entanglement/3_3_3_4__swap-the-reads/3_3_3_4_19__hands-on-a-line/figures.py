"""3.3.3.4.19 figure: the tick of a line as turn, step, turn back; and where a strand is found as the ticks go by."""
import os, sys, pathlib, math
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#e4e4e4"
plt.rcParams.update({"font.size": 12, "text.color": INK, "axes.edgecolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig = plt.figure(figsize=(13, 9)); g = fig.add_gridspec(2, 3, height_ratios=(1, 1.25), hspace=.32, wspace=.16)
a = fig.add_subplot(g[0, :]); a.set_title("One tick of a line: turn the two parts in every cell, step one part over, turn back", loc="left", fontsize=13)
X = [2.6 * j for j in range(5)]; rows = (3.3, 2.2, 1.1, 0)
for j, x in enumerate(X):
    for y in rows: a.plot(x - .32, y, "o", ms=15, color=BLUE); a.plot(x + .32, y, "o", ms=15, color=ORANGE)
    a.text(x, 3.72, "cell", ha="center", color=GREY)
    a.plot([x - .32, x + .32], [2.75, 2.75], color=INK, lw=9, solid_capstyle="round")
    for d in (-.32, .32):
        a.plot([x + d, x + d], [3.3, 2.2], color=SOFT, lw=3, zorder=0); a.plot([x + d, x + d], [1.1, 0], color=SOFT, lw=3, zorder=0)
    a.plot([x - .32, x - .32], [2.2, 1.1], color=BLUE, lw=2.4, zorder=0)
    a.plot([x - .32, x + .32], [.55, .55], color=INK, lw=9, solid_capstyle="round")
    if j: a.annotate("", (X[j - 1] + .37, 1.2), (x + .27, 2.12), arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.4, shrinkA=0, shrinkB=0))
for y, w in ((2.75, "turn"), (1.65, "step"), (.55, "turn back")): a.text(-.85, y, w, ha="right", va="center", fontsize=14)
a.text(11.05, 2.75, "The dots are a cell's two parts:\nhow it moved (blue) and how far\nit stood off the cell before\nit (orange).", va="center"); a.text(11.05, .75, "If nothing stepped, the two turns\nwould undo each other. All that\nhappens comes from the step.", va="center")
a.set_xlim(-2.4, 14.6); a.set_ylim(-.35, 4); a.axis("off")
cmap = LinearSegmentedColormap.from_list("b", ["#ffffff", "#b9d3ee", BLUE, "#0b2f59"]); T = 60
for i, (k, m, w) in enumerate(((3, 1, "1/10"), (1, 1, "1/2"), (1, 2, "4/5"))):
    N = k * k + m * m; L = 2 * T + 5; c = L // 2; A, S = np.zeros(L), np.zeros(L); A[c] = 1; rows = []
    for _ in range(T + 1):
        rows.append(A ** 2 + S ** 2); P, Q = k * A - m * S, m * A + k * S; H = np.roll(Q, -1); A, S = (k * P + m * H) / N, np.roll(k * H - m * P, 1) / N
    p = fig.add_subplot(g[1, i]); p.imshow(np.array(rows)[:, c - T:c + T + 1] ** .4, origin="lower", aspect="auto", cmap=cmap, extent=(-T - .5, T + .5, -.5, T + .5), interpolation="nearest")
    t = np.array([0, T]); p.plot(t, t, color=GREY, lw=1.2, ls="--"); p.plot(-t, t, color=GREY, lw=1.2, ls="--"); v = math.sqrt(m * m / N); p.plot(v * t, t, color=ORANGE, lw=1.4); p.plot(-v * t, t, color=ORANGE, lw=1.4)
    p.set_title(f"strength {w}", loc="left", fontsize=13); p.set_xlabel("cells from the start", color=GREY); p.set_xlim(-T, T); p.set_ylim(0, T); p.set_xticks([-T, 0, T])
    if i == 0: p.set_ylabel("ticks", color=GREY)
    else: p.set_yticks([])
fig.text(.125, .045, "Where a strand is found, tick after tick, if nobody looks before. Dashed: one cell a tick, the fastest anything goes. Orange: the root of the strength.", color=GREY)
save_small(fig, os.path.join(here, "figures/hl1_turn_step_turn_back.png"), dpi=110, bbox_inches="tight")
