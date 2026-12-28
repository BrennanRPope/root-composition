"""The picture of 3.3.3.4.37: what stands behind the next reading, and the same on the page of a far reading."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.path.join(HERE, *[os.pardir] * 5, "tools"))
from figure_save import overlapping_words, save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, SOFT, GRID = "#1f2430", "#5d6472", "#c9cdd6"
BLUE, ORANGE, BOTH, GREEN = "#2a78d6", "#eb6834", "#7a5ea8", "#1baf7a"
cone = lambda x, t: {(x + d, t - k) for k in range(t + 1) for d in range(-k, k + 1, 2)}
fig, axs = plt.subplots(1, 2, figsize=(15, 5.4), gridspec_kw={"width_ratios": [1, 1.45]})
def dots(ax, xs, col, size=150):
    for e in all_events:
        if e[1] >= 5 and e[0] > 9: continue
        if xs[0] <= e[0] <= xs[1]: ax.scatter(*e, s=size, color=col(e), edgecolor="white", linewidth=1.5, zorder=3)
all_events = [(x, t) for t in range(7) for x in range(-8, 22) if (x + t) % 2 == 0]
L, R, B, N = (-1, 5), (1, 5), (0, 4), (0, 6)
def side(e): return GREEN if e == N else BOTH if e in cone(*L) & cone(*R) else BLUE if e in cone(*L) else ORANGE if e in cone(*R) else GRID
ax = axs[0]; dots(ax, (-7, 7), side)
for (p, name, dx, ha) in ((L, "left", -.45, "right"), (R, "right", .45, "left"), (N, "next", .45, "left")): ax.text(p[0] + dx, p[1] + .05, name, ha=ha, va="center", fontsize=13, color=INK, weight="bold")
ax.text(.38, 4.03, "before", fontsize=12, weight="bold", color=INK, va="center")
for p in (L, R): ax.plot([p[0], N[0]], [p[1], N[1]], color=INK, lw=1.4, zorder=1)
ax.set_title("What stands behind the next reading", fontsize=15, color=INK, loc="left", pad=26)
ax.text(-7, 6.75, "left and right, less what they both have, and itself", fontsize=12, color=SOFT)
ax.text(-7, -.85, "blue: only behind left    orange: only behind right", fontsize=12, color=INK); ax.text(-7, -1.6, "purple: behind both, which is what is behind before", fontsize=12, color=INK)
ax.set_xlim(-7.6, 7.6)
F = (9, 5); shared = cone(*F); cross = (5, 1)
ax = axs[1]
def page(e): return GREEN if e == N else GRID if e not in cone(*N) and e not in shared else "#8b909c" if e in shared else side(e)
dots(ax, (-7, 16), page, 120)
ax.scatter(*cross, s=420, facecolor="none", edgecolor=INK, linewidth=2, zorder=4)
ax.annotate("the one event where the edges meet:\nthis is the step they share", cross, xytext=(7.2, -.95), fontsize=12, color=INK, va="center", arrowprops=dict(arrowstyle="-", color=INK, lw=1.2, shrinkB=11))
ax.text(F[0] + .5, F[1] + .1, "a far clock's\nreading", fontsize=13, weight="bold", color=INK, va="center"); ax.text(.5, 6.05, "next", fontsize=13, weight="bold", color=INK, va="center")
ax.set_title("The same, on the page of a far reading", fontsize=15, color=INK, loc="left", pad=26)
ax.text(-7, 6.75, "what the far one already has (gray) is left out, and the rest adds up as before", fontsize=12, color=SOFT)
ax.set_xlim(-7.6, 16.6)
for ax in axs:
    ax.set_ylim(-1.9, 7.1); ax.set_aspect("equal"); ax.axis("off")
axs[0].annotate("", (-7.3, 6.2), (-7.3, 0), arrowprops=dict(arrowstyle="->", color=SOFT, lw=1.2)); axs[0].text(-7.45, 3, "later", rotation=90, ha="right", va="center", fontsize=11, color=SOFT)
fig.subplots_adjust(left=.01, right=.99, top=.9, bottom=.02, wspace=.03)
if words := overlapping_words(fig):
    raise SystemExit(f"words on top of each other: {words}")
save_small(fig, os.path.join(HERE, "figures", "co1_behind_the_next_reading.png"), dpi=120)
