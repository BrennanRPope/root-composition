"""3.3.3.4.20 figure: a plane's four parts as the corners of a square with two mirrors passing them on; and where the thing that follows a path is found in a plane."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True); res = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, GREEN, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#1d8a5b", "#e4e4e4"
plt.rcParams.update({"font.size": 15, "text.color": INK, "axes.edgecolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig = plt.figure(figsize=(8.6, 12.9)); g = fig.add_gridspec(2, 1, height_ratios=(1, 1.35), left=.12, right=.96, top=.96, bottom=.175, hspace=.2)
a = fig.add_subplot(g[0]); a.set_title("One tick is two mirrors", loc="left", fontsize=18)
def cell(x, y, w=1.0):
    a.add_patch(plt.Rectangle((x - w, y - w), 2 * w, 2 * w, fc="#f5f5f5", ec=SOFT, lw=2, zorder=0))
    P = {(i, j): (x + (i - .5) * 1.05, y + (j - .5) * 1.05) for i in (0, 1) for j in (0, 1)}
    for q in P.values(): a.plot(*q, "o", ms=17, color=INK, zorder=3)
    return P
def pass_on(p, q, color): a.annotate("", q, p, arrowprops=dict(arrowstyle="<|-|>", color=color, lw=3, shrinkA=11, shrinkB=11, mutation_scale=17), zorder=2)
P = cell(0, 0)
for j in (0, 1): pass_on(P[0, j], P[1, j], ORANGE); pass_on(P[j, 0], P[j, 1], GREEN)
a.text(-1, 1.45, "1. inside a cell", ha="left", fontsize=16)
X = 4.3; C = cell(X, -.0); R = cell(X + 2.5, 0); U = cell(X, 2.5)
for j in (0, 1): pass_on(C[1, j], R[0, j], ORANGE); pass_on(C[j, 1], U[j, 0], GREEN)
a.text(X + 1.35, 2.5, "2. to the next cell", ha="left", va="center", fontsize=16)
a.text(-1.1, -1.35, "Four parts a cell, one for each set of directions.\nOrange passes along one direction, green along the other.", va="top", linespacing=1.4)
a.set_xlim(-1.1, 8.3); a.set_ylim(-2.4, 3.6); a.set_aspect("equal"); a.axis("off")
b = fig.add_subplot(g[1]); H = np.array(res["hump"]); m = H.shape[0] // 2; v = res["root"] * res["ticks"]; t = np.linspace(0, 2 * np.pi, 300)
b.imshow(H ** .5, origin="lower", extent=(-m - .5, m + .5, -m - .5, m + .5), cmap=LinearSegmentedColormap.from_list("b", ["#ffffff", "#b9d3ee", BLUE, "#0b2f59"]), interpolation="nearest")
b.plot(v * np.cos(t), v * np.sin(t), color=ORANGE, lw=2.2); b.set_title(f"In a plane, after {res['ticks']} ticks", loc="left", fontsize=18)
b.set_xticks([-40, 0, 40]); b.set_yticks([-40, 0, 40]); b.set_xlabel("cells from the start", color=GREY)
fig.text(.12, .115, "Where a thing that began in a small hump is found,\nif nobody looks before.\nOrange circle: the root of the strength, in cells a tick.\nThe grid is square, and the front is round.", va="top", linespacing=1.4)
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/hl1_two_mirrors.png"), dpi=105)
