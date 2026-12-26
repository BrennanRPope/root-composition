"""3.3.3.4.21 figures. hm1: a far cell coasts from u through z to 2z - u; a straight pull keeps its three readings in line, a bent one lets the middle fall off by the gap that shows the order. hm2: the values along one step on dials 0 and 1, joined by their count."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small, overlapping_words
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, SOFT = "#191919", "#666666", "#1f6fc4", "#d9620f", "#e4e4e4"
plt.rcParams.update({"font.size": 16, "text.color": INK})
U, Z = 1, 3; X = np.array([U, Z, 2 * Z - U])
fig = plt.figure(figsize=(8.6, 12.4)); g = fig.add_gridspec(3, 1, height_ratios=(.62, 1, 1), left=.05, right=.97, top=.955, bottom=.03, hspace=.24)

a = fig.add_subplot(g[0]); a.set_title("Far away, a clock just coasts", loc="left", fontsize=19)
a.plot([0, 6.1], [0, 0], color=SOFT, lw=4, zorder=0)
for x, n in zip(X, ("before", "now", "next")):
    a.plot(x, 0, "o", ms=22, color=INK if n != "next" else "white", mec=INK, mew=2.5, zorder=3); a.text(x, -.62, n, ha="center", va="center")
for p, q in zip(X, X[1:]):
    a.annotate("", (q, .12), (p, .12), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=2.5, shrinkA=14, shrinkB=14, mutation_scale=20, connectionstyle="arc3,rad=-.35")); a.text((p + q) / 2, .98, "same step", ha="center", va="center", color=GREY)
a.set_xlim(0, 7.95); a.set_ylim(-1, 1.35); a.axis("off")

def panel(k, title, pull, color, say):
    b = fig.add_subplot(g[k]); b.set_title(title, loc="left", fontsize=19); t = np.linspace(.4, 5.25, 200); y = pull(X)
    b.plot(t, pull(t), color=color, lw=4, zorder=2)
    b.plot(X[[0, 2]], y[[0, 2]], "--", color=GREY, lw=2, zorder=1)
    for x, h in zip(X, y): b.plot([x, x], [0, h], color=SOFT, lw=3, zorder=0); b.plot(x, h, "o", ms=15, color=INK, zorder=4)
    mid = (y[0] + y[2]) / 2
    if abs(mid - y[1]) > .05:
        b.plot(Z, mid, "o", ms=15, color="white", mec=INK, mew=2.5, zorder=4)
        b.plot([Z, Z], [y[1], mid], color=ORANGE, lw=9, zorder=3, solid_capstyle="butt")
    for x, n in zip(X, ("before", "now", "next")): b.text(x, -.28, n, ha="center", va="center", color=GREY)
    b.text(6, 1.95, say, va="center", linespacing=1.4)
    b.set_xlim(0, 7.95); b.set_ylim(-.5, 4.1); b.axis("off")
panel(1, "A straight pull: the three stay in line", lambda x: .4 + .6 * x, BLUE, "No gap:\nnobody can\ntell which\nend went\nfirst.")
panel(2, "A bent pull: the middle falls off", lambda x: .12 + .148 * x ** 2, ORANGE, "The gap\ntells which\nend went\nfirst.")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/hm1_coasting_clock.png"), dpi=105)

fig = plt.figure(figsize=(8.6, 6.6)); a = fig.add_axes([.03, .02, .94, .9]); a.set_title("The same steps on two dials", loc="left", fontsize=19)
def ruler(y, at, words, color, name, above):
    a.plot([at(-.35), at(3.25)], [y, y], color=SOFT, lw=5, zorder=0, solid_capstyle="round"); a.text(-.55, y + (.72 if above else -1.05), name, color=color)
    for n in range(4):
        a.plot(at(n), y, "o", ms=20, color="white" if n == 3 else color, mec=color, mew=2.5, zorder=3); a.text(at(n), y - .42, words[n], ha="center", va="center")
flat, stretched = lambda n: 2.0 * n, lambda n: 6.0 * (2 ** n - 1) / 7
ruler(3, flat, ["0", "1", "2", "3"], BLUE, "Dial zero: each step adds one", True)
ruler(0, stretched, ["0", "1", "3", "7"], ORANGE, "Dial one: each step is twice as long as the last", False)
for n in range(4): a.plot([flat(n), stretched(n)], [2.3, .3], color=GREY, lw=1.6, ls=":", zorder=0)
a.text(-.55, -1.6, "Counted in steps, both clocks coast the same way:\ntwo steps, then three. One proof does for every dial.", va="top", linespacing=1.4)
a.set_xlim(-.6, 7.3); a.set_ylim(-2.75, 4.2); a.axis("off")
assert not (bad := overlapping_words(fig)), bad
save_small(fig, os.path.join(here, "figures/hm2_same_steps_two_dials.png"), dpi=105)
