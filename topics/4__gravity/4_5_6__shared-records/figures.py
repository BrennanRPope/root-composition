"""4.5.6 figures, from results.json (run checks.py first) and small worked histories."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Polygon
import history as hy

here = os.path.dirname(os.path.abspath(__file__))
res = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, AQUA, LINE = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#d9d9d9"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": LINE, "axes.labelcolor": GREY,
                     "xtick.color": GREY, "ytick.color": GREY})
out = lambda f, name: (f.tight_layout(), save_small(f, os.path.join(here, "figures", name), dpi=130), plt.close(f))


def clean(a):
    for s in ("top", "right"): a.spines[s].set_visible(False)
    a.grid(axis="y", color="#eeeeee"); a.set_axisbelow(True)


# sh1: three logs as sets, with the detour
fig, ax = plt.subplots(1, 2, figsize=(12, 4.6))
a = ax[0]
for (x, y), c, n in (((0, 0), BLUE, "A"), ((1.25, 0), AQUA, "B"), ((2.5, 0), ORANGE, "C")):
    a.add_patch(Circle((x, y), 1, fc=c, alpha=0.18, ec="none")); a.add_patch(Circle((x, y), 1, fc="none", ec=c, lw=2))
    a.text(x, 1.12, f"{n}'s log", ha="center", color=INK)
rng = np.random.default_rng(3)
for x, y in ((-.6, .2), (-.5, -.4), (-.2, .5), (.6, .15), (.65, -.25), (1.25, .45), (1.25, -.4), (1.85, .1), (1.9, -.3), (2.9, .3), (3.1, -.3), (2.8, -.1)):
    alone = abs(x - 1.25) < .01
    a.plot([x], [y], "o", ms=9 if alone else 7, color=INK if not alone else "#dc3c3d")
a.annotate("entries only B has:\na detour", xy=(1.25, -.48), xytext=(1.25, -1.62), ha="center", fontsize=10.5, arrowprops=dict(arrowstyle="->", color=GREY))
a.set_xlim(-1.2, 3.7); a.set_ylim(-1.8, 1.45); a.set_aspect("equal"); a.axis("off")
a.set_title("Apart = entries one log has and the other lacks", fontsize=12)
a = ax[1]; P = {"A": (0, 0), "B": (2, 1.35), "C": (4, 0)}
for p, q, c, s, off in (("A", "C", INK, "A to C: 10", (0, -.28)), ("A", "B", GREY, "A to B: 7", (-.75, .12)), ("B", "C", GREY, "B to C: 7", (.75, .12))):
    (x, y), (u, v) = P[p], P[q]; a.plot([x, u], [y, v], color=c, lw=2.4 if c == INK else 1.8); a.text((x + u) / 2 + off[0], (y + v) / 2 + off[1], s, ha="center")
for k, c in (("A", BLUE), ("B", AQUA), ("C", ORANGE)):
    a.plot(*P[k], "o", ms=24, color=c); a.text(*P[k], k, ha="center", va="center", color="white", weight="bold")
a.text(2, -.95, "7 + 7 = 10 + 2 × 2, the two entries only B has", ha="center", fontsize=11)
a.set_xlim(-.6, 4.6); a.set_ylim(-1.2, 1.8); a.axis("off"); a.set_title("Going round by B never helps, and the excess is counted", fontsize=12)
out(fig, "sh1_apart.png")


# sh2: one history, flat, with the two readings
def draw(a, h, i, j, title):
    T = len(h); n = h[-1][0]
    wid = [w for w, _, _ in h]; X = lambda t, c: (c - (wid[t] - 1) / 2)
    pi, pj = hy.past(h, i), hy.past(h, j); met = None
    for t, (w, o, _) in enumerate(h):
        for c in range(o, w - 1, 2):
            k = T - 1 - t
            ini = k < len(pi) and pi[k][0] <= c and c + 1 <= pi[k][1]; inj = k < len(pj) and pj[k][0] <= c and c + 1 <= pj[k][1]
            col = AQUA if ini and inj else BLUE if ini else ORANGE if inj else "#cfcfcf"
            a.plot([X(t, c), X(t, c + 1)], [t, t], color=col, lw=5 if col != "#cfcfcf" else 3.2, solid_capstyle="round")
            if ini and inj and met is None or (ini and inj and t > met): met = t
    a.text(X(T - 1, i) + .5, T - .3, "place 1", ha="center", color=INK, fontsize=10.5); a.text(X(T - 1, j) + .5, T - .3, "place 2", ha="center", color=INK, fontsize=10.5)
    a.plot([X(T - 1, i) + .5, (X(met, max(pi[T - 1 - met][0], pj[T - 1 - met][0])) + X(met, min(pi[T - 1 - met][1], pj[T - 1 - met][1]))) / 2, X(T - 1, j) + .5],
           [T - .65, met + .5, T - .65], color="#dc3c3d", lw=2, ls="--")
    a.set_ylim(-1, T + .4); a.set_xlim(-n / 2 - 1, n / 2 + 1); a.axis("off"); a.set_title(title, fontsize=12)
fig, ax = plt.subplots(1, 2, figsize=(13, 5.2))
draw(ax[0], hy.history(40, [0] * 14, np.random.default_rng(0)), 11, 27, "A flat history")
g = np.random.default_rng(8); draw(ax[1], hy.history(18, [.07] * 14, g), 13, 29, "A growing history: the pasts meet sooner")
fig.text(.5, .015, "Each bar is a meeting; time runs up. Blue, orange: one place's past. Green: the past both share (what counting reads).\n"
         "Red dashes: the cheapest cut round the stretch between them (what ties read).", ha="center", fontsize=10.5, color=INK)
fig.tight_layout(rect=(0, .09, 1, 1)); save_small(fig, os.path.join(here, "figures/sh2_two_readings.png"), dpi=130); plt.close(fig)

# sh3: agreement
fig, ax = plt.subplots(1, 2, figsize=(12.5, 4.7)); x = np.linspace(0, 140, 71)
cases = (("flat", [0] * 80, BLUE, "flat"), ("steady", [.01] * 80, ORANGE, "growing 1% a layer"), ("stops", [.02] * 40 + [0] * 40, AQUA, "grew 2% a layer, then stopped"))
for name, growth, c, lab in cases:
    p = np.array([hy.predicted(growth, v) for v in x]); r = res[name]
    ax[0].plot(x, 80 - p[:, 0], color=c, lw=2); ax[0].plot(r["gaps"], np.array(r["tie"]) / 2, "o", color=c, ms=8, mec="white", mew=1.5, label=lab)
    ax[1].plot(x, p[:, 1], color=c, lw=2); ax[1].plot(r["gaps"], r["count"], "o", color=c, ms=8, mec="white", mew=1.5, label=lab)
ax[0].set_title("Ties: layers back to the first shared past", fontsize=12, loc="left"); ax[0].set_ylabel("half the tie of the stretch between")
ax[1].set_title("Counting: meetings in both pasts", fontsize=12, loc="left"); ax[1].set_ylabel("meetings")
for a in ax: a.set_xlabel("cells between the two places now"); clean(a); a.set_ylim(0)
ax[0].legend(frameon=False, title="dots: read from the history\nlines: the known space", title_fontsize=10, fontsize=10)
out(fig, "sh3_agreement.png")

# sh4: the fair grid
fig, a = plt.subplots(figsize=(7.6, 4.8)); T = 18; r5 = 5 ** .5
a.add_patch(Polygon([(-18, 0), (0, 18), (18, 0)], fc=BLUE, alpha=.10, ec="none"))
a.plot([-18, 0, 18], [0, 18, 0], color=BLUE, lw=2); a.plot([-18 / r5, 0, 18 / r5], [0, 18, 0], color="#dc3c3d", lw=2, ls="--")
phi = (1 + r5) / 2; k = np.arange(-120, 121); p, q = np.meshgrid(k, k); u, v = (p + q * phi) / phi, (p + q * (1 - phi)) * phi
t, xx = (u + v) / 2, (v - u) / 2; m = (t > 0) & (t < 18.6) & (abs(xx) < 20); a.plot(xx[m], t[m], "o", ms=4, color="#b5b5b5")
a.text(13.3, 9, bbox=dict(fc="white", ec="none", pad=1.5), s="light's reach:\nwhat counting sees", fontsize=10); a.text(0, 19.1, "one place", fontsize=10.5, ha="center")
a.text(0, 2, "strands' reach:\n45% of light", ha="center", fontsize=10, bbox=dict(fc="white", ec="none", pad=1.5))
a.set_xlim(-20.5, 24); a.set_ylim(-.5, 20.5); a.axis("off"); a.set_title("On the fair grid, strands can't keep up with light", fontsize=12)
out(fig, "sh4_fair_grid.png")
