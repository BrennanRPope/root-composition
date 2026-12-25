"""3.3.3.4.5 figures: two pages written in both orders; what a hidden order says about parallelograms."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, BLUE, ORANGE, RED = "#191919", "#666666", "#1f6fc4", "#d9620f", "#b3202c"
plt.rcParams.update({"font.size": 11, "text.color": INK})

fig, axes = plt.subplots(1, 2, figsize=(13, 4.9))
def pages(a, x, y, two):
    for i, t in enumerate(two):
        a.add_patch(plt.Rectangle((x + i * .62, y - .38), .56, .76, fc="white", ec=INK, lw=1.5)); a.text(x + i * .62 + .28, y, str(t).replace("-", "−"), ha="center", va="center", fontsize=13)
def go(a, p, q, colour, words, at, **k): a.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=colour, lw=2.2)); a.text(*at, words, color=colour, ha="center", va="center", **k)
def two_orders(a, title, name, f, close):
    u, v = 1, 2; top = [f(u + v), f(u - v)]; low = [f(u) + f(v), f(u) - f(v)]; ok = [abs(t) for t in top] == [abs(t) for t in low]
    a.text(-.1, 4.15, title, fontsize=13, weight="bold"); a.text(7, 4.15, "sizes seen", color=GREY, ha="center")
    pages(a, 0, 1.75, (u, v)); pages(a, 2.75, 3.2, (u + v, u - v)); pages(a, 5, 3.2, top); pages(a, 2.75, .3, (f(u), f(v))); pages(a, 5, .3, low)
    go(a, (1.25, 2.15), (2.65, 3.05), ORANGE, "sum and\ndifference", (1.35, 3)); go(a, (4.05, 3.2), (4.9, 3.2), BLUE, name, (4.47, 3.55), fontsize=9.5)
    go(a, (1.25, 1.35), (2.65, .45), BLUE, name, (1.35, .55)); go(a, (4.05, .3), (4.9, .3), ORANGE, "sum and\ndifference", (4.47, .78), fontsize=9.5)
    for y, t in ((3.2, top), (.3, low)): a.text(7, y, f"{abs(t[0])} and {abs(t[1])}", ha="center", va="center", fontsize=13, weight="bold", color=INK if ok else RED)
    a.text(7, 1.75, "the same" if ok else "not the same", ha="center", va="center", color=GREY if ok else RED)
    a.text(3.75, -.55, close, ha="center", va="top"); a.set_xlim(-.2, 7.8); a.set_ylim(-1, 4.6); a.axis("off")
two_orders(axes[0], "A rule that adds: double it", "double", lambda x: 2 * x, "Nobody can tell which was written first.")
two_orders(axes[1], "A rule that doesn't: times itself", "times itself", lambda x: x * x, "The sizes give the order away.")
fig.text(.5, .015, "Orange: the far step. Blue: the step here, on each page by itself.", ha="center", color=GREY)
fig.tight_layout(rect=(0, .04, 1, 1), w_pad=4); save_small(fig, os.path.join(here, "figures/hf1_two_orders.png"), dpi=125); plt.close(fig)

fig, axes = plt.subplots(1, 3, figsize=(13, 4.5))
u, v = (2, 1), (1, 2)
def shape(a, f, title):
    s = lambda p, q: (p[0] + q[0], p[1] + q[1]); U, V, W = f(u), f(v), f(s(u, v)); O = f((0, 0)); corner = s(U, V)
    for p, q, c in ((O, U, BLUE), (O, V, BLUE)): a.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=c, lw=2.2))
    a.plot([U[0], corner[0], V[0]], [U[1], corner[1], V[1]], color=GREY, lw=1.4, ls="--"); hit = W == corner
    a.annotate("", W, O, arrowprops=dict(arrowstyle="-|>", color=ORANGE if hit else RED, lw=2.4))
    return U, V, W, corner, hit
for a, f, title, names, lim in ((axes[0], lambda p: p, "Two arrows and their sum", ("u", "v", "u + v"), 4), (axes[1], lambda p: (2 * p[0] - p[1], p[0] + p[1]), "A rule that adds", ("f(u)", "f(v)", "f(u + v) = f(u) + f(v)"), 7),
                                 (axes[2], lambda p: (p[0] ** 2, p[1] ** 2), "A rule that doesn't", ("f(u)", "f(v)", "f(u + v)"), 10)):
    U, V, W, C, hit = shape(a, f, title); k = lim / 28
    a.text(U[0] + k, U[1] - k, names[0], color=BLUE, va="top"); a.text(V[0] - k, V[1] + k, names[1], color=BLUE, ha="right"); a.text(W[0], W[1] + k, names[2], color=ORANGE if hit else RED, ha="center", va="bottom")
    if not hit: a.plot(*C, "o", ms=8, color="white", mec=GREY, mew=1.5); a.text(C[0] + .5, C[1] - .3, "f(u) + f(v)", color=GREY, va="center")
    a.set_title(title, fontsize=12, color=INK, pad=14); a.set_aspect("equal"); a.set_xlim(-lim * .22, lim); a.set_ylim(-lim * .06, lim); a.axis("off")
fig.text(.5, .02, "A hidden order allows only rules that carry every parallelogram to a parallelogram, with the sum still at its far corner.", ha="center", color=GREY)
fig.subplots_adjust(left=.04, right=.98, top=.86, bottom=.13, wspace=.05); save_small(fig, os.path.join(here, "figures/hf2_parallelograms.png"), dpi=125)
