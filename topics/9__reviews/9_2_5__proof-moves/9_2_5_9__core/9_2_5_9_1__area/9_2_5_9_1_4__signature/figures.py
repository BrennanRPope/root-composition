"""Page 9.2.5.9.1.4: the filling rule in every layer, and what layer aggregates pin down.
Run: python3 figures.py (writes figures/, 256 colours). Every number and claim drawn is worked out here first, on fractions."""
import os
from fractions import Fraction as Q
from itertools import product
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, PALE = "#1f2933", "#5b6770", "#d5dade"
BLUE, GREEN, AMBER, PURPLE, RED = "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0", "#b83232"


def save(fig, name):
    save_small(fig, os.path.join(here, "figures", name), dpi=130, bbox_inches="tight", facecolor="white"); plt.close(fig)


def arrow(ax, p, q, col, lw=2.8, z=5):
    ax.annotate("", q, p, arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=17), zorder=z)


def sums(steps, word):
    """The iterated sum of a chain at a word; a letter is a tuple of directions, read as their product."""
    if not word: return Q(1)
    if not steps: return Q(0)
    v, a = steps[0], Q(1)
    for d in word[0]: a *= v[d]
    return sums(steps[1:], word) + a * sums(steps[1:], word[1:])


def same_layer_aggregates(a, b):
    n = max(len(a), len(b)) + 1
    return all(sums(a, w) == sums(b, w) for m in range(1, n + 1) for w in product([(0,), (1,)], repeat=m))


# 1. Interleavings are the ways across a rectangle; a diagonal is a corner
def crossings(p, q):
    if p == 0 and q == 0: return [[(0, 0)]]
    out = []
    for dx, dy in [(1, 0), (0, 1), (1, 1)]:
        if p >= dx and q >= dy: out += [[(0, 0)] + [(x + dx, y + dy) for x, y in c] for c in crossings(p - dx, q - dy)]
    return out


def word_of(path):
    first, second = ["across", "up"], ["back"]
    return [tuple((first[a[0]],) if b[0] > a[0] else ()) + (tuple((second[a[1]],)) if b[1] > a[1] else ()) for a, b in zip(path, path[1:])]


D = {"across": 0, "up": 1, "back": 2}
chain = [(Q(2), Q(1), Q(1)), (Q(1), Q(3), Q(-1)), (Q(-1), Q(2), Q(4)), (Q(3), Q(1), Q(2))]
ways = sorted(crossings(2, 1), key=lambda c: (len(c) < 4, [-x for x, _ in c]))
val = lambda w: sums(chain, [tuple(D[d] for d in letter) for letter in w])
assert val([("across",), ("up",)]) * val([("back",)]) == sum(val(word_of(c)) for c in ways)
assert len(ways) == 5 and sum(len(c) == 4 for c in ways) == 3

fig, axs = plt.subplots(1, 5, figsize=(14, 3.9))
for ax, c in zip(axs, ways):
    for x in range(3): ax.plot([x, x], [0, 1], color=PALE, lw=1.6, zorder=1)
    for y in range(2): ax.plot([0, 2], [y, y], color=PALE, lw=1.6, zorder=1)
    for a, b in zip(c, c[1:]):
        diag = b[0] > a[0] and b[1] > a[1]
        arrow(ax, a, b, AMBER if diag else (BLUE if b[0] > a[0] else GREEN), 3.4)
    merged = len(c) < 4
    ax.text(1, -0.28, ", ".join(" × ".join(l) for l in word_of(c)), ha="center", va="top", fontsize=11.5, color=AMBER if merged else INK)
    ax.set_xlim(-0.12, 2.12); ax.set_ylim(-0.62, 1.12); ax.set_aspect("equal"); ax.axis("off")
fig.text(0.42, 0.86, "every way across, side by side: kept by chains of steps and by curves", ha="center", fontsize=13, color=INK)
fig.text(0.79, 0.86, "ways with a diagonal: a corner", ha="center", fontsize=13, color=AMBER)
fig.text(0.79, 0.14, "weight k on dial k, and 0 for a curve", ha="center", fontsize=12, color=AMBER)
fig.text(0.42, 0.14, "(across, up)  times  (back)  =  the sum of all five", ha="center", fontsize=12, color=GREY)
save(fig, "ways-across.png")

# 2. What layer aggregates forget, and what they don't
U, V = (Q(2), Q(1)), (Q(1), Q(1, 2))
A, B = (Q(0), Q(-1)), (Q(3, 2), Q(1, 2))
base, swap, turn = [U, V, A, B], [V, U, A, B], [U, A, V, B]
assert same_layer_aggregates(base, swap) and not same_layer_aggregates(base, turn)
fig, axs = plt.subplots(1, 3, figsize=(14, 4.1))
for ax, steps, title, note, ok in [(axs[0], base, "a walk", "two steps on one line, then two turns", None),
                                   (axs[1], swap, "same layer aggregates", "the two steps on one line trade places", True),
                                   (axs[2], turn, "other layer aggregates", "the short step moved past a turn", False)]:
    x = y = 0.0
    for s in steps:
        nx, ny = x + float(s[0]), y + float(s[1])
        arrow(ax, (x, y), (nx, ny), {U: BLUE, V: AMBER, A: GREEN, B: PURPLE}[s], 3.4)
        ax.plot([x], [y], "o", color=INK, ms=5.5, zorder=6); x, y = nx, ny
    ax.plot([x], [y], "o", color=INK, ms=5.5, zorder=6)
    ax.set_title(title, fontsize=16, weight="bold", color=INK if ok is None else GREEN if ok else RED, pad=8)
    ax.text(2.25, -0.62, note, ha="center", fontsize=12, color=GREY)
    ax.set_xlim(-0.2, 4.8); ax.set_ylim(-0.75, 1.75); ax.set_aspect("equal"); ax.axis("off")
save(fig, "what-it-forgets.png")

# 3. Finding the first step: the reading of a chain is a chain of lines, and the first step's line is flat
def readings(steps, v0):
    c = 1 / v0[0]
    return [1 - c * s[0] for s in steps]


slopes = readings(base, U)
assert slopes[0] == 0 and readings(swap, U)[0] != 0 and readings(swap, U)[1] == 0
cols = [BLUE, AMBER, GREEN, PURPLE]
fig, axs = plt.subplots(1, 2, figsize=(13, 4.6), sharey=True)
for ax, steps, title in [(axs[0], base, "the first walk"), (axs[1], swap, "the other walk, same layer aggregates")]:
    ms, r = readings(steps, U), Q(1)
    pts = [r]
    for m in reversed(ms): r = m * r; pts.append(r)
    pts.reverse()
    names = {U: BLUE, V: AMBER, A: GREEN, B: PURPLE}
    for t, s in enumerate(steps):
        ax.plot([t, t + 1], [float(pts[t]), float(pts[t + 1])], color=names[s], lw=4, solid_capstyle="round", zorder=4)
        ax.text(t + 0.5, 1.22, f"× {ms[t]}", ha="center", fontsize=14, color=names[s], weight="bold" if ms[t] == 0 else None)
    ax.axhline(0, color=GREY, lw=1.2, ls="--", zorder=1)
    ax.plot(range(5), [float(p) for p in pts], "o", color=INK, ms=6, zorder=6)
    ax.text(4.12, float(pts[4]), "start at 1,\nread backwards", fontsize=11, color=GREY, ha="left", va="center")
    w = ms.index(0)
    ax.annotate("the wall: this step\nis the one we look for", (w + 0.5, float(pts[w + 1]) / 2), (0.1, 0.72), fontsize=12, color=BLUE, ha="left",
                arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.4))
    ax.set_title(title, fontsize=15, weight="bold", color=INK, pad=22); ax.set_xlim(-0.2, 5.3); ax.set_ylim(-0.15, 1.35); ax.axis("off")
    assert pts[0] == 0
save(fig, "found-at-the-wall.png")
print("ways across a 2 by 1 rectangle:", len(ways), "| three checks on layer aggregates passed")
