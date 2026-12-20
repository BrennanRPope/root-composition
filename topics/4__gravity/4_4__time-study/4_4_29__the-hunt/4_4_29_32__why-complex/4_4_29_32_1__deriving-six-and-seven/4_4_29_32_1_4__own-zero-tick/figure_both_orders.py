"""Round 37: both orders from axiom 1. Left: the square on a + b split into four tiles, a meeting itself (a a), b meeting
itself (b b), and the two one-from-each tiles, a then b and b then a. A pair term with no first must give the two
tiles the same value, so each is half of ab + ba. Right: what round 35 rested on, before and after: the symmetric
product is now derived from axiom 1c; which values the generations carry and that the mass table is built from pair
terms are still readings."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 2, figsize=(12, 4.8), gridspec_kw={"width_ratios": [1, 1.3]})
ax = axes[0]
ax.set_aspect("equal"); ax.axis("off")
tiles = [((0, 1), 1.0, 0.6, "#4a7bd0", "a a"), ((1, 1), 0.6, 0.6, "#c0392b", "b a"),
         ((0, 0), 1.0, 1.0, "#c0392b", "a b"), ((1, 0), 0.6, 1.0, "#2a7a2a", "b b")]
x0 = {0: 0, 1: 1.0}; y0 = {1: 1.0, 0: 0}
for (i, j), w, h, c, lab in tiles:
    ax.add_patch(plt.Rectangle((x0[i], y0[j]), w, h, color=c, alpha=0.35, ec="k"))
    ax.text(x0[i] + w / 2, y0[j] + h / 2, lab, ha="center", va="center", fontsize=12)
ax.text(0.5, -0.12, "a", ha="center"); ax.text(1.3, -0.12, "b", ha="center")
ax.text(-0.1, 0.5, "b", va="center"); ax.text(-0.1, 1.3, "a", va="center")
ax.set_xlim(-0.3, 1.8); ax.set_ylim(-0.3, 1.8)
ax.set_title("(a + b)² = aa + (ab + ba) + bb: the pair tiles\nhave no first, so each is half of ab + ba", fontsize=10)

ax = axes[1]; ax.axis("off")
rows = [("Adds over a split collection (axiom 1b inside 1c)", "read from axiom 1", "#2a7a2a"),
        ("No first: one item from each (axiom 1c)", "read from axiom 1", "#2a7a2a"),
        ("A value meeting itself gives its own square", "read from axiom 1", "#2a7a2a"),
        ("So the pair term is half of ab + ba", "proved (round 37)", "#2a7a2a"),
        ("Each generation carries one tetrahedral turn", "still a reading", "#c0392b"),
        ("The mass table is built from pair terms", "still a reading", "#c0392b")]
for n, (txt, st, c) in enumerate(rows):
    y = 0.9 - n * 0.15
    ax.text(0.0, y, txt, fontsize=10, va="center")
    ax.text(1.0, y, st, fontsize=10, va="center", ha="right", color=c, weight="bold")
ax.set_xlim(0, 1); ax.set_ylim(0, 1)
ax.set_title("What round 35's Koide result rests on now", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "both_orders.png")
