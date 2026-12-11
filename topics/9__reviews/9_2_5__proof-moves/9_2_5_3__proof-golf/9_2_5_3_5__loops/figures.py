"""Pictures for 9.2.5.3.5, proof golf: the loops move. Run: python3 figures.py (needs matplotlib, numpy).

loops.png
  Three turns, each with "times a" drawn on its coprime places (green). The step cuts the places into loops of the
  same length d, the first d with a^d = 1, so d divides phi(n):
    times 3 on the 10-turn: one loop of 4 (1 -> 3 -> 9 -> 7), and 4 divides phi(10) = 4;
    times 9 on the 10-turn: two loops of 2 (1 <-> 9, 3 <-> 7), and 2 divides 4;
    times 2 on the 7-turn:  two loops of 3 (1 -> 2 -> 4, 3 -> 6 -> 5), and 3 divides phi(7) = 6.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GREY = "#9aa0a6"
LOOP_COLOURS = ["#c99a06", "#2e6fbd", "#b03a2e"]

def loops(a, n):
    units = [x for x in range(n) if gcd(x, n) == 1]
    seen, out = set(), []
    for x in units:
        if x in seen:
            continue
        loop, y = [], x
        while y not in loop:
            loop.append(y); seen.add(y); y = a * y % n
        out.append(loop)
    return units, out

fig, axes = plt.subplots(1, 3, figsize=(15, 6.0))
for ax, (a, n) in zip(axes, [(3, 10), (9, 10), (2, 7)]):
    units, ls = loops(a, n)
    d = len(ls[0])
    assert all(len(l) == d for l in ls) and len(units) % d == 0 and pow(a, d, n) == 1
    assert all(pow(a, k, n) != 1 for k in range(1, d))
    pos = lambda j: (np.cos(np.pi / 2 - 2 * np.pi * j / n), np.sin(np.pi / 2 - 2 * np.pi * j / n))
    th = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(th), np.sin(th), color=GREY, lw=1)
    for j in range(n):
        x, y = pos(j)
        u = j in units
        ax.plot(x, y, "o", color="#1e8449" if u else GREY, ms=16 if u else 7, alpha=0.85 if u else 1)
        ax.text(1.2 * x, 1.2 * y, str(j), ha="center", va="center", fontsize=13, color="black" if u else GREY)
    for c, l in zip(LOOP_COLOURS, ls):
        for i, u in enumerate(l):
            (x0, y0), (x1, y1) = pos(u), pos(l[(i + 1) % len(l)])
            ax.annotate("", (0.86 * x1, 0.86 * y1), (0.86 * x0, 0.86 * y0),
                        arrowprops=dict(arrowstyle="->", color=c, lw=2.2, connectionstyle="arc3,rad=0.25"))
    ax.set_xlim(-1.45, 1.45); ax.set_ylim(-1.5, 1.45); ax.set_aspect("equal"); ax.axis("off")
    word = "one loop" if len(ls) == 1 else "%d loops" % len(ls)
    ax.set_title("times %d on the %d-turn: %s of %d\n%d divides φ(%d) = %d" % (a, n, word, d, d, n, len(units)),
                 fontsize=13)
    print("times %d mod %d: loops %s, d = %d, phi = %d" % (a, n, ls, d, len(units)))

fig.tight_layout(rect=(0, 0, 1, 0.95))
fig.savefig(OUT / "loops.png", dpi=110)
print("wrote loops.png")
