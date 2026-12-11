"""Pictures for 9.2.5.3.6, proof golf: Fermat by necklaces. Run: python3 figures.py (needs matplotlib, numpy).

necklaces.png (p = 5 beads, a = 2 colours)
  The 2^5 = 32 strings of 5 beads in two colours, drawn as necklaces (the clasp at the top, read clockwise).
  Each row is one loop: spinning a string one bead (first bead to the back) moves it one step along its row, and after
  5 spins it is back. The two one-colour strings (left) don't move. The other 30 fall into 6 loops of 5, so 5 divides
  2^5 - 2 = 30. Rows are grouped by how many black beads they have, k = 1..4: C(5, k) = 5, 10, 10, 5 strings, which
  is 1, 2, 2, 1 loops. That is the "groups of p" fact (p divides the middle layers C(p, k)) seen as necklaces.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from itertools import product
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
P, A = 5, 2
INK, GREY, GOLD = "#222222", "#9aa0a6", "#c99a06"

spin = lambda s: s[1:] + s[:1]
strings = list(product(range(A), repeat=P))
fixed = [s for s in strings if spin(s) == s]
loops, seen = [], set()
for s in strings:
    if s in seen or s in fixed:
        continue
    loop, t = [], s
    while t not in loop:
        loop.append(t); seen.add(t); t = spin(t)
    loops.append(loop)
assert len(strings) == A ** P and len(fixed) == A and all(len(l) == P for l in loops)
loops.sort(key=lambda l: (sum(l[0]), l))
for k in range(1, P):
    n = sum(1 for l in loops if sum(l[0]) == k)
    assert n * P == comb(P, k)

def necklace(ax, cx, cy, s, r=0.32):
    th = np.linspace(0, 2 * np.pi, 100)
    ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=GREY, lw=1)
    for i, b in enumerate(s):
        t = np.pi / 2 - 2 * np.pi * i / P
        ax.plot(cx + r * np.cos(t), cy + r * np.sin(t), "o", ms=9, mfc=INK if b else "white", mec=INK, mew=1.4)

fig, ax = plt.subplots(figsize=(12, 8.2))
rows = len(loops)
for j, s in enumerate(fixed):
    necklace(ax, 0, -(j * 1.2 + 2.2), s)
ax.text(0, 0.3, "one colour\n(don't move)", ha="center", va="bottom", fontsize=12)
for r, loop in enumerate(loops):
    y = -r * 1.0
    for i, s in enumerate(loop):
        necklace(ax, 2 + i * 1.0, y, s)
        if i < P - 1:
            ax.annotate("", (2 + (i + 1) * 1.0 - 0.38, y), (2 + i * 1.0 + 0.38, y),
                        arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.6))
    ax.annotate("", (2 - 0.1, y + 0.36), (2 + (P - 1) * 1.0 + 0.1, y + 0.36),
                arrowprops=dict(arrowstyle="->", color=GOLD, lw=1.2, connectionstyle="arc3,rad=0.12"))
    k = sum(loop[0])
    if r == 0 or sum(loops[r - 1][0]) != k:
        n = sum(1 for l in loops if sum(l[0]) == k)
        ax.text(2 + P * 1.0 + 0.1, y - (n - 1) * 0.5, "%d black: C(5,%d) = %d strings = %d loop%s of 5"
                % (k, k, comb(P, k), n, "" if n == 1 else "s"), va="center", fontsize=12)
ax.set_xlim(-0.8, 12.5); ax.set_ylim(-rows + 0.3, 1.2); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("All 32 strings of 5 beads in 2 colours. A spin moves a string one step along its row.\n"
             "2 don't move; the other 30 make 6 loops of 5, so 5 divides 2⁵ − 2 = 30", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "necklaces.png", dpi=110)
print("fixed:", fixed)
for l in loops:
    print("loop:", ["".join(map(str, s)) for s in l])
print("wrote necklaces.png")
