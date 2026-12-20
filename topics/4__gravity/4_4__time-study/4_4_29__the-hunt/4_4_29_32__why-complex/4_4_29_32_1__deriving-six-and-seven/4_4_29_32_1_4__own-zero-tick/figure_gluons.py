"""Round 30: colour's eight. Left: independent small turns of a three-part value for sets of the theory's pieces
(counted exactly in gluons.py): turns of space give 3, hops or tick differences alone give 2, and any of them with one
tick difference between members gives all 8 of colour's group. Middle: the powers of a whole quarter turn (4 points)
and of the fraction turn (3 + 4i)/5 (60 steps): the whole turn repeats, the fraction turn keeps landing on new
angles. Right: the layers: whole turns (finite, reorderings), fraction turns below them (fine, never repeating), where
continuous colour could live."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))

ax = axes[0]
rows = [l.rsplit(" ", 3) for l in (here / "gluons_output.txt").read_text().splitlines()]
names = [r[0].strip() for r in rows]; counts = [int(r[1]) for r in rows]
cols = ["#c0392b" if c == 8 else "#4a7bd0" for c in counts]
ax.barh(range(len(counts)), counts, color=cols)
ax.set_yticks(range(len(counts))); ax.set_yticklabels(names, fontsize=7)
ax.axvline(8, color="#2a7a2a", ls="--"); ax.text(8.1, len(counts) - 0.6, "colour: 8", color="#2a7a2a", fontsize=8)
ax.invert_yaxis(); ax.set_xlabel("independent small turns")
ax.set_title("One tick difference makes the eight", fontsize=10)

ax = axes[1]
t = np.linspace(0, 2 * np.pi, 300); ax.plot(np.cos(t), np.sin(t), color="#dddddd")
z = np.array([1j ** k for k in range(4)])
ax.plot(z.real, z.imag, "o", ms=9, color="#c0392b", label="whole quarter turn: 4 places")
w = np.array([((3 + 4j) / 5) ** k for k in range(60)])
ax.plot(w.real, w.imag, ".", ms=5, color="#2a7a2a", label="fraction turn (3+4i)/5: 60 steps, all new")
ax.set_aspect("equal"); ax.axis("off"); ax.legend(fontsize=7, loc="lower center", bbox_to_anchor=(0.5, -0.12))
ax.set_title("Whole turns repeat; a fraction turn never does", fontsize=10)

ax = axes[2]
ax.axis("off")
layers = [("whole turns", "finite: reorderings and sign flips\n(a finite colour group freezes)", "#c0392b"),
          ("fraction turns", "never repeat: turns as fine as you like\n(where eight small turns can live)", "#2a7a2a"),
          ("?", "what supplies the tick difference\nand the finer grain is open", "#888888")]
for k, (a, b, c) in enumerate(layers):
    y = 0.8 - 0.32 * k
    ax.add_patch(plt.Rectangle((0.05, y - 0.12), 0.9, 0.24, color=c, alpha=0.18))
    ax.text(0.1, y + 0.04, a, fontsize=10, color=c, weight="bold")
    ax.text(0.1, y - 0.06, b, fontsize=8, va="center")
ax.set_xlim(0, 1); ax.set_ylim(0, 1)
ax.set_title("Layers: a finer grain below the whole turns", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "gluons.png")
