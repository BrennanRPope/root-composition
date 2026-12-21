"""Round 53: one principle, moving as much as staying. A two-by-two grid: rows are the generations' cone and the
tick, columns are reading the principle by adding (one straight step) and by compounding (many small meetings). Each
cell draws the hand or arrow and gives the number it leads to; the two that match the leptons, the cone by adding
(Koide's 2/3) and the tick by compounding (2/9 of a radian), are in green."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(2, 2, figsize=(11, 9))
t = np.linspace(0, 2 * np.pi, 200)
cells = [(0, 0, "generations' cone, by adding", math.pi / 4, "45° to the diagonal\nQ = 2/3: matches the leptons", True, False),
         (0, 1, "generations' cone, by compounding", 1.0, "57.3° to the diagonal\nQ = 1.14: misses", False, True),
         (1, 0, "tick, by adding (one straight step)", math.pi / 4, "45° per tick\nphase 10.00°: misses", False, False),
         (1, 1, "tick, by compounding (many small meetings)", 1.0, "1 radian per tick\nphase 12.73°: matches", True, True)]
for r, c, title, ang, text, ok, comp in cells:
    ax = axs[r][c]
    col = "#2a7a2a" if ok else "#b04040"
    ax.plot(np.cos(t), np.sin(t), color="#ddd")
    ax.plot([0, 1], [0, 0], color="#2a6ab0", lw=3)
    if comp:
        z = [1 + 0j]
        for _ in range(12):
            z.append(z[-1] * (1 + 1j / 12))
        z = np.array(z); ax.plot(z.real, z.imag, "-o", color="#d07a10", ms=3)
    else:
        ax.plot([1, 1], [0, 1], color="#d07a10", lw=3)
    ax.annotate("", xy=(math.cos(ang), math.sin(ang)), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=col, lw=2.5))
    ax.text(0.55, -0.12, "staying part", color="#2a6ab0", fontsize=9, ha="center")
    ax.text(1.05, 0.5, "moving part", color="#d07a10", fontsize=9)
    ax.text(-1.0, -0.75, text, color=col, fontsize=11)
    ax.set_xlim(-1.1, 1.7); ax.set_ylim(-1.1, 1.3); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=11, color=col)
fig.suptitle("moving as much as staying: a state's parts add, a tick's meetings compound", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "one_principle.png")
