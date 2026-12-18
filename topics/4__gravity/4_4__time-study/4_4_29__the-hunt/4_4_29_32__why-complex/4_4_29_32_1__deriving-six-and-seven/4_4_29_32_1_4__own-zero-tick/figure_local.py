"""Round 10: no signal from locality. The far cell is read in one of two frames; the members left here differ
({c, c} or {c + 1, c - 1}), but this cell's record does not (axiom 3a: a far reading writes nothing here). A tick
worked out from the record and counted member by member (axiom 1b) must give one total for both member lists,
which is no signalling. A cubic tick gives two totals, so it is not worked out from the record alone."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, ax = plt.subplots(figsize=(10, 4.6))
def box(x, y, w, h, text, col, fs=10):
    ax.add_patch(plt.Rectangle((x, y), w, h, color=col, alpha=0.25, ec=col, lw=1.5))
    ax.text(x + w / 2, y + h / 2, text, ha="center", va="center", fontsize=fs)
def arrow(x0, y0, x1, y1, col="#444", ls="-"):
    ax.annotate("", xy=(x1, y1), xytext=(x0, y0), arrowprops=dict(arrowstyle="->", color=col, lw=1.4, ls=ls))
BLUE, GREEN, RED, GREY = "#4a7bd0", "#3a9a5b", "#d0443a", "#888888"
box(0.2, 3.1, 2.6, 0.9, "far cell read\nin the flat frame", GREY)
box(0.2, 0.6, 2.6, 0.9, "far cell read\nin the turned frame", GREY)
box(3.6, 3.1, 2.2, 0.9, "members here\n{c, c}", BLUE)
box(3.6, 0.6, 2.2, 0.9, "members here\n{c + 1, c − 1}", BLUE)
box(3.6, 1.85, 2.2, 0.9, "this cell's record\n(the same: 3a)", GREEN)
arrow(2.8, 3.55, 3.6, 3.55); arrow(2.8, 1.05, 3.6, 1.05)
box(6.8, 1.85, 2.8, 0.9, "local tick T(record)\none total", GREEN)
arrow(5.8, 2.3, 6.8, 2.3, GREEN)
arrow(5.8, 3.55, 7.6, 2.75, BLUE); arrow(5.8, 1.05, 7.6, 1.85, BLUE)
ax.text(6.9, 3.6, "sum over members (1b)\nmust match", fontsize=9, color=BLUE)
ax.text(6.9, 0.55, "cubic: 2w·c³ against\n2w·c³ + 6w·c: two totals,\nso it reads the far frame", fontsize=9, color=RED)
ax.text(5.0, 4.4, "Same total either way = no signal (localTick_iff_noSignal)", ha="center", fontsize=11, weight="bold")
ax.set_xlim(0, 10); ax.set_ylim(0.2, 4.7); ax.axis("off")
fig.tight_layout()
save_small(fig, "figures/local_tick.png", dpi=110)
print("wrote figures/local_tick.png")
