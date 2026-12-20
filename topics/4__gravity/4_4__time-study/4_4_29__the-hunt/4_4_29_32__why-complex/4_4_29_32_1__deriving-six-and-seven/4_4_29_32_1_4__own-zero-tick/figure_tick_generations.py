"""Round 41: a tick difference between generations. Left: a third-turn ticked 0, 1, 2 times: no turn, the turn, the
turn reversed; ticked three times it is back to no turn. Middle: three generations ticked n, n + d, n + 2d times: with
a tick difference d, the three tick counts land on all three of those, so one generation is reversed and another
stops. Right: Koide's quotient of the resulting tables: 2/3 only with no tick difference (round 39's 30-degree
tables), 8/9 with one, against the leptons' 2/3 at 12.73 degrees; round 35's 15-degree tables never appear."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))
ax = axes[0]; ax.set_aspect("equal"); ax.axis("off")
for i, (lab, sense) in enumerate([("ticked 0 times:\nno turn", 0), ("ticked once:\nthe turn", 1), ("ticked twice:\nreversed", -1)]):
    x = i * 1.6
    ax.add_patch(plt.Circle((x, 0), 0.45, fill=False, color="#555", lw=1.5))
    if sense:
        ax.annotate("", xy=(x + 0.3 * sense, 0.45), xytext=(x - 0.3 * sense, 0.45),
                    arrowprops=dict(arrowstyle="->", lw=2, color="#c0392b" if sense > 0 else "#4a7bd0"))
    ax.text(x, -0.85, lab, ha="center", fontsize=9)
ax.set_xlim(-0.8, 4.0); ax.set_ylim(-1.4, 1.2)
ax.set_title("A third-turn has three tick states", fontsize=10)

ax = axes[1]; ax.axis("off")
rows = [("gen 1", "n", "the turn"), ("gen 2", "n + d", "reversed"), ("gen 3", "n + 2d", "no turn")]
for i, (g, t, st) in enumerate(rows):
    y = 0.75 - i * 0.25
    ax.text(0.05, y, g, fontsize=11, va="center")
    ax.text(0.35, y, "ticked " + t, fontsize=11, va="center")
    ax.text(0.95, y, st, fontsize=11, va="center", ha="right",
            color={"the turn": "#c0392b", "reversed": "#4a7bd0", "no turn": "#888"}[st])
ax.text(0.5, 0.05, "with d = 1 or 2, the three counts are all three tick states\n(the order depends on n)",
        ha="center", fontsize=9)
ax.set_xlim(0, 1); ax.set_ylim(0, 1)
ax.set_title("A tick difference reverses one generation\nand stops another", fontsize=10)

ax = axes[2]
vals = [2 / 3, 8 / 9]
ax.bar([0, 1], vals, color=["#888", "#c0392b"])
ax.axhline(2 / 3, color="k", ls=":", lw=0.8)
ax.text(1.45, 2 / 3 + 0.01, "leptons, 2/3", ha="right", fontsize=8)
for x, v, t in zip([0, 1], vals, ["2/3 (30° tables)", "8/9"]):
    ax.text(x, v + 0.02, t, ha="center", fontsize=9)
ax.set_xticks([0, 1]); ax.set_xticklabels(["no tick difference", "a tick difference"], fontsize=9)
ax.set_ylim(0, 1.05); ax.set_ylabel("Koide's quotient")
ax.set_title("The tick never reaches the 15° tables", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "tick_generations.png")
