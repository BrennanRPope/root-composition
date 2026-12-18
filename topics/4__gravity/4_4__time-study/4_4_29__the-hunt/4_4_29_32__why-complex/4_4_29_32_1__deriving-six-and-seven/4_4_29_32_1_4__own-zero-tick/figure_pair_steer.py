"""Figure for 4.4.29.32.1.4 round 9: no signal on the pair, built from one shared record (Lean: OwnZeroTick, section L).

Left: the near pair's two displacements (d1, d2), rest (0, 0), one step a = b = 1. The flat far frame leaves the four
corners; the frame that joins ++ with -- leaves the rest twice and the two cross corners. Same count, same sums.
Middle: the cross term d1*d2 totalled over each far frame. Flat, steer-left and steer-right all give 0; only the
joined frame shows -2. The meeting d1 + d2 gives 0 every time. Right: what it gives, every midpoint, so a straight line
in both differences, so a meeting. Saved as a 256-colour palette PNG. Run: python3 figure_pair_steer.py
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
FLAT, JOIN, CROSS, MEET = "0.55", "#8e7cc3", "#f6b26b", "#7fb3d5"

frames = {
    "flat": [(1, 1), (1, -1), (-1, 1), (-1, -1)],
    "steer right\nalone": [(1, 0), (1, 0), (-1, 0), (-1, 0)],
    "steer left\nalone": [(0, 1), (0, 1), (0, -1), (0, -1)],
    "joined\n(++ with −−)": [(0, 0), (0, 0), (1, -1), (-1, 1)],
}
for name, pts in frames.items():  # every frame: same count, same sums
    assert len(pts) == 4 and sum(p[0] for p in pts) == 0 and sum(p[1] for p in pts) == 0

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6), gridspec_kw={"width_ratios": [1, 1.2, 1]})

ax = axes[0]
for (x, y) in frames["flat"]:
    ax.plot(x, y, "o", ms=16, mfc="none", mec=FLAT, mew=2)
ax.plot([1, -1], [-1, 1], "o", ms=9, color=JOIN)
ax.plot(0, 0, "o", ms=9, color=JOIN)
ax.text(0.15, -0.22, "×2", color=JOIN, fontsize=10)
for (x, y) in ((1, 1), (-1, -1)):
    ax.annotate("", xy=(0.12 * x, 0.12 * y), xytext=(0.85 * x, 0.85 * y),
                arrowprops=dict(arrowstyle="->", color=JOIN, lw=1.5))
ax.axhline(0, color="0.85", lw=1, zorder=0); ax.axvline(0, color="0.85", lw=1, zorder=0)
ax.set_xlim(-1.7, 1.7); ax.set_ylim(-1.7, 1.7); ax.set_aspect("equal")
ax.set_xlabel("left difference d₁"); ax.set_ylabel("right difference d₂")
ax.text(0, -1.55, "rings: flat far frame   dots: joined far frame\nsame count, same sums, same near mix",
        ha="center", fontsize=8, color="0.35")
ax.set_title("one shared record, two far frames", fontsize=11)

ax = axes[1]
names = list(frames)
xs = range(len(names))
crossT = [sum(x * y for x, y in frames[n]) for n in names]
meetT = [sum(x + y for x, y in frames[n]) for n in names]
ax.bar([i - 0.18 for i in xs], crossT, width=0.36, color=CROSS, label="cross term d₁·d₂")
ax.bar([i + 0.18 for i in xs], meetT, width=0.36, color=MEET, label="meeting d₁ + d₂")
ax.axhline(0, color="0.5", lw=1)
ax.set_xticks(list(xs)); ax.set_xticklabels(names, fontsize=9)
for i in xs:
    if crossT[i] == 0:
        ax.text(i - 0.18, 0.06, "0", ha="center", fontsize=9, color=CROSS)
    ax.text(i + 0.18, 0.06, "0", ha="center", fontsize=9, color=MEET)
ax.text(3 - 0.18, -2.25, "−2", ha="center", fontsize=10)
ax.text(1, 0.6, "steering one neighbour at a time\nlets the cross term through", ha="center", fontsize=9)
ax.set_ylim(-2.6, 1.2); ax.spines[["top", "right"]].set_visible(False); ax.set_ylabel("total pull here")
ax.legend(fontsize=8, loc="lower left", frameon=False)
ax.set_title("only the joined frame catches the cross term", fontsize=11)

ax = axes[2]
ax.axis("off")
ax.text(0.5, 0.82, "what it gives", ha="center", fontsize=12)
ax.text(0.5, 0.64, "Q(c + v) + Q(c − v) = 2·Q(c)", ha="center", fontsize=12, color=JOIN)
ax.text(0.5, 0.52, "at every rest c, in every whole-number direction v", ha="center", fontsize=9)
ax.text(0.5, 0.36, "→ a straight line in both differences", ha="center", fontsize=10)
ax.text(0.5, 0.24, "→ pull = rest + a meeting with the neighbours", ha="center", fontsize=10, color=MEET)
ax.text(0.5, 0.10, "round 8's assumption, now built (round 6's way)", ha="center", fontsize=9, color="0.35")
ax.set_title("no signal on the pair, from the record", fontsize=11)

fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "pair_steering.png"))
print("wrote figures/pair_steering.png")
