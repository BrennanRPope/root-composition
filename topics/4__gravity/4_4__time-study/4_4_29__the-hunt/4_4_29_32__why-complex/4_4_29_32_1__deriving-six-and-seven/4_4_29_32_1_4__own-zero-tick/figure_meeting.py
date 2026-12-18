"""Figure for 4.4.29.32.1.4 round 8: why a pull is built from meetings with the neighbours (Lean: OwnZeroTick, section K).

Left: own zero. Cells at l = 1, x = 2, r = 4 and the same three moved by c = 3. An on-site spring, -x, pulls -2 and
then -5: it knows where zero sits. The meeting (l - x) + (r - x) pulls 1 both times. Middle: no signal on the pair.
The collections {(1, 1), (0, 0)} and {(1, 0), (0, 1)} have the same count and sums; the cross term (l - x)(r - x)
totals 1 against 0, the meeting 2 against 2. Right: what is left, the frame's rest plus n meetings of the two
differences. Saved as a 256-colour palette PNG. Run: python3 figure_meeting.py
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
SPRING, CROSS, MEET = "#e06666", "#f6b26b", "#7fb3d5"
spring = lambda x, l, r: -x
cross = lambda x, l, r: (l - x) * (r - x)
meet = lambda x, l, r: (l - x) + (r - x)

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6), gridspec_kw={"width_ratios": [1.2, 1, 1]})

ax = axes[0]
for row, c in ((1.0, 0), (0.0, 3)):
    l, x, r = 1 + c, 2 + c, 4 + c
    ax.plot([0, 8], [row, row], color="0.8", lw=1)
    ax.plot([0], [row], marker="|", ms=14, color="0.4")
    ax.text(0, row + 0.18, "zero", ha="center", fontsize=8, color="0.4")
    for v, name in ((l, "l"), (x, "x"), (r, "r")):
        ax.plot(v, row, "o", color="0.25" if name == "x" else "0.6", ms=9)
        ax.text(v, row - 0.22, name, ha="center", fontsize=9)
    ax.text(8.3, row + 0.08, f"spring −x: {spring(x, l, r)}", color=SPRING, fontsize=10)
    ax.text(8.3, row - 0.14, f"meeting: {meet(x, l, r)}", color=MEET, fontsize=10)
ax.text(4, -0.75, "moving the zero changes the spring's pull,\nnot the meeting's: own zero keeps differences only",
        ha="center", fontsize=9)
ax.set_xlim(-0.6, 12); ax.set_ylim(-1.1, 1.5); ax.axis("off")
ax.set_title("own zero rules out an on-site pull", fontsize=11)

ax = axes[1]
A = [(1, 1), (0, 0)]; B = [(1, 0), (0, 1)]
tot = lambda f, col: sum(f(0, d1, d2) for d1, d2 in col)
rows = [("cross term\n(l − x)(r − x)", tot(cross, A), tot(cross, B), CROSS), ("meeting\n(l − x) + (r − x)", tot(meet, A), tot(meet, B), MEET)]
for i, (name, ta, tb, col) in enumerate(rows):
    ax.bar(i * 3, ta, color=col, width=0.9, hatch=""); ax.bar(i * 3 + 1, tb, color=col, width=0.9, alpha=0.55)
    ax.text(i * 3, ta + 0.05, str(ta), ha="center"); ax.text(i * 3 + 1, tb + 0.05, str(tb), ha="center")
ax.set_xticks([0.5, 3.5]); ax.set_xticklabels([r[0] for r in rows], fontsize=9)
ax.text(0.5, 1.55, "1 against 0:\nthe far reading shows", ha="center", fontsize=9)
ax.text(3.5, 2.35, "2 against 2", ha="center", fontsize=9)
ax.text(2.0, -0.55, "solid: {(1, 1), (0, 0)}   pale: {(1, 0), (0, 1)}, same count and sums", ha="center", fontsize=8,
        color="0.35")
ax.set_ylim(-0.7, 2.9); ax.spines[["top", "right"]].set_visible(False); ax.set_ylabel("total pull")
ax.set_title("no signal on the pair rules out the cross term", fontsize=11)

ax = axes[2]
ax.axis("off")
ax.text(0.5, 0.78, "what is left", ha="center", fontsize=12)
ax.text(0.5, 0.55, "pull = rest  +  a·(l − x)  +  b·(r − x)", ha="center", fontsize=12, color=MEET)
ax.text(0.5, 0.40, "a and b whole numbers: a meeting of the two differences", ha="center", fontsize=9)
ax.text(0.5, 0.24, "favouring neither neighbour: a = b = n", ha="center", fontsize=9)
ax.text(0.5, 0.10, "n = 1 rides the wall (round 2)", ha="center", fontsize=9, color="0.35")
ax.set_title("a pull is a meeting with the neighbours", fontsize=11)

fig.tight_layout()
save_small(fig, os.path.join(here, "figures", "pull_from_meetings.png"))
print("wrote figures/pull_from_meetings.png")
