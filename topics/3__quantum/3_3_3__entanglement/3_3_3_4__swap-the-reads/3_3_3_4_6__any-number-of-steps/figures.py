"""3.3.3.4.6 figure: one log on four strands, written in two orders, and the one table both give."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from steps import LOG, BEFORE, START, HAD, FLIP, SHEAR, matrix, finish, legal
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY = "#191919", "#666666"; COLOUR = {HAD: "#257de0", FLIP: "#f47230", SHEAR: "#00a37f"}
plt.rcParams.update({"font.size": 11, "text.color": INK})

orders = list(legal(7, BEFORE)); first = (0, 1, 2, 3, 4, 5, 6)
last = max(orders, key=lambda o: sum(abs(o.index(e) - first.index(e)) for e in range(7)))
steps = [(p, matrix(m)) for p, m in LOG]; T1, T2 = finish(START, 4, steps, first), finish(START, 4, steps, last); assert T1 == T2
HEIGHT = [.7, 1.0, .7, 1.0, 2.5, 2.7, 2.3]
fig, axes = plt.subplots(1, 3, figsize=(13, 4.7), gridspec_kw={"width_ratios": [1.2, 1.2, 1]})
def log(a, order, title):
    at = [(LOG[e][0] * 1.5, HEIGHT[e]) for e in range(7)]
    for p in range(4): a.plot([p * 1.5] * 2, [0, 3.4], color="#c9c9c9", lw=5, solid_capstyle="round", zorder=0); a.text(p * 1.5, -.22, "ABCD"[p], ha="center", va="top", color=GREY)
    for d, e in BEFORE:
        if LOG[d][0] != LOG[e][0]: a.annotate("", at[e], at[d], arrowprops=dict(arrowstyle="-|>", color="#8a8a8a", lw=1.6, shrinkA=15, shrinkB=15))
    for e, (x, y) in enumerate(at):
        a.plot(x, y, "o", ms=27, color=COLOUR[LOG[e][1]], mec="white", mew=2, zorder=3); a.text(x, y, order.index(e) + 1, color="white", ha="center", va="center", fontsize=13, weight="bold", zorder=4)
    a.set_title(title, fontsize=12, color=INK); a.set_xlim(-.6, 5.1); a.set_ylim(-.6, 3.6); a.axis("off")
log(axes[0], first, "One write order"); log(axes[1], last, "Another")
a = axes[2]; a.set_title("The table after either", fontsize=12, color=INK)
for (p, q, r, s), v in T1.items():
    x, y = 2 * r + s, 3 - (2 * p + q); a.add_patch(plt.Rectangle((x, y), .93, .93, fc="#f3f3f3" if v == 0 else "#dbe9fb" if v > 0 else "#fde3d5", ec="white")); a.text(x + .465, y + .465, str(v).replace("-", "−"), ha="center", va="center", fontsize=13)
for k in range(4):
    a.text(k + .465, 4.06, format(k, "02b"), ha="center", color=GREY, fontsize=9.5); a.text(-.12, 3 - k + .465, format(k, "02b"), ha="right", va="center", color=GREY, fontsize=9.5)
a.text(1.96, 4.38, "entries on C and D", ha="center", color=GREY, fontsize=9.5); a.text(-.62, 1.96, "entries on A and B", rotation=90, va="center", ha="center", color=GREY, fontsize=9.5)
a.set_xlim(-.9, 4.1); a.set_ylim(-.3, 4.9); a.set_aspect("equal"); a.axis("off")
fig.text(.36, .035, "Dots: steps, numbered in the order written. Blue: sum and difference. Orange: a quarter turn. Green: a slide.\nGrey arrows, and each strand upward: happened before.", ha="center", color=GREY)
fig.tight_layout(rect=(0, .09, 1, 1)); save_small(fig, os.path.join(here, "figures/ma1_one_table.png"), dpi=125)
print(first, last, len(orders))
