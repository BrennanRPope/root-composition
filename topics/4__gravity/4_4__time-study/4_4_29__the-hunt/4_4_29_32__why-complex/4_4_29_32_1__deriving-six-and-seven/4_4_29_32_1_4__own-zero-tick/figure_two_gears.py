"""Round 62: two gears. The twelve places 30 degrees apart that a quarter-turn gear (blue, every third place) and a
third-turn gear (orange, every fourth place) reach together; Koide's eighth turn (45 degrees) and the leptons' phase
(two ninths of a radian, 12.73 degrees) marked, neither on a click. Beside it, today's numbers sorted into one piece
from each gear."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(13, 5.6), gridspec_kw={"width_ratios": [1, 1.25]})
t = [i * math.pi / 50 for i in range(101)]
a1.plot([math.cos(2 * x) for x in t], [math.sin(2 * x) for x in t], color="#ddd")
for n in range(12):
    ang = 2 * math.pi * n / 12
    q, th = n % 3 == 0, n % 4 == 0
    col = "#555" if q and th else ("#2a6ab0" if q else ("#d07a10" if th else "#bbb"))
    a1.plot(math.cos(ang), math.sin(ang), "o", color=col, ms=12 if (q or th) else 7)
for deg, lab, c in ((45, "45°: Koide's eighth turn", "#2a7a2a"), (math.degrees(2 / 9), "12.73°: two ninths of a radian", "#b04040")):
    r = math.radians(deg)
    a1.plot([0, 1.08 * math.cos(r)], [0, 1.08 * math.sin(r)], color=c, lw=2)
    a1.text(1.12 * math.cos(r), 1.12 * math.sin(r), lab, color=c, fontsize=9, va="center")
a1.plot([], [], "o", color="#2a6ab0", label="quarter gear's clicks"); a1.plot([], [], "o", color="#d07a10", label="third gear's clicks")
a1.plot([], [], "o", color="#bbb", label="the other places, 30° apart")
a1.legend(loc="lower left", fontsize=9, frameon=False)
a1.set_xlim(-1.3, 2.4); a1.set_ylim(-1.35, 1.3); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("two gears: twelve places; neither number sits on a click", fontsize=11)

a2.axis("off")
rows = [("number", "quarter gear", "third gear"),
        ("Koide's two thirds", "45°, half its click", "3 generations"),
        ("phase, two ninths of a radian", "the radian (the walk)", "1/3 × 2/3"),
        ("charges 0, −1/3, −2/3, −1", "—", "thirds of 3 slots"),
        ("generations 120° apart", "—", "its own click")]
for i, r in enumerate(rows):
    y = 0.9 - 0.16 * i
    for x, txt, c in ((0.0, r[0], "black"), (0.52, r[1], "#2a6ab0"), (0.82, r[2], "#d07a10")):
        a2.text(x, y, txt, fontsize=10 if i else 11, color=c if i else "black", weight="bold" if i == 0 else "normal", transform=a2.transAxes)
a2.text(0.0, 0.05, "Each number is one piece from each gear, or from the third gear alone.\nThe cell sets nothing the theory did not already set.", fontsize=10, transform=a2.transAxes)
a2.set_title("today's numbers, sorted by gear", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "two_gears.png")
