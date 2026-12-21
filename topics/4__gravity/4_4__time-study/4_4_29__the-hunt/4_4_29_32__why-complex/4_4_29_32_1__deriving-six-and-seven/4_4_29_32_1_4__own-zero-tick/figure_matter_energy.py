"""Round 75: how energy is stored in matter. Left, on a log scale: the cell size the springs of one electron's field
would need to hold its whole rest energy, 4.5 fm, against the classical electron radius, the proton's size and the
measured bound on the electron's size. Right: a whole turn round a loop of 12 cells under nudges to the cells' turns:
small nudges never change the count, large ones do, so the circulation cannot leak away bit by bit."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import math, random

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.6))
rows = [("cell size the springs need", 4.47, "#b04040"), ("classical electron radius", 2.82, "#999999"),
        ("proton radius", 0.84, "#999999"), ("electron size, measured bound", 1e-3, "#2a7a2a")]
for i, (n, v, c) in enumerate(rows):
    a1.barh(3 - i, v, color=c, height=0.5); a1.text(v * 1.3, 3 - i, "%g fm" % v, va="center", fontsize=9)
a1.set_xscale("log"); a1.set_xlim(5e-4, 60); a1.set_yticks([3, 2, 1, 0]); a1.set_yticklabels([r[0] for r in rows])
a1.set_xlabel("size (fm)"); a1.set_title("field energy alone needs cells 4,500 times too big", fontsize=11)
random.seed(4)
def winding(vals):
    n = len(vals); return round(sum(((vals[(k + 1) % n] - vals[k]) + math.pi) % (2 * math.pi) - math.pi for k in range(n)) / (2 * math.pi))
n = 12; base = [2 * math.pi * k / n for k in range(n)]; gap = (math.pi - 2 * math.pi / n) / 2
small = [winding([b + random.uniform(-gap, gap) for b in base]) for _ in range(5000)]
big = [winding([b + random.uniform(-math.pi, math.pi) for b in base]) for _ in range(5000)]
ks = sorted(set(small) | set(big))
a2.bar([k - 0.2 for k in ks], [small.count(k) for k in ks], width=0.4, color="#2a7a2a", label="small nudges: always one turn")
a2.bar([k + 0.2 for k in ks], [big.count(k) for k in ks], width=0.4, color="#b04040", label="large nudges: the count can change")
a2.set_xticks(ks); a2.set_xlabel("whole turns round the loop"); a2.set_ylabel("trials"); a2.legend(fontsize=9, loc="upper left")
a2.set_title("a kept circulation changes only by whole steps", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "matter_energy.png")
