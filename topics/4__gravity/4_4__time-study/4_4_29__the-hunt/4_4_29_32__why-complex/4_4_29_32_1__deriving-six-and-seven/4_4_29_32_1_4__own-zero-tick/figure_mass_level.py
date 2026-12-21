"""Round 72: mass as a held level. Left: round 20000 random closed loops, the lift's turn adds to whole numbers of
turns (a count it can hold), while its stretch always adds to zero (no count). Right: the flux each of two like
sources sends out as they approach: a held count's stays fixed, a held level's drops, so nothing has to supply it."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import runpy, io, contextlib

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "mass_level.py"))
w = g["windings"]; ks = sorted(w)
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.6))
a1.bar([k - 0.2 for k in ks], [w[k] for k in ks], width=0.4, color="#b04040", label="turn: whole numbers of turns")
a1.bar([0.2], [20000], width=0.4, color="#2a7a2a", label="stretch: always zero")
a1.set_xlabel("sum of steps round a closed loop (turns)"); a1.set_ylabel("loops")
a1.legend(fontsize=9); a1.set_title("the turn can hold a count, the stretch cannot", fontsize=11)
ds = list(range(1, 13)); G0, G = g["G0"], g["G"]
a2.plot(ds, [1.0] * len(ds), "s-", color="#b04040", label="held count (charge): flux fixed")
a2.plot(ds, [1 / (G0 + G[d]) / (1 / G0) for d in ds], "o-", color="#2a7a2a", label="held level (mass): flux, as a share of a lone source's")
a2.set_xlabel("distance between two like sources (cells)"); a2.set_ylabel("flux sent out")
a2.set_ylim(0, 1.15); a2.legend(fontsize=9, loc="lower right")
a2.set_title("a held level's flux gives way, so nothing pays to hold it", fontsize=11)
for ax in (a1, a2):
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
fig.tight_layout()
save_small(fig, here / "figures" / "mass_level.png")
