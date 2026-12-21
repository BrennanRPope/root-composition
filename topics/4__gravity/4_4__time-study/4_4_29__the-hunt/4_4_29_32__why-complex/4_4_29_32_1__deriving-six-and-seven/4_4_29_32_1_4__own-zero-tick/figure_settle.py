"""Round 80: why the wall never settles, and is it a gluon or a particle? Left: the wall's swing about the balance for
four kick sizes; all swing at the same rate, matching the spring estimate. Right: the push back toward the balance
grows with the distance (a spring), where a colour tube would push the same at every distance."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, runpy, io, contextlib, sys

import pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(here / "swing_freq.py"), run_name="__main__")
fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.4), gridspec_kw={"width_ratios": [1.6, 1]})
cols = ["#c6dbef", "#6baed6", "#2171b5", "#08306b"]
for c, off in zip(cols, (5, 10, 15, 20)):
    t, x = g["traces"][(200, 0.5, off, 100.0)]
    a1.plot(t, x, color=c, lw=1, label="released %d cells off" % off)
a1.axhline(0, color="#888888", lw=0.6)
a1.set_xlabel("ticks"); a1.set_ylabel("wall position minus the balance (cells)")
a1.set_title("Every kick swings at the same rate"); a1.legend(fontsize=8, loc="lower right")
L = 200
def energy(x):
    return g["energy_at"](L, x, 1.0, 1.0)
d = np.arange(2, 46, 2)
push = [-(energy(100 + k + 0.25) - energy(100 + k - 0.25)) / 0.5 for k in d]
a2.plot(d, np.abs(push) / abs(push[4]), "o-", color="#1f77b4", label="push on the wall")
a2.axhline(1, color="#d62728", ls="--", label="a tube: the same push at every distance")
a2.set_xlabel("cells off the balance"); a2.set_ylabel("push, over the push at 10 cells")
a2.set_title("A spring, not a tube"); a2.legend(fontsize=8)
fig.tight_layout()
save_small(fig, here / "figures" / "settle.png")
