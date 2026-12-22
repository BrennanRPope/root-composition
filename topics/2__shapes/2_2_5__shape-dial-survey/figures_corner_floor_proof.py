"""Figure 65: why the floor holds at p = 1 for every wave (two positive pieces), and how far the same bound reaches in p (corner_floor.py, CF5 and CF6)."""
import sys, pathlib, numpy as np, mpmath as mp, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from corner_floor import q_margin

y = np.logspace(-2, 1.3, 300)
A = (np.arctan(y) + 0.5*y*np.log1p(y*y) - y)/y          # y A(y) = area under ln|1 + it| from 0 to y
B = y*y*(np.pi*y/2 - np.log(y))/(1 + y*y)
fig, ax = plt.subplots(1, 2, figsize=(10, 4))
ax[0].plot(y, A, label="A(y): average stretch of the near end's bent steps")
ax[0].plot(y, B, label="B(y) = y²(πy/2 − ln y)/(1 + y²)")
ax[0].plot(y, A + B, "k", lw=1.5, label="A + B: what lifts c_k above 1 − 1/(4k)")
ax[0].set_xscale("log"); ax[0].set_yscale("log"); ax[0].set_xlabel("y"); ax[0].legend(fontsize=7)
ax[0].set_title("At p = 1: both pieces are positive for every y", fontsize=9)
P = (1.01, 1.05, 1.1, 1.2, 1.3, 1.45, 1.6, 1.75, 2.0)
for k, col in ((1, "C0"), (5, "C2"), (40, "C3")):
    ax[1].plot(P, [float(q_margin(k, p)) for p in P], "o-", ms=3, color=col, label="k = %d" % k)
ax[1].axhline(0, color="k", lw=.6); ax[1].axvspan(1, 1.08, color="C1", alpha=.15, label="the corner (circles take over at 1.08)")
ax[1].set_xlabel("p (a = p)"); ax[1].set_ylabel("margin Q / (δ²/σ²)"); ax[1].legend(fontsize=7)
ax[1].set_title("For p > 1: the simple bound keeps a margin out to about p = 1.7", fontsize=9)
fig.tight_layout(); save_small(fig, "figures/fig65-lee-yang-floor-proof.png", dpi=110)
