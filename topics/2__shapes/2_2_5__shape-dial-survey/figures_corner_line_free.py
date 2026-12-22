"""Figure 66: the pointwise inequality (ii) behind 'no zero on the real line for 1 < p <= 1.618' (corner_floor.py, CF7)."""
import sys, pathlib, numpy as np, mpmath as mp, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from corner_floor import w_near

mp.mp.dps = 25
t = np.logspace(-3, 4, 240)
fig, ax = plt.subplots(figsize=(7, 4.2))
for p, col in ((1.01, "C0"), (1.08, "C1"), (1.3, "C2"), (1.6, "C3"), (1.7, "k")):
    d = p - 1; c = np.sin(np.pi*d/2)
    H = [float(mp.re(w_near(mp.mpf(x), mp.mpf(p))**d)) - (1 + 2*c*x**p + x**(2*p))**(d/2) + d*c*x**p for x in t]
    ax.plot(t, np.array(H)/(d*d*t*t/(1 + t)), color=col, ls="--" if p > 1.618 else "-", label="p = %g" % p)
ax.axhline(0, color="k", lw=.6); ax.set_xscale("log"); ax.set_ylim(-1, 6)
ax.set_xlabel("t"); ax.set_ylabel("H(t) / (δ² t²/(1 + t))")
ax.set_title("Near-end wave minus far-end wave, plus the far end's first term: never below 0 up to p = 1.618", fontsize=9)
ax.legend(fontsize=8); fig.tight_layout(); save_small(fig, "figures/fig66-lee-yang-line-free.png", dpi=110)
