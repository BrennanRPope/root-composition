"""Figure 64: the closed-form floor c(k, p) under the zeros' lift Im S / h(p), one expression for every wave (corner_floor.py)."""
import sys, pathlib, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from corner_floor import floor, lift

P = (1.0001, 1.05, 1.1, 1.2, 1.35, 1.5, 1.75, 2, 2.25, 2.5)
pp = np.linspace(1.0001, 2.5, 120)
fig, ax = plt.subplots(figsize=(7, 4.2))
for k, col in ((1, "C0"), (2, "C1"), (5, "C2"), (20, "C3")):
    ax.plot(P, [float(lift(k, p)) for p in P], "o", ms=4, color=col, label="k = %d: the zero" % k)
    ax.plot(pp, [float(floor(k, p)) for p in pp], "-", lw=1.2, color=col, alpha=.7, label="k = %d: the floor c(k, p)" % k)
ax.axhline(1, color="k", lw=.6, ls=":")
ax.set_xlabel("p (a = p)"); ax.set_ylabel("Im S / h(p),  h(p) = (p − 1) ln p / p")
ax.set_title("c(k, p) = 1 + Γ(2p) cos(πp/2) / (Γ(p) ln p (π(2k+p−1))^p)  sits under every zero", fontsize=9)
ax.legend(fontsize=7, ncol=2); fig.tight_layout()
save_small(fig, "figures/fig64-lee-yang-corner-floor.png", dpi=110)
