"""Figure 63: the zeros of F near s = 2 pi k touch the real line at p = 1 and lift off to c_k times the balance height h(p) (corner_zeros.py)."""
import sys, pathlib, numpy as np, mpmath as mp, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from corner_zeros import follow, orders


P = tuple(np.round(np.concatenate([np.linspace(0.9, 0.995, 5), np.linspace(1.005, 1.5, 10)]), 4))
fig, ax = plt.subplots(1, 2, figsize=(10, 4))
for k, col in ((1, "C0"), (5, "C2")):
    _, up = follow(k, tuple(p for p in P if p > 1)); _, dn = follow(k, tuple(sorted((p for p in P if p < 1), reverse=True)))
    pts = sorted(dn + up, key=lambda t: t[0]); c = float(mp.im(orders(k)[2]))
    pp = np.array([float(p) for p, _ in pts]); zz = np.array([complex(z) for _, z in pts])
    ax[0].plot(zz.real - 2*np.pi*k, zz.imag, "o-", ms=3, color=col, label="k = %d" % k)
    ax[1].plot(pp, zz.imag, "o", ms=3, color=col, label="k = %d (zero)" % k)
    ax[1].plot(pp, c*(pp - 1)*np.log(pp)/pp, "-", lw=1, color=col, alpha=.6, label="c_k · h(p), c_k = %.3f" % c)
ax[0].axhline(0, color="k", lw=.6); ax[0].set_xlabel("Re s − 2πk"); ax[0].set_ylabel("Im s")
ax[0].set_title("Each zero slides along the line, then lifts off")
ax[1].axhline(0, color="k", lw=.6); ax[1].set_xlabel("p (a = p)"); ax[1].set_ylabel("Im s of the zero")
ax[1].set_title("Height above the line: c_k · h(p), h(p) = (p − 1) ln p / p"); ax[1].legend(fontsize=7)
ax[0].legend(fontsize=8); fig.tight_layout()
save_small(fig, "figures/fig63-lee-yang-corner-zeros.png", dpi=110)
