"""Fig 32: where the zeros of the slope's Fourier transform sit, against Im z = (p - a) log|z| - log C.
Run: python3 figures_zero_curve.py (imports zero_curve_check's zero finder; about a minute)."""
import os, sys, numpy as np
from math import gamma, log
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import zero_curve_check as zc
fig, ax = plt.subplots(1, 2, figsize=(14, 5.4))
for k, p in enumerate([1.5, 3.0]):
    for a, c in [(p - 1 if p > 2 else 1.0, '#4C78A8'), (p, '#54A24B'), (p + 1 if p > 2 else 2.0, '#E45756')]:
        zs = zc.zeros(p, a)
        ax[k].scatter([z.real for z, _ in zs], [z.imag for z, _ in zs], s=22, color=c, zorder=3, label=f"a = {a:g}")
        C = a*gamma(p + 1)/(p**a*gamma(a + 1)); r = np.linspace(15, 250, 200)
        ax[k].plot(r, (p - a)*np.log(r) - log(C), '--', color=c, lw=1.2)
    ax[k].axhline(0, color='k', lw=1)
    ax[k].text(240, 0.25, "real line", ha='right', fontsize=9)
    ax[k].set_title(f"p = {p:g}: zeros of F(z) = ∫ g(x) e^(izx) dx\ndashed: Im z = (p − a) log|z| − log C")
    ax[k].set_xlabel("Re z"); ax[k].set_ylabel("Im z"); ax[k].legend(frameon=False, loc='lower left')
fig.suptitle("While every zero of F stays above the real line, all of G's zeros are real (Hermite–Biehler). The zeros cross below exactly when a passes p.\n"
             "At a = p they settle at the height (p − 1) log p, just above the real line.", fontsize=11)
fig.tight_layout(); fig.savefig(os.path.join(HERE, "figures", "fig32-lee-yang-zero-curve.png"), dpi=130)
print("wrote figures/fig32-lee-yang-zero-curve.png")
