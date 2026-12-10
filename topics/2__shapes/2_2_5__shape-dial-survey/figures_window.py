"""Figure 44: the far piece against its far-end formula Gamma(a+1)(p/s)^a, a = p (far_stretch.py has the piece)."""
import numpy as np, math, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.integrate import quad
def J(s, p, a):
    w = np.exp(2j*np.pi/p); d = 1 - w; c = np.sin(2*np.pi/p)
    f = lambda t: a*p*(1 - t*d)**(p - 1)*(1 - (1 - t*d)**p)**(a - 1)*np.exp(1j*s*(1 - t*d))*(-d)
    pts = [min(1, k/(s*c)) for k in (1, 5, 20)]
    return complex(quad(lambda t: f(t).real, 0, 1, limit=4000, points=pts)[0],
                   quad(lambda t: f(t).imag, 0, 1, limit=4000, points=pts)[0])
S = np.geomspace(np.pi, 3000, 60)
fig, ax = plt.subplots(figsize=(8, 5))
for p, col in ((8/3, 'tab:blue'), (4, 'tab:green'), (8, 'tab:red')):
    ax.loglog(S, [abs(J(s, p, p)) for s in S], color=col, lw=2, label=f'far piece, p = {p:.3g}')
    ax.loglog(S, math.gamma(p + 1)*(p/S)**p, color=col, ls='--', lw=1.2, label=f'its far-end formula, p = {p:.3g}')
ax.axvspan(1, np.pi, color='0.85'); ax.text(1.15, 1e-12, 'proved:\nfirst half-turn', fontsize=9)
ax.set_xlim(1, 3000); ax.set_ylim(1e-22, 1e3)
ax.set_xlabel('s (how far along the real line)'); ax.set_ylabel('size')
ax.set_title('The far piece only matches its simple formula once s is large\n(a = p; solid = the real far piece, dashed = the formula)')
ax.legend(fontsize=8, loc='lower left'); fig.tight_layout(); fig.savefig('figures/fig44-lee-yang-far-stretch.png', dpi=130)
