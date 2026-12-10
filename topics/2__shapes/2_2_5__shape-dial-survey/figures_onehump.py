"""Figure 34: the one-hump inequality. A: the edge function H(y) stays under 2, with the three zones of the proof.
B: |Im u| at rho_e against y = X sin(phi) for several phi, all under the edge curve."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
import warnings; warnings.filterwarnings('ignore')
y = np.logspace(-4, 12, 4000)
tau = 2*np.arctan(y)/np.log1p(y**2); H = tau*np.log1p(y*np.sqrt(1 + tau**-2))
fig, ax = plt.subplots(1, 2, figsize=(12, 4.3))
a = ax[0]
a.axvspan(1e-4, 0.1, color='#e8eef7'); a.axvspan(0.1, np.e**6, color='#f3f3f3'); a.axvspan(np.e**6, 1e12, color='#e8eef7')
a.semilogx(y, H, color='#2b5c9e', lw=2, label='H(y): the value on the edge φ = π/2')
a.axhline(2, color='#b03030', ls='--', label='2 (needed: under π)'); a.axhline(np.pi/2, color='grey', ls=':', label='π/2, the far-out limit')
a.text(2e-4, 1.25, 'by hand\n(a polynomial)', fontsize=8); a.text(0.13, 1.25, '2,080 cells, each\nbounded by\nmonotonicity, checked\nin interval arithmetic', fontsize=7.5)
a.text(3e4, 1.25, 'by hand\n(log bound)', fontsize=8)
a.set_ylim(1.2, 2.1); a.set_xlabel('y'); a.set_ylabel('bound on |Im u| at ρ_e')
a.set_title('A. The edge stays under 2 for every y'); a.legend(fontsize=8, loc='center right')
b = ax[1]
for c, col in [(0.5, '#e0a040'), (1e-2, '#c87020'), (1e-4, '#904010')]:
    ph = np.arccos(c); X = y/np.sin(ph)
    w = 1 + X*np.exp(-1j*ph); u = np.log(w); L = u.real; D = -u.imag
    th = np.arctan2(D, L); eps = ph - th
    imu = D/L*np.log1p(X/np.cos(eps))
    b.semilogx(y, imu, color=col, label=f'cos φ = {c:g}')
b.semilogx(y, H, color='#2b5c9e', lw=2, label='edge, cos φ = 0')
b.axhline(2, color='#b03030', ls='--')
b.set_ylim(0, 2.1); b.set_xlabel('y = X sin φ'); b.set_ylabel('|Im u| at ρ_e')
b.set_title('B. Every tilt sits under the edge'); b.legend(fontsize=8, loc='lower right')
plt.tight_layout(); plt.savefig('figures/fig34-lee-yang-one-hump.png', dpi=130); print('saved figures/fig34-lee-yang-one-hump.png')
