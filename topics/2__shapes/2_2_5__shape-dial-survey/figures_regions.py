"""Figure 43: the three regions, set by where the complex corner e^(2 pi i/p) sits on the unit circle."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Wedge
fig, ax = plt.subplots(figsize=(8, 4.6))
for a0, a1, c, lab in [(0, 45, '#c05621', 'near 1 (p ≥ 8):\nGamma centre'), (45, 135, '#2f855a', 'middle (8/3 ≤ p ≤ 8):\nmeet at the corner'),
                       (135, 180, '#2b6cb0', 'near the negative side\n(p ≤ 8/3): straight split')]:
    ax.add_patch(Wedge((0, 0), 1.0, a0, a1, color=c, alpha=0.15))
    m = np.radians((a0 + a1)/2); ax.text(0.62*np.cos(m), 0.62*np.sin(m), lab, ha='center', va='center', fontsize=8.5, color=c)
t = np.linspace(0, np.pi, 300); ax.plot(np.cos(t), np.sin(t), 'k', lw=1); ax.plot([-1.25, 1.25], [0, 0], 'k', lw=0.8)
ax.plot([0, 1], [0, 0], color='#444', lw=3); ax.text(0.5, -0.08, 'the real piece, x from 0 to 1', ha='center', fontsize=8)
for p in [2.2, 8/3, 3, 4, 8, 20]:
    th = 2*np.pi/p; ax.plot(np.cos(th), np.sin(th), 'ko', ms=5)
    ax.annotate(f"p = {'8/3' if abs(p - 8/3) < 1e-9 else p:g}" if abs(p - 8/3) > 1e-9 else 'p = 8/3', (np.cos(th), np.sin(th)),
                textcoords='offset points', xytext=(8*np.cos(th), 8*np.sin(th) + 2), fontsize=8, ha='center')
ax.text(-1.15, 0.05, 'p = 2 lands here', fontsize=8)
ax.set_aspect('equal'); ax.set_xlim(-1.35, 1.35); ax.set_ylim(-0.15, 1.2); ax.axis('off')
ax.set_title('Where the complex corner sits decides which split to use\n(the corner turns from the negative side toward 1 as p grows)', fontsize=10)
fig.tight_layout(); fig.savefig('figures/fig43-lee-yang-regions.png', dpi=130); print('wrote figure 43')
