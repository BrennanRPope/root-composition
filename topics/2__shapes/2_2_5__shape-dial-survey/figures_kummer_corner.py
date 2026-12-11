"""Figure 51: at the corner of the Kummer strip (p -> 1) the two-end bound becomes one function of Im w, below 1.
Draws from kummer_corner.py."""
import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from kummer_corner import S1, large_y, exact

ys = np.geomspace(1, 1e9, 60)
s1 = [S1(y) for y in ys]; si = [S1(y, True) for y in ys]
yb = np.geomspace(3, 1e9, 60)
fig, ax = plt.subplots(figsize=(7.5, 4.2))
ax.axhline(1, color='0.3', lw=1); ax.text(1.2, 1.02, 'the bound must stay below 1', color='0.3', fontsize=9)
ax.plot(ys, s1, color='#1f6fb4', lw=2.2, label='corner limit S1 (p → 1)')
ax.plot(ys, si, color='#1f6fb4', lw=1, ls='--', label='same, absolute value inside')
ax.plot(yb, [large_y(y) for y in yb], color='#d9822b', lw=1.2, ls=':', label='far-out form √((L−2+γ)²+π²/4)/(L+γ)')
for p, c in ((1.05, '#2a9d55'), (1.01, '#7b4fa6')):
    yy = [2, 10, 100, 1e4, 1e6]
    ax.plot(yy, [exact(p, y)[0] for y in yy], 'o', color=c, ms=5, label=f'exact bound, p = {p}')
ax.set_xscale('log'); ax.set_ylim(0.3, 1.15); ax.set_xlabel('Im w'); ax.set_ylabel('two-end bound S')
ax.legend(fontsize=8, loc='lower right'); ax.set_title('Corner of the strip: the bound climbs toward 1 but stays under it', fontsize=10)
fig.tight_layout(); fig.savefig('figures/fig51-lee-yang-kummer-corner.png', dpi=130)
