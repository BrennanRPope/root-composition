"""Figure 47: the Kummer weight is the model weight times one even function K, and the near and far bounds meet
(data from kummer_hand.py, kummer_hand_data.csv)."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.6))
t = np.geomspace(1e-3, 1e3, 600); v = np.log(t)/2
for p, col in ((1.5, 'tab:blue'), (2.5, 'tab:green'), (3.5, 'tab:red')):
    ax1.loglog(t, np.sinh(p*v)/(p*np.sinh(v)), color=col, lw=2, label=f'K, p = {p}')
ax1.axvspan(1e-3, 1, color='0.93'); ax1.axvline(1, color='0.5', lw=0.8)
ax1.text(2e-3, 1.15, 'the weights live here (0 < t < 1)', fontsize=9)
ax1.set_xlabel('t'); ax1.set_ylabel('K(t)')
ax1.set_title('Kummer weight = model weight × K^(a−1)\nK is the same at t and 1/t, and is 1 only at t = 1', fontsize=10)
ax1.legend(fontsize=8)
d = np.genfromtxt('kummer_hand_data.csv', delimiter=',', names=True)
ax2.plot(d['p'], d['far_start'], 'k-o', lw=2, label='far bound (each end, pointwise) holds above this')
for J, ls in ((4, ':'), (6, '--'), (8, '-')):
    ax2.plot(d['p'], d[f'near_J{J}'], color='tab:purple', ls=ls, lw=1.8, label=f'near bound ({J + 1} cosine terms) holds below this')
ax2.fill_between(d['p'], d['far_start'], d['near_J8'], color='tab:green', alpha=0.2, label='both hold (J = 8)')
ax2.set_xlabel('p  (a = p, the hardest case)'); ax2.set_ylabel('Im w')
ax2.set_title('Averages decide near the start, the two ends decide far out:\nthe two bounds overlap at every p sampled', fontsize=10)
ax2.legend(fontsize=7.5, loc='upper left'); ax2.set_ylim(0, 17)
fig.tight_layout(); fig.savefig('figures/fig47-lee-yang-kummer-hand.png', dpi=130)
