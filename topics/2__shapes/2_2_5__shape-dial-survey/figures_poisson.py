"""Figure 37: the closed form exp(i s h'(is)^2/(2p)) against the true gap, read from gamma_poisson_output.txt."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
rows = [tuple(map(float, m)) for m in re.findall(r'p=\s*(\d+): p\*sup\|ratio - closed form\| = ([\d.]+)\s+sup gap ([\d.]+)\s+sup \|closed form - 1\| ([\d.]+)', open('gamma_poisson_output.txt').read())]
p = [r[0] for r in rows]
fig, (A, B) = plt.subplots(1, 2, figsize=(11, 4.2))
A.axhline(1, color='#c0392b', lw=1.5); A.text(11, 0.96, 'danger line: the proof needs the gap under 1', color='#c0392b', va='top')
A.axhline(0.617, color='#2c7fb8', ls='--'); A.text(11, 0.53, 'limit 0.617 (by hand)', color='#2c7fb8')
A.plot(p, [r[2] for r in rows], 'o-', color='#333', label='true gap (certified values)')
A.plot(p, [r[3] for r in rows], 's--', color='#e08214', label='closed form exp(i s h\'(is)²/2p)')
A.set_xscale('log'); A.set_ylim(0.45, 1.05); A.set_xlabel('roundness p'); A.set_ylabel('biggest gap over s')
A.set_title('A. One formula sits just under the true gap'); A.legend(loc='center right', fontsize=9)
B.plot(p, [r[1] for r in rows], 'o-', color='#333'); B.set_xscale('log'); B.set_ylim(0, 2)
B.set_xlabel('roundness p'); B.set_ylabel('p × (largest miss of the formula)')
B.set_title('B. The formula misses by about 1.15 / p'); B.axhline(1.148, color='#999', ls=':')
for ax in (A, B): ax.set_xticks([10, 20, 50, 100, 200, 500]); ax.set_xticklabels(['10', '20', '50', '100', '200', '500'])
plt.tight_layout(); plt.savefig('figures/fig37-lee-yang-poisson.png', dpi=130)
