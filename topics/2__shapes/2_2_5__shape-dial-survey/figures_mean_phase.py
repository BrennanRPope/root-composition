"""Figure 47: the worst remainder over s against p, for the two centres (numbers from gamma_mean_phase_output.txt)."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
rows=[l.split() for l in open('gamma_mean_phase_output.txt') if re.match(r'\s+\d',l)]
p=[float(r[0]) for r in rows]; A=[float(r[1]) for r in rows]; B=[float(r[2]) for r in rows]
fig,ax=plt.subplots(figsize=(6.4,4))
ax.loglog(p,A,'o-',color='#888888',label='centre at g of the average (Dec 11)')
ax.loglog(p,B,'o-',color='#2a6fb0',label='centre at the average of g (new, no path)')
ax.axhline(1,color='#b03a2a',lw=1,ls='--'); ax.text(4.2,1.15,'need under 1',color='#b03a2a',fontsize=9)
ax.set_xlabel('p'); ax.set_ylabel('worst remainder over s (true, edge a = p)')
ax.set_title('Lee–Yang, p ≥ 4: a better centre, read off Gamma functions')
ax.legend(fontsize=8,loc='lower left'); fig.tight_layout(); fig.savefig('figures/fig47-lee-yang-mean-phase.png',dpi=130)
