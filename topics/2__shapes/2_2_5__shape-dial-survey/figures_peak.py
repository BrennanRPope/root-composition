"""Figure 56: the peak statement B1 at p = 4 as two areas that are each >= 0: mu(q) - Re mu(a+is) (kernel times a positive
factor) and Re mu(1+is) (Polya); their sum is log|m_hat| minus the log of the saddle estimate. Uses gamma_peak.mu."""
import numpy as np, mpmath as mp, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_peak import mu
p=4; a=p; q=a-1; S=np.geomspace(0.01,300,200)
A=[float(mu(q)-mp.re(mu(a+1j*s))) for s in S]; B=[float(mp.re(mu(1+1j*s))) for s in S]
fig,ax=plt.subplots(figsize=(6.4,4))
ax.loglog(S,np.add(A,B),color='black',lw=2.5,label='the peak gap (must stay above 0)')
ax.loglog(S,A,'--',color='#2a6fb0',lw=2,label='piece 1: above 0 point by point')
ax.loglog(S,B,':',color='#c07a1a',lw=2.5,label="piece 2: above 0 by Pólya's rule")
ax.set_xlabel('s'); ax.set_ylabel('size (log scale)'); ax.set_title('Lee–Yang, p = 4: the peak step, proved by hand')
ax.legend(fontsize=8); fig.tight_layout(); fig.savefig('figures/fig56-lee-yang-peak-proof.png',dpi=130)
