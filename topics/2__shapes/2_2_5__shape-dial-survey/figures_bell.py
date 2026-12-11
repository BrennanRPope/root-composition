"""Figure 49: along the forward leg of the steepest-crossing path at p = 4, s = 3: the Gamma ratio's weight (true),
the bell majorant (B1 + B2) and the far-out majorant e^{q e^{-x} - x - s y}; uses gamma_bell.setup."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_bell import setup, BETA
p,s=4,3.0; q,lmh,Eg,us,K,d,h=setup(p,s,0.0)
tf=(2*np.pi+us.imag)/(-d.imag); t=np.linspace(1e-3,tf,800); u=us+t*d; x=u.real; y=-u.imag; tau=t*np.sqrt(K)
true=np.exp(h(u).real-lmh); bell=np.exp(h(us).real-lmh-tau**2/(2*(1+BETA*tau))); tail=np.exp(q*np.exp(-x)-x-s*y-lmh)
fig,ax=plt.subplots(figsize=(6.4,4))
ax.semilogy(t,true,color='black',lw=2,label='the weight (true)')
ax.semilogy(t,bell,'--',color='#2a6fb0',label='bell bound (peak B1 + bell B2)')
ax.semilogy(t,tail,':',color='#c07a1a',lw=2,label='far-out bound (one line)')
ax.set_ylim(true.min()/10,bell.max()*3); ax.set_xlabel('distance along the path past the peak')
ax.set_ylabel('size, relative to the Gamma ratio'); ax.set_title('Lee–Yang, p = 4, s = 3: the weight stays under both bounds')
ax.legend(fontsize=8); fig.tight_layout(); fig.savefig('figures/fig49-lee-yang-bell.png',dpi=130)
