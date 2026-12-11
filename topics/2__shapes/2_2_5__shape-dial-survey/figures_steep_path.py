"""Figure 50: the stretch j(sigma) = |du/dsigma| sqrt(K) of the exact steepest path at p = 4 (q = 3), for three s,
with the tested majorants (1 on the backward leg, 1 + sqrt(1 + 1/q) sigma on the forward leg); uses gamma_steep_path."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_steep_path import setup, trace
p=4; fig,ax=plt.subplots(figsize=(6.4,4)); cols=('#2a6fb0','#c07a1a','#3a8a3a')
for s,cl in zip((0.1,2.25,20.0),cols):
  q,lmh,Eg,us,K,d,h,hp=setup(p,s,0.0)
  S,U,J=trace(us,d,K,hp,1,lambda u: u.imag<-2*np.pi,smax=8); ax.plot(S,J,color=cl,lw=2,label='forward, s = %g'%s)
  S,U,J=trace(us,d,K,hp,-1,lambda u: u.real<1e-7,smax=8); ax.plot(-S,J,color=cl,lw=2,ls='--')
g=np.sqrt(1+1/(p-1)); t=np.linspace(0,8,50)
ax.plot(t,1+g*t,':',color='black',lw=2,label='bound 1 + %.2f σ (forward)'%g); ax.plot(-t,np.ones_like(t),':',color='black',lw=2,label='bound 1 (backward)')
ax.set_xlabel('σ along the path (left: back toward 0, right: forward)'); ax.set_ylabel('stretch j')
ax.set_ylim(0,10); ax.set_title('Lee–Yang, p = 4: how much the steepest path stretches'); ax.legend(fontsize=8)
fig.tight_layout(); fig.savefig('figures/fig50-lee-yang-steep-stretch.png',dpi=130)
