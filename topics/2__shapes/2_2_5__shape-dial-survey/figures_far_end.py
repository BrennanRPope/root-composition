"""Fig 57: the far leg moved to the far end's own steepest direction (Dec 16, 2026). Numbers on the left are copied
from gamma_steep_path_output.txt (new depth, and the Dec 11 run at depth 2 pi) and gamma_far_end_output.txt;
the right panel recomputes the true distance with gamma_far_end.dist."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_far_end import dist
fig,(A,B)=plt.subplots(1,2,figsize=(10,3.9))
po=[2.2,2.5,3,3.5,4]; old=[6.2,1.429,0.962,0.763,0.631]
pn=[1.5,2,2.2,2.5,3,3.5,4]; new=[1.181,1.132,1.080,1.002,0.872,0.742,0.631]
pt=[1.1,1.2,1.3,1.5,2,2.5,3,4]; tru=[1.001,0.977,0.958,0.882,0.657,0.480,0.356,0.214]
A.semilogy(po,old,'o-',c='#b0b0b0',label='hand bound, flat leg at depth 2π (Dec 11; 704 at p = 2)')
A.semilogy(pn,new,'o-',c='#2a6fdb',label='hand bound, flat leg at depth pπ/2 (today)')
A.semilogy(pt,tru,'s-',c='#d4572a',label='true distance (no bounds)')
A.axhline(1,c='k',lw=.8,ls=':'); A.set_xlabel('p  (at a = p, the hardest case)'); A.set_ylabel('distance from the centre (must be < 1)')
A.set_title('Moving the far leg dissolves the p = 2 wall',fontsize=10); A.legend(fontsize=7,loc='upper right'); A.set_ylim(0.15,10)
S=np.geomspace(0.05,200,30)
for p,col in ((1.2,'#7a3db8'),(1.5,'#d4572a'),(2,'#2a6fdb'),(3,'#2a9d5c')):
  B.semilogx(S,[dist(p,s) for s in S],c=col,label='p = %g'%p); B.axhline(p**(1-p),c=col,ls='--',lw=.8)
B.axhline(1,c='k',lw=.8,ls=':'); B.set_xlabel('s'); B.set_ylabel('true distance |F / centre − 1|')
B.set_title('Far end settles at exactly p^(1−p) (dashed)',fontsize=10); B.legend(fontsize=7)
plt.tight_layout(); plt.savefig('figures/fig57-lee-yang-far-leg.png',dpi=110)
