"""Figure 46: the chain around the exact average closes from p = 4 (Dec 11, 2026). Floating point; a few minutes.
Worst total over s (c = 0, s on a 25-point log grid from 0.3 to 30 plus 16 points on [1.5, 3.5]) for the Dec 10 chain
(gamma_chain_total.py, saddle centre) and the Dec 11 chain (gamma_chain_mean.py, exact-average centre)."""
import numpy as np, mpmath as mp, matplotlib
from multiprocessing import Pool
matplotlib.use('Agg'); import matplotlib.pyplot as plt
import gamma_chain_total as old, gamma_chain_mean as new
S=sorted(set(list(np.geomspace(0.3,30,25))+list(np.linspace(1.5,3.5,16))))
def worst(args):
  which,p=args; f=(old if which=='old' else new).total
  return max(float(f(p,0,s)[0]) for s in S)
P=[3.5,3.8,4,4.5,5,6,7,8,10,12,15,20]
if __name__=='__main__':
  with Pool(4) as pool:
    O=pool.map(worst,[('old',p) for p in P]); N=pool.map(worst,[('new',p) for p in P])
  fig,ax=plt.subplots(figsize=(7.5,4.6))
  ax.axvspan(1,4,color='#e6eef7'); ax.text(3.0,2.15,'Kummer leash\ncovers 1 < p ≤ 4',ha='center',fontsize=9,color='#335577')
  ax.plot(P,O,'o--',color='#999999',label='Dec 10 chain (centre at the saddle)')
  ax.plot(P,N,'o-',color='#3366aa',label='Dec 11 chain (centre at the exact average)')
  ax.axhline(1,color='#aa3333',ls=':',label='needed: under 1')
  ax.set_xlim(3,20); ax.set_ylim(0,2.4); ax.set_xlabel('p'); ax.set_ylabel('worst chain total over s (edge a = p)')
  ax.set_title('Moving the centre to the exact average closes the chain from p = 4')
  ax.legend(fontsize=8,loc='upper right'); fig.tight_layout()
  fig.savefig('figures/fig46-lee-yang-chain-mean.png',dpi=130)
  for p,o,n in zip(P,O,N): print('p=%g old %.3f new %.3f'%(p,o,n))
