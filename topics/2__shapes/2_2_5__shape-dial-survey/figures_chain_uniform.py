"""Figure 36: the Lee-Yang chain with one formula per piece (Dec 10, 2026). Panel A reads the saved outputs of
gamma_chain_total.py, gamma_chain_closed.py and gamma_chain_uniform.py; panel B evaluates the grid form and the
one-formula form at p = 10^4, a = 10^4 across s (about a minute)."""
import re, numpy as np, mpmath as mp, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_chain_closed import closed
from gamma_chain_uniform import uniform
pat=r'p=([\d.e+]+): sup ([\d.e+-]+)'
rq=[tuple(map(float,m)) for m in re.findall(pat, open('gamma_chain_total_output.txt').read())]
rc=[tuple(map(float,m)) for m in re.findall(pat, open('gamma_chain_closed_output.txt').read())]
ru=[tuple(map(float,m)) for m in re.findall(pat, open('gamma_chain_uniform_output.txt').read())]
fig,ax=plt.subplots(1,2,figsize=(11,4.2))
ax[0].loglog([r[0] for r in rq],[r[1] for r in rq],'o-',color='#3366aa',label='integrals by quadrature (Figure 33)')
ax[0].loglog([r[0] for r in rc],[r[1] for r in rc],'s-',color='#cc7700',label='finite sums on a grid (Figure 35)')
ax[0].loglog([r[0] for r in ru],[r[1] for r in ru],'^-',color='#228844',label='one formula per piece (this step)')
ax[0].axhline(1,color='#aa3333',ls='--',label='needed: under 1')
ax[0].set_xlabel('p'); ax[0].set_ylabel('largest |x₁| ∘₁ |x₂| over s and c'); ax[0].legend(fontsize=8,loc='lower left')
ax[0].set_title('A. One formula: under 1 from p = 300, as tight as the grid past 10⁴')
S=np.geomspace(0.01,1e8,70); G=[]; U=[]
for s in S:
  G.append(float(closed(1e4,0,s)[0])); U.append(float(uniform(1e4,0,s)[0]))
ax[1].loglog(S,G,color='#cc7700',label='grid')
ax[1].loglog(S,U,color='#228844',ls='--',label='one formula')
ax[1].set_xlabel('s'); ax[1].set_ylabel('|x₁| ∘₁ |x₂|  at p = 10⁴, a = 10⁴'); ax[1].legend(fontsize=8,loc='lower center')
ax[1].set_title('B. p = 10⁴: the one formula tracks the grid across s')
plt.tight_layout(); plt.savefig('figures/fig36-lee-yang-chain-uniform.png',dpi=130)
print('saved figures/fig36-lee-yang-chain-uniform.png')
