"""Figure 35: the Lee-Yang chain with no quadrature (Dec 10, 2026). Panel A reads gamma_chain_total_output.txt and
gamma_chain_closed_output.txt; panel B evaluates both bounds at p = 50, a = 50 across s (about a minute)."""
import re, numpy as np, mpmath as mp, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from gamma_chain_total import total
from gamma_chain_closed import closed
rq=[tuple(map(float,m)) for m in re.findall(r'p=([\d.e+]+): sup ([\d.e+-]+)', open('gamma_chain_total_output.txt').read())]
rc=[tuple(map(float,m)) for m in re.findall(r'p=([\d.e+]+): sup ([\d.e+-]+)', open('gamma_chain_closed_output.txt').read())]
fig,ax=plt.subplots(1,2,figsize=(11,4.2))
ax[0].loglog([r[0] for r in rq],[r[1] for r in rq],'o-',color='#3366aa',label='integrals by quadrature (Figure 33)')
ax[0].loglog([r[0] for r in rc],[r[1] for r in rc],'s-',color='#cc7700',label='no quadrature: finite sums of exact bounds')
ax[0].axhline(1,color='#aa3333',ls='--',label='needed: under 1')
ax[0].set_xlabel('p'); ax[0].set_ylabel('largest |x₁| ∘₁ |x₂| over s and c'); ax[0].legend(fontsize=8,loc='lower left')
ax[0].set_title('A. Dropping quadrature costs a factor of 2 to 3')
S=np.geomspace(0.01,5e5,60); Q=[]; Cl=[]
for s in S:
  Q.append(float(total(50,0,s)[0])); Cl.append(float(closed(50,0,s)[0]))
ax[1].loglog(S,Q,color='#3366aa',label='quadrature')
ax[1].loglog(S,Cl,color='#cc7700',label='no quadrature')
ax[1].axhline(1,color='#aa3333',ls='--')
ax[1].set_xlabel('s'); ax[1].set_ylabel('|x₁| ∘₁ |x₂|  at p = 50, a = 50'); ax[1].legend(fontsize=8,loc='lower center')
ax[1].set_title('B. p = 50: under 1 for every s sampled, worst near s = 4')
plt.tight_layout(); plt.savefig('figures/fig35-lee-yang-chain-closed.png',dpi=130)
print('saved figures/fig35-lee-yang-chain-closed.png')
