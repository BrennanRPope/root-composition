"""Figure 33: the Lee-Yang chain, joined (Dec 10, 2026). Reads gamma_chain_total_output.txt for panel A."""
import re, numpy as np, mpmath as mp, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
rows=[tuple(map(float,m)) for m in re.findall(r'p=([\d.e+]+): sup ([\d.]+)', open('gamma_chain_total_output.txt').read())]
fig,ax=plt.subplots(1,2,figsize=(11,4.2))
P=[r[0] for r in rows]; T=[r[1] for r in rows]
ax[0].loglog(P,T,'o-',color='#3366aa',label='chain total, sup over s')
ax[0].axhline(1,color='#aa3333',ls='--',label='needed: under 1')
ax[0].axvspan(1.1,8,color='#dddddd',alpha=.6); ax[0].text(1.6,0.02,'chain stops here;\nthe computer-\nassisted proof\ncovers 1.1 to 50',fontsize=8)
pp=np.geomspace(8,1e6,50); ax[0].loglog(pp,7.5/pp,':',color='gray',label='7.5/p for scale')
ax[0].set_xlim(1.1,2e6); ax[0].set_xlabel('p'); ax[0].set_ylabel('|x₁| ∘₁ |x₂|'); ax[0].legend(fontsize=8)
ax[0].set_title('A. The joined chain stays under 1 from p = 8 up')
# panel B: log-size along the ray and its majorant, p = 50, a = 50, s = 4
p=50.; a=p; q=a-1; s=4.; r=abs(1+1j*s)
us=complex(mp.log(1+q/(1+1j*s))); R=abs(us); th=np.angle(us); C=np.cos(th); S=abs(np.sin(th))
z=a+1j*s; Lam=abs(z)*r/q; al=-(np.angle(z)+np.angle(1+1j*s))/2; c0=np.cos(2*(th-al))
rho=np.linspace(0.05,4*R,800); u=rho*(C-1j*S)
phi=-rho*C+q*np.log(np.abs(1-np.exp(-u)))-s*rho*S
uR=us; phiR=-R*C+q*np.log(abs(1-np.exp(-uR)))-s*R*S
true=phi-phiR
lc=1+3/(R*np.sqrt(Lam*c0)); zs=us/2
A=np.angle(np.sinh(lc*zs)/(lc*zs)); cR=np.cos(2*A)*abs(np.sinh(zs))**2/abs(np.sinh(lc*zs))**2
rc=lc*R
maj=np.where(rho<=R,-Lam*c0*(rho-R)**2/2,-Lam*cR*(rho-R)**2/2)
m=np.sqrt(np.expm1(rho*C)**2+4*np.sin(rho*S/2)**2); g=np.minimum(0,-(C+s*S)+q/m)
Ec=-Lam*cR*(rc-R)**2/2; k=rho>=rc
cum=np.concatenate([[0],np.cumsum((g[k][1:]+g[k][:-1])/2*np.diff(rho[k]))])
maj[k]=Ec+cum
ax[1].plot(rho/R,true,color='#222222',label='true log-size along the ray')
ax[1].plot(rho/R,maj,color='#cc7700',ls='--',label='chain majorant')
ax[1].axvline(1,color='gray',lw=.6); ax[1].axvline(lc,color='gray',lw=.6,ls=':')
ax[1].text(0.35,-1.2,'near side:\ncurvature ≥ Λ·cos 2δ',fontsize=8); ax[1].text(lc+0.05,-3.5,'past the window:\nslope bound',fontsize=8)
ax[1].set_ylim(-12,1); ax[1].set_xlabel('ρ / R  (1 = the saddle)'); ax[1].set_ylabel('log|μ e^(−isu)| − its value at the saddle')
ax[1].legend(fontsize=8,loc='lower center'); ax[1].set_title('B. One ray at p = 50, s = 4: the bend gives the windows')
plt.tight_layout(); plt.savefig('figures/fig33-lee-yang-chain.png',dpi=130)
print('saved figures/fig33-lee-yang-chain.png')
