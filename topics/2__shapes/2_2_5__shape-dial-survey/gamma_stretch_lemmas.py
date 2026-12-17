"""Lee-Yang l^p: the two stretch lemmas as inequalities on regions, tested at random points off the path (Dec 16, 2026). Floating point.
  wedge  arg v in [alpha - pi/2, pi/2]:  |Psi(v)| <= |lam| |v|^2 / 2          (Lemma B)
  box    0 < Re u, -pi < Im u < 0:      |Psi(v)| <= Psi_L(-|v|) when L|v| < 1  (Lemma F, step 3)
20,000 random (a, s, v) each; an independent check of the hand proofs on page 2.2.5, not on the traced path."""
import numpy as np; rng=np.random.default_rng(1); bad=[0,0]; worstB=0; worstF=0
for _ in range(20000):
  a=1+rng.exponential(3)+1e-3; s=rng.exponential(5); q=a-1; lam=(a+1j*s)/(1+1j*s); L=abs(lam); al=-np.angle(lam)
  Psi=lambda v:(lam*np.log(1+v)-np.log(1+lam*v))/(lam-1)
  # wedge: arg v in [al - pi/2, pi/2]
  th=rng.uniform(al-np.pi/2,np.pi/2); v=rng.exponential(3)*np.exp(1j*th)
  rB=abs(Psi(v))/(L*abs(v)**2/2); worstB=max(worstB,rB)
  # box: u = x - i y, x>0, 0<y<pi
  u=rng.exponential(2)-1j*rng.uniform(0,np.pi); w=np.exp(-u); ws=1/lam; v=(w-ws)/(1-w); X=abs(v)
  if L*X<1:
    PL=(L*np.log1p(-X)-np.log1p(-L*X))/(L-1); rF=abs(Psi(v))/PL; worstF=max(worstF,rF)
print('wedge: max |Psi|/(L|v|^2/2) = %.6f (need <= 1);  box: max |Psi(v)|/Psi_L(-|v|) = %.6f (need <= 1)'%(worstB,worstF))
