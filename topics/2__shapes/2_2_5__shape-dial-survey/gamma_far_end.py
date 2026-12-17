"""Lee-Yang l^p: how far the Gamma-centre comparison really reaches (Dec 16, 2026). mpmath quadrature, 20 digits; numerical.

The comparison asks that the slope transform  F(s) = p int_0^1 (1 - x^p)^(a-1) x^(p-1) e^{isp(x-1)} dx  stay within
distance 1 of its centre  m_hat e^{is E g}, m_hat = Gamma(a) Gamma(1+is)/Gamma(1+a+is)  (gamma_bell.py), i.e.
|F/centre - 1| < 1 for every real s. This script measures that true distance (no majorants).
Large s: the near end x = 1 gives the centre, ~ Gamma(a) (is)^-a; the far end x = 0, where the weight starts like
p x^(p-1), gives  p Gamma(p) (-isp)^-p e^{-isp}  (Watson's lemma; known). At a = p the far end's share is therefore
  |far / centre| -> p Gamma(p) p^-p / Gamma(p) = p^(1-p),
below 1 for every p > 1 and equal to 1 at p = 1, where (1 - x) is straight and both ends weigh the same.
For a < p the far end's share falls like s^(a-p).
"""
import mpmath as mp, numpy as np
mp.mp.dps=20
def dist(p,s,c=0):
  a=mp.mpf(p)-c;q=a-1;z=1j*s;P=mp.mpf(p)
  F=P*mp.quad(lambda x:(1-x**P)**q*x**(P-1)*mp.exp(1j*s*P*(x-1)),mp.linspace(0,1,8+int(s)))
  m=mp.exp(mp.loggamma(a)+mp.loggamma(1+z)-mp.loggamma(1+a+z))
  Eg=P*mp.expm1(mp.loggamma(1+z+1/P)-mp.loggamma(1+a+z+1/P)-mp.loggamma(1+z)+mp.loggamma(1+a+z))+mp.digamma(1+a+z)-mp.digamma(1+z)
  return float(abs(F/(m*mp.exp(1j*s*Eg))-1))
S=np.geomspace(0.05,200,45)
if __name__=='__main__':
  print('True distance |F/centre - 1| (must stay under 1), worst over 45 s in [0.05, 200], and its value at s = 200:')
  for p,c in ((1.1,0),(1.2,0),(1.3,0),(1.5,0),(2,0),(2.5,0),(3,0),(4,0),(1.2,0.5),(1.5,1),(2,1)):
    R=[dist(p,s,c) for s in S]; i=int(np.argmax(R))
    print('  p=%-4g a=p-%-3g worst %.3f at s=%5.3g;  at s=200 %.3f;  far-end share p^(1-p) = %.3f'%(p,c,R[i],S[i],R[-1],p**(1-p)),flush=True)
