"""True comparison F/centre for the Gamma centre (Fable, Dec 16 2026). mpmath quadrature, 20 digits; numerical.
F(s) = p int_0^1 (1-x^p)^(a-1) x^(p-1) e^{isp(x-1)} dx, centre = m_hat e^{is Eg} (as the repo's gamma_far_end.py).
Prints, per p (a = p): the largest |F/centre - 1| (disc test: must be < 1) and the smallest Re(F/centre)
(half-plane test: must be > 0; weaker, and enough for the Phragmen-Lindelof finish), over 120 s in [0.05, 400]."""
import mpmath as mp, numpy as np, sys, json
mp.mp.dps=20
def centre(p,s,c=0):
  """The Gamma centre m_hat e^{is Eg} at a = p - c (shared: gamma_two_circles.py imports it)."""
  a=mp.mpf(p)-c;z=1j*s;P=mp.mpf(p)
  m=mp.exp(mp.loggamma(a)+mp.loggamma(1+z)-mp.loggamma(1+a+z))
  Eg=P*mp.expm1(mp.loggamma(1+z+1/P)-mp.loggamma(1+a+z+1/P)-mp.loggamma(1+z)+mp.loggamma(1+a+z))+mp.digamma(1+a+z)-mp.digamma(1+z)
  return m*mp.exp(1j*s*Eg)
def ratio(p,s,c=0):
  q=mp.mpf(p)-c-1;P=mp.mpf(p)
  F=P*mp.quad(lambda x:(1-x**P)**q*x**(P-1)*mp.exp(1j*s*P*(x-1)),mp.linspace(0,1,8+int(s*p/2)))
  return complex(F/centre(p,s,c))
if __name__=='__main__':
  S=np.geomspace(0.05,400,120); out={}
  print('p      max|F/C-1| (at s)     min Re(F/C) (at s)    far share p^(1-p)')
  for p in (1.02,1.05,1.1,1.15,1.2,1.3,1.5,1.7,2,2.5,3,4):
    R=np.array([ratio(p,s) for s in S]); d=np.abs(R-1); i=int(d.argmax()); k=int(R.real.argmin())
    out[str(p)]=dict(s=S.tolist(),re=R.real.tolist(),im=R.imag.tolist())
    print('%-6g %.4f (%.3g)        %.4f (%.3g)        %.4f'%(p,d[i],S[i],R.real[k],S[k],p**(1-p)),flush=True)
  json.dump(out,open('gamma_true_distance.json','w'))
