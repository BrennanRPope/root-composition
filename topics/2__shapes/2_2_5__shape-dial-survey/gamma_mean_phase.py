"""Lee-Yang l^p, p >= 4: centring on the exact average of the phase (Dec 11, 2026). Floating point.

Phi_hat(s)/m_hat(s) is exactly the average of e^{isg(u)} over the Gamma ratio's own weight mu(u)e^{-isu}du/m_hat:
    Phi_hat = int_0^inf mu e^{-isu} e^{isg(u)} du,   m_hat = int_0^inf mu e^{-isu} du = Gamma(a)Gamma(1+is)/Gamma(1+a+is).
So a natural centre is the exponential of that average, m_hat e^{is E[g]}, and E[g] has a closed form with no path:
    E[e^{-u/p}] = f(is + 1/p)/f(is),  f(z) = Gamma(a)Gamma(1+z)/Gamma(1+a+z),   E[u] = u_bar = psi(1+a+is) - psi(1+is),
    E[g] = p(E[e^{-u/p}] - 1) + u_bar.
This compares, against the true Phi_hat (real-axis integral), the relative size of the remainder for two centres:
    A: m_hat e^Z,  Z = isg(u_bar)       (the Dec 11 centre: g at the average of u)
    B: m_hat e^{is E[g]}                 (this file: the average of g)
both measured as |Phi_hat - centre| / |centre|, the quantity the Rouche step needs (under 1).
Numerical only: Phi_hat by a trapezoid sum on [0, 80 + 2 log(1+p)] with 4e6 points; worst over 30 log-spaced s in
[0.05, min(4 sqrt(p) + 10, 12)]; past s = 12 the real-axis sum loses to cancellation (|m_hat| falls like e^{-pi s/2}),
so larger s is not tested here (the certificates and the chain cover it).
"""
import numpy as np, mpmath as mp
def errs(p,s,c=0.0):
  a=p-c; q=a-1; z=1j*s
  f=lambda w: complex(mp.exp(mp.loggamma(a)+mp.loggamma(1+w)-mp.loggamma(1+a+w)))
  mh=f(z); ub=complex(mp.digamma(1+a+z)-mp.digamma(1+z))
  g=lambda u: p*(np.exp(-u/p)-1+u/p)
  Eg=p*(f(z+1/p)/mh-1)+ub
  U=80+2*np.log1p(p); u=np.linspace(0,U,4_000_001); h=u[1]-u[0]
  y=np.exp(q*np.log(-np.expm1(-u[1:]))-u[1:])*np.exp(1j*s*p*np.expm1(-u[1:]/p))
  Phi=h*(y.sum()-y[-1]/2)
  A=mh*np.exp(1j*s*g(ub)); B=mh*np.exp(1j*s*Eg)
  return abs(Phi-A)/abs(A), abs(Phi-B)/abs(B)
if __name__=='__main__':
  print('Worst over s of |Phi_hat - centre|/|centre| at the edge a = p (need < 1):')
  print('   p     A: g at the average    B: average of g    worst s (B)')
  for p in (4,5,8,20,100,1000):
    wa=wb=(0,0)
    for s in np.geomspace(0.05,min(4*np.sqrt(p)+10,12),30):
      ea,eb=errs(p,s); wa=max(wa,(ea,s)); wb=max(wb,(eb,s))
    print('  %-5g %.4f               %.4f             %.3g'%(p,wa[0],wb[0],wb[1]))
