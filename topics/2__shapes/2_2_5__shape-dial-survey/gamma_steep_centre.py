"""Lee-Yang l^p, p >= 4: the hand-proof skeleton around the average-of-the-phase centre, on a path that crosses the
peak at its steepest angle (Dec 11, 2026). Floating point.

Centre: m_hat e^{is E[g]} (see gamma_mean_phase.py). With W = is(g(u) - E[g]), which has mean zero exactly under the
Gamma ratio's weight, the remainder is one integral:
    Phi_hat/(m_hat e^{is E[g]}) - 1 = (1/m_hat) int_path mu(u) e^{-isu} (e^W - 1 - W) du,
so two one-line bounds suffice, kept pointwise as the smaller one:
    Taylor:  |e^W - 1 - W| <= (1/2)|W|^2 max(1, |e^W|);     crude:  |e^W - 1 - W| <= |e^W| + 1 + |W|.
Path (piecewise straight): from 0 along the real axis to A, then to the saddle u* = log(1 + (a-1)/(1+is)) along the
steepest-descent direction d = exp(-i(arg(1+is) + arg(1+is+a-1))/2) of mu e^{-isu} at u*, on through u* along d down
to Im u = -2 pi, then flat to the right (A is where the line through u* along d meets the real axis; if that lies
left of 0 the path goes straight from 0 to u*). The integrand is analytic on Re u > 0, so the path changes nothing.
Printed: the worst kept bound over s, and the worst 'mass', the absolute integral of the weight over |m_hat|
(1 means nothing cancels along the path). Edge a = p.
"""
import numpy as np, mpmath as mp
def path(us,d,D=2*np.pi,n=60000):
  L=us.imag/d.imag; A=us-L*d
  V=[0j]+([complex(A.real,0)] if A.real>0 else [])+[us]
  t=(D+us.imag)/(-d.imag); V+=[us+t*d]; V+=[V[-1]+80]
  pts=[];dus=[]
  for a,b in zip(V[:-1],V[1:]):
    tt=(np.arange(n)+0.5)/n; pts.append(a+(b-a)*tt); dus.append(np.full(n,(b-a)/n))
  return np.concatenate(pts),np.concatenate(dus)
def bound(p,s,c=0.0):
  a=p-c;q=a-1;z=1j*s
  lmh=mp.loggamma(a)+mp.loggamma(1+z)-mp.loggamma(1+a+z)
  ub=complex(mp.digamma(1+a+z)-mp.digamma(1+z))
  Eg=p*complex(mp.expm1(mp.loggamma(1+z+1/p)-mp.loggamma(1+a+z+1/p)-mp.loggamma(1+z)+mp.loggamma(1+a+z)))+ub
  us=complex(mp.log(1+q/(1+z))); d=np.exp(-1j*(np.angle(1+z)+np.angle(1+z+q))/2)
  u,du=path(us,d)
  W=1j*s*(p*np.expm1(-u/p)+u-Eg)
  lw=-u.real+s*u.imag+q*np.log(np.abs(-np.expm1(-u)))+np.log(np.abs(du))-float(mp.re(lmh))
  b=np.minimum(0.5*np.abs(W)**2*np.maximum(1,np.exp(W.real)),np.exp(W.real)+1+np.abs(W))
  w=np.exp(lw); return (w*b).sum(), w.sum()
if __name__=='__main__':
  print('Worst over 30 log-spaced s in [0.05, 6 sqrt(p) + 30], edge a = p (kept bound needs < 1):')
  print('   p      kept bound   at s     mass (1 = no cancelling)')
  for p in (4,5,8,20,100,1000,1e4):
    wb=(0,0); wm=0
    for s in np.geomspace(0.05,6*np.sqrt(p)+30,30):
      B,M=bound(p,s); wb=max(wb,(B,s)); wm=max(wm,M)
    print('  %-6g %.2e     %-7.3g  %.4f'%(p,wb[0],wb[1],wm))
