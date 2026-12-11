"""Lee-Yang l^p, p >= 4: the skeleton of a hand proof around the exact average (Dec 11, 2026). Floating point.

Three steps, each one line on paper, take the exact remainder to a bound built from two explicit weights:
  1. Phi_hat - m_hat e^Z = e^Z int_path mu e^{-isu} (e^X - 1 - X') du      (contour shift; X' has mean zero at u_bar)
  2. |e^X - 1 - X'| <= |X - X'| + |e^X - 1 - X|,  |X - X'| <= s|v|^2/(2p),  |e^X - 1 - X| <= |X|^2/2 max(1, |e^X|),
     |X| <= s|v| k(v),  k(v) = min(2, G + |v|/(2p)),  v = u - u_bar,  G = |g'(u_bar)|     (|g'| <= 2, |g''| <= 1/p on Re w >= 0)
  3. also |e^X - 1 - X'| <= |e^X| + 1 + s G|v|  (crude, for far out), and keep the smaller of the two at each point.
The weights are |mu e^{-isu}| (the Gamma ratio's own integrand) and |mu e^{-isu} e^X| (the real integrand, over e^Z).
Path: 0 -> along the ray through u* down to Im u = -2 pi -> flat to the right. Numbers here are floating-point sums
on 400,000 points, at sampled s: they show how much room each step leaves, not a proof.
H1: the three bounds at sample points; H2: the worst over s of the kept bound (min of 2 and 3) at p = 4, 5, 8, 20.
"""
import numpy as np, mpmath as mp
def path(p,a,s,D=2*np.pi,n=200000):
  us=complex(mp.log(1+(a-1)/(1+1j*s))); th=np.angle(us); rh=D/abs(np.sin(th))
  t=np.linspace(1e-9,rh,n); u1=t*np.exp(1j*th); du1=np.exp(1j*th)*np.gradient(t)
  x=np.linspace(0,120+4*a,n); u2=rh*np.exp(1j*th)+x; du2=np.gradient(x)+0j
  return np.concatenate([u1,u2]),np.concatenate([du1,du2])
def parts(p,c,s):
  a=p-c;q=a-1
  ub=complex(mp.digamma(1+a+1j*s)-mp.digamma(1+1j*s))
  mh=abs(complex(mp.gamma(a)*mp.gamma(1+1j*s)/mp.gamma(1+a+1j*s)))
  u,du=path(p,a,s)
  g=lambda u: p*(np.exp(-u/p)-1+u/p)
  lw=-u.real+s*u.imag+q*np.log(np.abs(-np.expm1(-u)))+np.log(np.abs(du))-np.log(mh)   # log of |mu e^{-isu}||du|/|m^|
  v=u-ub; X=1j*s*(g(u)-g(ub)); gp=1-np.exp(-ub/p); G=abs(gp)
  k=np.minimum(2,G+np.abs(v)/(2*p)); av=np.abs(v)
  w=np.exp(lw); wE=np.exp(lw+X.real); wM=np.exp(lw+np.maximum(0,X.real))   # weights, formed in logs (no overflow)
  T2w=s*av**2/(2*p)*w+0.5*s*s*av**2*k*k*wM
  crw=wE+w+s*G*av*w
  exw=np.abs(np.exp(np.minimum(lw+X,700))-w*(1+1j*s*gp*v))
  return dict(exact=np.sum(exw),kept=np.sum(np.minimum(T2w,crw)),taylor=np.sum(T2w),crude=np.sum(crw),
              mass_gamma=np.sum(w),mass_real=np.sum(wE))
if __name__=='__main__':
  print('H1. Bounds on |Phi_hat - m_hat e^Z|/|m_hat e^Z| (c = 0); mass = absolute integral of each weight over |m_hat|')
  for p,s in [(4,0.3),(4,1),(4,2.2),(4,3),(4,6),(4,20),(4,100),(8,2.2),(50,4),(1000,11)]:
    r=parts(p,0,s); print('  p=%g s=%g: exact %.3f | kept %.3f | Taylor only %.3g | crude only %.3g | mass %.2f, %.2f'%(p,s,r['exact'],r['kept'],r['taylor'],r['crude'],r['mass_gamma'],r['mass_real']))
  print('H2. Worst kept bound over s (40 log-spaced s from 0.05 to 200), c in {0, 0.5, 1}; need < 1')
  for p in [4,5,8,20]:
    w=max((parts(p,c,s)['kept'],c,s) for c in (0,0.5,1) for s in np.geomspace(0.05,200,40))
    print('  p=%g: %.3f at c=%g, s=%.3g'%(p,w[0],w[1],w[2]))
