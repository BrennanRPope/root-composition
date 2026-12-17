"""Lee-Yang l^p, p >= 4: the skeleton on the exact steepest path (Dec 11, 2026). Floating point.

Same set-up as gamma_bell.py (weight e^{h(u)}, h(u) = q log(1 - e^{-u}) - (1 + is)u, saddle u*, centre m_hat e^{is E g}).
The straight line through u* only touches the steepest path, which is why the bell statement B2 resisted a hand
proof. Here the path is the exact steepest path of h: Im h stays at Im h(u*) and Re h falls by exactly sigma^2/2,
    h(u(sigma)) = h(u*) - sigma^2/2,     du/dsigma = -sigma / h'(u),
traced by RK4 in sigma from u* both ways (classical saddle-point method with explicit error bounds: Olver,
Asymptotics and Special Functions, ch. 4; for Gamma, Boyd 1994. Known math, not ours). So the weight along the path
is exactly  peak * e^{-sigma^2/2},  and the only new thing to bound is the stretch  j(sigma) = |du/dsigma| sqrt(K).
  Backward leg: from u* to the end point u = 0 (where h -> -infinity).    Tested majorant: j <= 1.
  Forward leg:  from u* until depth Im u = -D, then flat to the right, D = min(p pi/2, 2 pi). (Dec 16: was D = 2 pi.
                In x = e^{-u/p} the flat leg is the ray at angle D/p into x = 0; D = p pi/2 makes it the ray at angle
                pi/2, the far end's own steepest direction for e^{isx}. D = 2 pi made it the ray at angle 2 pi/p, which
                turns into a non-decaying half-turn as p -> 2: the bound at p = 2 fell from 704 to 1.13.)  Tested majorant: j <= 1 + gamma sigma,
                gamma = sqrt(1 + 1/q), the path's far-out speed at s = 0 (there h ~ -u, so sigma^2/2 ~ u and j ~ sqrt(K) sigma).
The remainder majorant is the one of gamma_bell.py B3 with the weight replaced by peak e^{-sigma^2/2} (peak from B1)
and |du| by the stretch majorant; the flat leg past depth 2 pi uses the true weight (its share is printed).
Printed per p: the total (must stay under 1), the same sum with the true stretch, the largest j / majorant seen
(must stay <= 1), the flat leg's share, and the s where the total is worst.
"""
import numpy as np, mpmath as mp
def setup(p,s,c):
  a=p-c;q=a-1;z=1j*s
  lmh=float(mp.re(mp.loggamma(a)+mp.loggamma(1+z)-mp.loggamma(1+a+z)))
  ub=complex(mp.digamma(1+a+z)-mp.digamma(1+z))
  Eg=p*complex(mp.expm1(mp.loggamma(1+z+1/p)-mp.loggamma(1+a+z+1/p)-mp.loggamma(1+z)+mp.loggamma(1+a+z)))+ub
  us=complex(mp.log(1+q/(1+z))); K=abs(q*np.exp(us)/np.expm1(us)**2)
  d=np.exp(-1j*(np.angle(1+z)+np.angle(1+z+q))/2)
  h=lambda u: q*np.log(-np.expm1(-u))-(1+1j*s)*u
  hp=lambda u: q/np.expm1(u)-(1+1j*s)
  return q,lmh,Eg,us,K,d,h,hp
def trace(us,d,K,hp,sign,stop,smax=40.0,n=12000):
  f=lambda sg,u: -sg/hp(u)
  sg=1e-6; u=us+sign*sg*d/np.sqrt(K); hs=(smax-sg)/n; S=[sg]; U=[u]
  for i in range(n):
    k1=f(sg,u);k2=f(sg+hs/2,u+hs/2*k1);k3=f(sg+hs/2,u+hs/2*k2);k4=f(sg+hs,u+hs*k3)
    un=u+hs/6*(k1+2*k2+2*k3+k4)
    if not np.isfinite(un) or stop(un): break
    u=un; sg+=hs; S.append(sg); U.append(u)
  S=np.array(S); U=np.array(U); return S,U,np.abs(f(S,U))*np.sqrt(K)
def total(p,s,c=0.0):
  q,lmh,Eg,us,K,d,h,hp=setup(p,s,c)
  W=lambda u: 1j*s*(p*np.expm1(-u/p)+u-Eg); lpk=h(us).real-lmh
  tot=0; tru=0; worst=0; phase=0
  legs=((-1,lambda u: u.real<1e-7),(1,lambda u: u.imag<-min(p*np.pi/2,2*np.pi)))
  for sign,stop in legs:
    S,U,J=trace(us,d,K,hp,sign,stop); x=U.real; y=-U.imag
    phase=max(phase,np.max(np.abs((h(U)-h(us)).imag)),np.max(np.abs((h(U)-h(us)).real+S**2/2)/(1+S**2)))
    jm=np.ones_like(S) if sign<0 else 1+np.sqrt(1+1/q)*S; worst=max(worst,np.max(J/jm))
    with np.errstate(over='ignore'):
      m=np.exp(lpk-S**2/2); Wu=W(U); eW=np.exp(Wu.real); aW=np.abs(Wu)
      m2=np.minimum(m*eW,np.exp(q*np.exp(-x)-x-s*p*np.exp(-x/p)*np.sin(y/p)-lmh+s*Eg.imag))
    b=np.minimum(0.5*aW**2*np.maximum(m,m2),m2+(1+aW)*m)
    ds=np.gradient(S); tot+=(b*jm*ds).sum()/np.sqrt(K); tru+=(b*J*ds).sum()/np.sqrt(K)
    if sign>0: uend=U[-1]
  n=40000; L=80+2*np.log(1+p); u=uend+L*(np.arange(n)+.5)/n; Wu=W(u); eW=np.exp(Wu.real)
  rest=(np.minimum(0.5*np.abs(Wu)**2*np.maximum(1,eW),eW+1+np.abs(Wu))*np.exp(h(u).real-lmh)).sum()*L/n
  return tot+rest,tru+rest,worst,rest,phase
if __name__=='__main__':
  print('Skeleton on the exact steepest path, worst over 24 s (stretch majorant: 1 backward, 1 + sqrt(1+1/q) sigma forward):')
  for p,c in ((1.5,0),(2,0),(2.2,0),(2.5,0),(3,0),(3,0.9),(3.5,0),(4,0),(4,1),(5,0),(8,0),(20,0),(100,0),(1000,0)):
    w=max((total(p,s,c)+(s,)) for s in np.geomspace(0.05,6*np.sqrt(p)+30,24))
    print('  p=%-5g a=p-%g  total %.3f  (true stretch %.3f; max j/majorant %.3f; flat leg %.2g; path check %.1e) at s=%.3g'%(p,c,*w))
