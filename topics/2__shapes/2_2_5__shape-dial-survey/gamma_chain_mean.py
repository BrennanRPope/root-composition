"""Lee-Yang l^p, chain form around the exact average (Dec 11, 2026). Numerical only (floating point).

Same chain as gamma_chain_total.py (Dec 10), with two changes:
1. The centre is the exact average u_bar = psi(1+a+is) - psi(1+is) of u under the weight, instead of the saddle u*.
   The first-order term then has mean zero exactly, so link 1 (x1) drops out: x1 = 0.
2. The weights in the second-order form are re-centred on u_bar and tightened:
   |X| <= s|t^2 - R^2|/(2p) + s|g(u*) - g(u_bar)|, |X - X'| <= s|u - u_bar|^2/(2p),
   Re X <= B(t) - s Im(g(u*) - g(u_bar)), with B(t) = s int_R^t (tau/p) min(1, |sin 2th| + tau|sin th|/p) dtau for t > R
   and 0 before the saddle; |e^X - 1 - X'| <= (|X|^2/2 + |X - X'|) e^{max(0, Re X)}.
   Each is one line on paper (triangle inequality, |g'(w)| <= |w|/p and |g''(w)| <= 1/p for Re w >= 0, the Dec 10
   bend bound); M1 below checks them pointwise. Re u_bar > 0 is checked numerically, not proved.
The integrals of these majorants are evaluated by quadrature (mpmath near the saddle, a numpy trapezoid rule on
6000 points further out) at sampled s, so the claim that the chain closes from p = 4 is numerical.
"""
import mpmath as mp, sys, numpy as np
from multiprocessing import Pool
mp.mp.dps=15
mp.mp.dps=15
pi=mp.pi
def total(p,c,s):
  a=p-c; q=a-1; z=a+1j*s; r=abs(1+1j*s)
  us=mp.log(1+q/(1+1j*s)); R=abs(us); th=mp.arg(us); C=mp.cos(th); S=abs(mp.sin(th))
  L1=mp.re(us); Dl=-mp.im(us)
  Lam=abs(z)*r/q
  alpha=-(mp.arg(z)+mp.arg(1+1j*s))/2; delta=th-alpha; c0=mp.cos(2*delta)
  x1b=mp.mpf(0)   # mean centre: the first-order term has mean zero exactly
  ub=mp.digamma(1+a+1j*s)-mp.digamma(1+1j*s)
  gg=lambda u: p*(mp.exp(-u/p)-1+u/p)
  d0=abs(gg(us)-gg(ub)); c1=-s*mp.im(gg(us)-gg(ub)); gpb=abs(1-mp.exp(-ub/p))
  ru=mp.re(ub*mp.exp(-1j*th)); ab2=abs(ub)**2
  Flo=mp.exp(-1/(6*(r+1))-1/(6*(a+1))-1/(12*a*(a-1)))
  K=mp.sqrt(Lam/(2*pi))/(Flo*(1-x1b))
  S2=abs(mp.sin(2*th)); Sth=abs(mp.sin(th))
  B0=lambda t: s*abs(t*t-R*R)/(2*p)
  W=lambda t: 0.5*(B0(t)+s*d0)**2+s*(t*t-2*t*ru+ab2)/(2*p)
  def B(t): return max(0,B2(t)+c1)
  def B2(t):
    if t<=R: return 0   # Re X <= 0 before the saddle (see bend sign)
    # s*int_R^t (tau/p) min(1, |sin 2th| + tau |sin th|/p) dtau
    t1=min(t,max(R,(1-S2)*p/Sth))
    v=s/p*((t1**2-R**2)/2*S2+Sth/p*(t1**3-R**3)/3)
    if t>t1: v+=s/p*(t*t-t1*t1)/2
    return v
  sg=1/mp.sqrt(Lam*c0)
  left=mp.quad(lambda t: mp.exp(-Lam*c0*(t-R)**2/2+B(t))*W(t),[max(0,R-10*sg),R])
  zs=us/2; ys=abs(mp.im(zs))
  phiR=q*mp.log(q/r)-a*L1-s*Dl
  g=lambda u: p*(mp.exp(-u/p)-1+u/p)
  ReZ=-s*mp.im(g(ub))
  D=C+s*S; rh=(pi*p/2)/S
  rt=max(R,mp.log(1+2*q/D)/C)       # psi~(rt) = -D/2
  best=None
  for kk in [0.5,1,2,4,8]:
    rc=min(R+kk*sg, (pi/2)/ys*R if ys>0 else mp.inf, rt)
    lc=rc/R
    A=mp.arg(mp.sinh(lc*zs)/(lc*zs))
    if mp.cos(2*A)<=0: continue
    cR=mp.cos(2*A)*abs(mp.sinh(zs))**2/abs(mp.sinh(lc*zs))**2
    r1=mp.quad(lambda t: mp.exp(-Lam*cR*(t-R)**2/2+B(t))*W(t),[R,rc])
    Ec=-Lam*cR*(rc-R)**2/2
    import numpy as np
    rcf=float(rc); rhf=float(rh); Cf=float(C); Sf=float(S); qf=float(q); sf=float(s); pf=float(p); Rf=float(R)
    tt=np.concatenate([[rcf],rcf+np.geomspace(1e-9,1,6000)*(rhf-rcf)])
    with np.errstate(over='ignore'):
        m=np.sqrt(np.expm1(np.minimum(tt*Cf,700))**2+4*np.sin(tt*Sf/2)**2)
    dt=np.diff(tt)
    def cum(f): return np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*dt)])
    # [rc, rt]: second-order form, e^{E+B} W, with phi' <= min(0, -(C+sS) + q/m)
    EB=float(Ec)+cum(np.minimum(0,-(Cf+sf*Sf)+qf/m))
    S2f=float(S2); Sthf=float(Sth)
    t1v=np.minimum(tt,max(Rf,(1-S2f)*pf/Sthf))
    Bv=sf/pf*((t1v**2-Rf**2)/2*S2f+Sthf/pf*(t1v**3-Rf**3)/3)+sf/pf*np.maximum(0,tt*tt-t1v*t1v)/2
    Bv=np.maximum(0,Bv+float(c1))
    Wv=0.5*(sf*np.abs(tt**2-Rf**2)/(2*pf)+sf*float(d0))**2+sf*(tt*tt-2*tt*float(ru)+float(ab2))/(2*pf)
    f1=EB+Bv+np.log(Wv+1e-300)
    # [rt, rh]: exact moduli. u = t e^{i th}
    u=tt*(Cf-1j*Sf)
    logmu=-tt*Cf+qf*np.log(np.abs(-np.expm1(-u)))
    ImP=-pf*np.exp(-tt*Cf/pf)*np.sin(tt*Sf/pf)
    phR=float(phiR); RZ=float(ReZ)
    fA=logmu+sf*ImP-RZ-phR
    fB=logmu-sf*tt*Sf-phR+np.log1p(sf*float(gpb)*np.sqrt(np.maximum(0,tt*tt-2*tt*float(ru)+float(ab2))))
    ldt=np.log(dt)
    def lseg(f):
        pc=np.logaddexp(f[1:],f[:-1])-np.log(2)+ldt
        return np.concatenate([[-np.inf],np.logaddexp.accumulate(pc)])
    L1c=lseg(f1); LA=lseg(fA); LB=lseg(fB)
    def lsub(a,b):  # log(e^a - e^b), a>=b
        with np.errstate(divide='ignore',invalid='ignore'):
            return a+np.log1p(-np.exp(np.minimum(b-a,0)))
    ks=np.arange(0,len(tt),10)
    tailA=lsub(LA[-1],LA[ks]); tailB=lsub(LB[-1],LB[ks])
    tot=np.logaddexp(np.logaddexp(L1c[ks],tailA),tailB)
    tot=np.where(np.isnan(tot),np.inf,tot)
    best_t=np.exp(tot.min())
    r2=mp.mpf(best_t); tail=mp.mpf(0)
    # flat leg u = rh*e^{i th} + t
    x0=rh*C
    fl=mp.quad(lambda t: mp.exp(-(x0+t)+q*mp.log1p(mp.exp(-(x0+t)))-s*p*mp.exp(-(x0+t)/p)-ReZ), [0,p,10*p,mp.inf])
    fl+=mp.exp(-x0+q*mp.log1p(mp.exp(-x0))-s*pi*p/2)*(1+s*gpb*(rh+abs(ub)+1))
    J=left+r1+r2+tail+fl/mp.exp(phiR)
    x2b=K*J; tot=x1b+x2b+x1b*x2b
    if best is None or tot<best[0]: best=(tot,x1b,K*left,K*r1,K*r2,K*tail,K*fl/mp.exp(phiR),c0)
  return best

def ineq_check():
  mp.mp.dps=20; worst=[0,-1e9,-1e9,1e9]
  for p in [4,5,8,23,200]:
   for c in [0,1]:
    a=p-c;q=a-1
    for s in [0.02,0.3,1,2,3,8,40,400]:
      us=mp.log(1+q/(1+1j*s)); R=abs(us); th=mp.arg(us)
      ub=mp.digamma(1+a+1j*s)-mp.digamma(1+1j*s); worst[3]=min(worst[3],float(mp.re(ub)))
      g=lambda u: p*(mp.exp(-u/p)-1+u/p)
      d0=abs(g(us)-g(ub)); c1=-s*mp.im(g(us)-g(ub)); gp=1-mp.exp(-ub/p)
      S2=abs(mp.sin(2*th)); Sth=abs(mp.sin(th)); rh=(mp.pi*p/2)/Sth
      def B2(t):
        if t<=R: return 0
        t1=min(t,max(R,(1-S2)*p/Sth)); v=s/p*((t1**2-R**2)/2*S2+Sth/p*(t1**3-R**3)/3)
        if t>t1: v+=s/p*(t*t-t1*t1)/2
        return v
      for f in np.linspace(0.01,1,40):
        t=f*rh; u=t*mp.exp(1j*th); X=1j*s*(g(u)-g(ub)); Xp=1j*s*gp*(u-ub)
        W=0.5*(s*abs(t*t-R*R)/(2*p)+s*d0)**2+s*abs(u-ub)**2/(2*p)
        worst[0]=max(worst[0],float(abs(mp.exp(X)-1-Xp)/(W*mp.exp(max(0,B2(t)+c1)))))
        worst[1]=max(worst[1],float(mp.re(X)-(B2(t)+c1)))
        worst[2]=max(worst[2],float(abs(X)-(s*abs(t*t-R*R)/(2*p)+s*d0)))
  mp.mp.dps=15
  return worst
def scan(args):
  p,c=args; w=None
  for e in mp.linspace(-2,mp.log10(1e4*p),60):
    s=10**e; b=total(p,c,s)
    if b is None: return (p,c,None)
    if w is None or b[0]>w[0]: w=(b[0],s)+tuple(b[1:])
  return (p,c,w)
def fine(args):
  p,lo,hi=args; w=None
  for s in mp.linspace(lo,hi,31):
    b=total(p,0,s)
    if w is None or b[0]>w[0]: w=(b[0],s)
  return (p,w)
if __name__=='__main__':
  print('M1. Pointwise checks of the re-centred one-step bounds along the ray (p in {4,5,8,23,200}, c in {0,1}, 8 s, 40 t):')
  w=ineq_check()
  print("  max |e^X-1-X'| / (W e^B) = %.4f (need <= 1)"%w[0])
  print('  max Re X - (B + shift)   = %.2g (need <= 0)'%w[1])
  print('  max |X| - bound          = %.2g (need <= 0)'%w[2])
  print('  min Re u_bar             = %.3g (need >= 0)'%w[3])
  ps=[4,5,6,8,20,100,1000,1e4]
  print('M2. Chain total |x2| over s in [0.01, 1e4 p] (60 log-spaced points), x1 = 0; need < 1')
  with Pool(4) as P:
    res=P.map(scan,[(p,c) for p in ps for c in [0,0.5,1]])
    for p,c,w in res:
      if w is None: print('  p=%g c=%g: no bound'%(p,c)); continue
      print('  p=%g c=%g: sup %.4f at s=%.3g | near window %.3f, right window %.3f, out to the tail %.3f, flat leg %.2g'%(p,c,float(w[0]),float(w[1]),float(w[3]),float(w[4]),float(w[5]),float(w[7])))
    print('M3. Fine scan near the worst s (c = 0, 31 points on s in [1.5, 3]); below p = 4 is where it stops')
    for p,w in P.map(fine,[(3.5,1.5,3),(3.8,1.5,3),(4,1.5,3)]):
      print('  p=%g: sup %.4f at s=%.3f %s'%(p,float(w[0]),float(w[1]),'closes' if w[0]<1 else 'does not close'))
