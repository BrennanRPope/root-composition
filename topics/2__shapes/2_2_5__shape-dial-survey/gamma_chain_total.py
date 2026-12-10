"""Lee-Yang l^p, chain form: the whole chain joined (Dec 10, 2026). Numerical only (floating point).

Every pointwise inequality used here is proved on paper (gamma_chain.py, gamma_links.py and the page),
except link 1's two-variable inequality (one hump past the saddle), which is checked on a grid only.
What is NOT a hand bound yet: the one-variable integrals of these explicit majorants are evaluated by
quadrature (mpmath near the saddle, a numpy trapezoid rule on 6000 points further out), and s is sampled.
Pieces: x1 (link 3); |m^| from below (link 2); near the saddle a Gaussian with curvature Lambda cos 2delta
on the left and Lambda cos(2A(lam_c)) |sinh z*|^2/|sinh lam_c z*|^2 on the right (the bend identity);
further out phi' <= min(0, -(C+sS) + q/m), m = sqrt((e^{tC}-1)^2 + 4 sin^2(tS/2)) <= |e^u - 1|, kept in
second-order form |e^X-1-X'| <= W e^B; past a switch point (optimised) the exact moduli of mu e^{-isP} and
mu e^{-isu}; then the flat leg at Im u = -pi p/2. Joined with the operation at k = 1.
"""
import mpmath as mp, sys
mp.mp.dps=15
pi=mp.pi
def total(p,c,s):
  a=p-c; q=a-1; z=a+1j*s; r=abs(1+1j*s)
  us=mp.log(1+q/(1+1j*s)); R=abs(us); th=mp.arg(us); C=mp.cos(th); S=abs(mp.sin(th))
  L1=mp.re(us); Dl=-mp.im(us)
  Lam=abs(z)*r/q
  alpha=-(mp.arg(z)+mp.arg(1+1j*s))/2; delta=th-alpha; c0=mp.cos(2*delta)
  x1b=s*R/p*(abs(a+1+2j*s)/(2*abs(z)*r)+1/(12*r)+1/(12*a*abs(z)))
  Flo=mp.exp(-1/(6*(r+1))-1/(6*(a+1))-1/(12*a*(a-1)))
  K=mp.sqrt(Lam/(2*pi))/(Flo*(1-x1b))
  W=lambda t: 0.5*(s*max(t,R)*abs(t-R)/p)**2+s*(t-R)**2/(2*p)
  B=lambda t: s*abs(t*t-R*R)/(2*p)
  sg=1/mp.sqrt(Lam*c0)
  left=mp.quad(lambda t: mp.exp(-Lam*c0*(t-R)**2/2+B(t))*W(t),[max(0,R-10*sg),R])
  zs=us/2; ys=abs(mp.im(zs))
  phiR=q*mp.log(q/r)-a*L1-s*Dl
  g=lambda u: p*(mp.exp(-u/p)-1+u/p)
  ReZ=-s*mp.im(g(us))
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
    Bv=sf*np.abs(tt**2-Rf**2)/(2*pf)
    Wv=0.5*(sf*np.maximum(tt,Rf)*np.abs(tt-Rf)/pf)**2+sf*(tt-Rf)**2/(2*pf)
    f1=EB+Bv+np.log(Wv+1e-300)
    # [rt, rh]: exact moduli. u = t e^{i th}
    u=tt*(Cf-1j*Sf)
    logmu=-tt*Cf+qf*np.log(np.abs(-np.expm1(-u)))
    ImP=-pf*np.exp(-tt*Cf/pf)*np.sin(tt*Sf/pf)
    phR=float(phiR); RZ=float(ReZ)
    fA=logmu+sf*ImP-RZ-phR
    fB=logmu-sf*tt*Sf-phR+np.log1p(sf*Rf*np.abs(tt-Rf)/pf)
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
    fl+=mp.exp(-x0+q*mp.log1p(mp.exp(-x0))-s*pi*p/2)*(1+s*(rh+R+1)*R/p)
    J=left+r1+r2+tail+fl/mp.exp(phiR)
    x2b=K*J; tot=x1b+x2b+x1b*x2b
    if best is None or tot<best[0]: best=(tot,x1b,K*left,K*r1,K*r2,K*tail,K*fl/mp.exp(phiR),c0)
  return best
if __name__=='__main__':
  ps=[float(x) for x in sys.argv[1:]] or [8,10,20,50,100,1000,1e4,1e6]
  print('chain total |x1| o_1 |x2| over s in [0.01, 1e4 p] (90 log-spaced points), c in {0, 0.5, 1}; need < 1')
  for p in ps:
    w=None
    for c in [0,0.5,1]:
      for e in mp.linspace(-2,mp.log10(1e4*p),90):
        s=10**e; b=total(p,c,s)
        if b is None: print('no bound',p,c,float(s)); continue
        if w is None or b[0]>w[0]: w=(b[0],c,s)+b[1:]
    print('p=%g: sup %.4f at c=%g s=%.3g | x1 %.3g, near window %.3g, right window %.3g, out to the tail %.3g, flat leg %.2g, cos 2delta %.3f'%((p,float(w[0]),w[1],float(w[2]))+tuple(float(x) for x in w[3:6])+(float(w[6]),float(w[8]),float(w[9]))))
    sys.stdout.flush()
