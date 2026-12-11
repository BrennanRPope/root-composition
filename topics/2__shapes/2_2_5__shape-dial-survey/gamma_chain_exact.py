"""Lee-Yang l^p, p >= 4: the exact-average comparison, certified at single points (Dec 11, 2026). Ball arithmetic.

Claim checked at each listed (p, a = p - c, s):   |Phi_hat(s) - m_hat(s) e^Z| / |m_hat(s) e^Z|  <=  printed bound,
with Z = i s g(u_bar), u_bar = psi(1+a+is) - psi(1+is), g(u) = p(e^{-u/p} - 1 + u/p), and
    Phi_hat(s) - m_hat e^Z = int_path mu(u) e^{-isu} e^Z (e^X - 1 - X') du,   X = is(g(u) - g(u_bar)),  X' = is g'(u_bar)(u - u_bar).
The X' term integrates to zero exactly because u_bar is the mean of u under mu e^{-isu} (the Gamma ratio's log-derivative).
The path runs from 0 along the ray through the saddle u* = log(1 + (a-1)/(1+is)) down to Im u = -2 pi, then flat to the
right; the integrand is analytic on Re u > 0 and decays to the right, so moving the real axis there changes nothing.
Bound = (upper Riemann sum of |mu e^{-isu}| |e^X - 1 - X'| over adaptive cells, each evaluated on a ball covering the cell)
        + (explicit tail past Re u = Re(turn) + 80:  |mu| <= e^{-x}(1 + e^{-x})^{a-1},  |e^{-isu} e^{isg(u)}| <= 1)
        divided by |m_hat| = |Gamma(a)Gamma(1+is)/Gamma(1+a+is)| (Arb enclosure). The factor e^Z is left out of the
        integrand, so the result bounds the remainder against the centre's size |m_hat e^Z|, which is what the zero count
        needs (label corrected Dec 11; the tail carries max(|e^Z|, 1/|e^Z|) to cover either direction).
g is evaluated as lam u^2 phi2(lam u), lam = 1/p, phi2(x) = (e^{-x} - 1 + x)/x^2 (series with a remainder for |x| <= 1/2),
so no cancellation at large p. All arithmetic is python-flint (Arb) balls; the printed number is an upper bound.
What this is NOT yet: a cover of every s and every p. It certifies single points only.
"""
import sys
from multiprocessing import Pool
from flint import acb, arb, ctx
ctx.prec=80
I=acb(0,1); PI=arb.pi(); DEPTH=2*PI   # flat turn at Im u = -2 pi
def bound(p,c,s,cells=400,tol=1e-3):
  p=arb(p); a=p-c; q=a-1; s=arb(s)
  us=(1+q/(1+I*s)).log(); th=us.arg(); R=abs(us)
  ub=(1+a+I*s).digamma()-(1+I*s).digamma()
  lam=1/p
  def phi2(x):
    # (e^{-x}-1+x)/x^2 = sum_k (-x)^k/(k+2)!, with an explicit remainder for |x|<=1/2
    if float(abs(x).upper())<=0.5:
      tot=acb(0); term=acb(1)/2; k=0
      for k in range(30):
        tot+=term; term=term*(-x)/(k+3)
      return tot+acb(0,0)+acb(arb(0,float(abs(term).upper())*2),arb(0,float(abs(term).upper())*2))
    return ((-x).exp()-1+x)/(x*x)
  g=lambda u: lam*u*u*phi2(lam*u)
  gub=g(ub); gp=1-(-ub/p).exp()
  D=DEPTH if DEPTH else PI*p/2; rh=D/abs(th.sin())
  e=(I*th).exp()
  def f(u):  # upper bound of |mu e^{-isu}(e^X-1-X')| on a ball u
    X=I*s*(g(u)-gub); Xp=I*s*gp*(u-ub)
    m=abs(1-(-u).exp()); mh=arb(m.upper())
    v=(-u.real+s*u.imag).exp()*mh**q*abs(X.exp()-1-Xp)
    return arb(v.upper())
  def seg(z0,z1,depth=0):
    mid=(z0+z1)/2; L=abs(z1-z0)
    ball=acb(arb(mid.real.mid(),(abs(z1.real-z0.real)/2).upper()),arb(mid.imag.mid(),(abs(z1.imag-z0.imag)/2).upper()))
    up=f(ball)*L
    lo=f(acb(mid.real.mid(),mid.imag.mid()))*L
    if depth<18 and float(up.upper())>float(lo.mid())*(1+tol)+1e-14:
      return seg(z0,mid,depth+1)+seg(mid,z1,depth+1)
    return arb(up.upper())
  J=arb(0)
  U1=rh*e
  N=cells
  for k in range(N):
    J+=seg(U1*k/N,U1*(k+1)/N)
  # flat leg U1 + x, x in [0, T], then tail
  x0=U1.real; T=arb(80)
  for k in range(N):
    J+=seg(U1+T*k/N,U1+T*(k+1)/N)
  X0=x0+T
  A=(-s*gub.imag).exp(); A=A if float(A.lower())>=1 else 1/A; Bq=s*abs(gp)
  tail=(1+(-X0).exp())**q*(-X0).exp()*(A+(-s*D).exp()*(1+Bq*(X0+1+D+abs(ub))))
  J+=tail
  mh=abs((a).gamma()*(1+I*s).gamma()/(1+a+I*s).gamma())
  return J/mh, J, mh
def run(a):
  p,c,s=a; b=bound(p,c,s,cells=200)[0]
  return p,c,s,float(b.upper())
if __name__=='__main__':
  pts=[(4,0,s) for s in (0.05,0.3,1,1.6,2.2,3,5,10,30,120)]+[(4,1,1.7),(5,0,2.4),(8,0,2.2),(50,0,4),(1000,0,11),(1e5,0,20)]
  print('Certified upper bounds on |Phi_hat - m_hat e^Z| / |m_hat e^Z| at single points (need < 1):')
  with Pool(4) as P:
    for p,c,s,b in P.map(run,pts): print('  p=%g c=%g s=%g:  <= %.4f'%(p,c,s,b))
  print('For comparison, the chain of one-step bounds (gamma_chain_mean.py) gives 0.96 at p = 4, s = 2.2.')
