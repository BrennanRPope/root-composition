"""Lee-Yang l^p ball: the steepest-path skeleton with the PROVED stretch majorants (Fable, Dec 16 2026). Floating point.

Same skeleton as the repo's gamma_steep_path.py : weight peak*e^{-sigma^2/2}
on the exact steepest path of h(u) = q log(1-e^{-u}) - (1+is)u, remainder integrand e^h (e^W - 1 - W), W = is(g - Eg)
(the mean of W is zero, so the -W costs nothing). Three changes, each switchable so the old numbers can be reproduced:
  stretch='J'   forward majorant J(sigma) = stretch of the real problem with constant L = |lam| (Lemma F, proved);
          'line' the old tested line 1 + sqrt(1+1/q) sigma.  Backward majorant is 1 in both (Lemma B, proved).
  cut='half'    path cut at depth D = min(p pi/2, pi): the far end's steepest ray or the half-turn about the far
                end, whichever comes first (Lemma F is proved down to depth pi and FAILS past the half-turn);
      'old'     D = min(p pi/2, 2 pi).
  peak='exact'  the true peak height (default); 'B1' replaces it by its hand bound sqrt(K/(2 pi)) (peak statement B1).
  taylor='int'  |e^W - 1 - W| <= |W|^2 (e^r - 1 - r)/r^2, r = Re W   (Taylor with integral remainder; proved, one line);
         'max'  the old  |W|^2/2 * max(1, e^r).
  Both Taylor forms are min-ed with the crude bound e^r + 1 + |W| as before.
Returned: total with majorants; same with the true stretch; 'floor' = same path, true stretch, true size
|e^W - 1 - W| (no size-only bound on this path can go below it); largest j/majorant; flat leg's share.
STILL NUMERICAL: the path trace (RK4), |W| and Re W evaluated on the traced path, the sigma-sums, the flat leg's
x-sum, and the sampling of s (48 values in [0.05, 1000];
fine_checks.py repeats it with 240). Past s = 1000 the total tends to the flat leg's share p^(1-p)/sin^p(D/p) < 1. The exact peak height is used (B1 bounds it by hand).
"""
import numpy as np, sys, warnings
sys.path.insert(0,'.')
from gamma_steep_path import setup, trace
from gamma_stretch import Jreal
def phi(r):
  r=np.asarray(r,float); rr=np.where(np.abs(r)<1e-4,1.0,r)
  with np.errstate(over='ignore'): return np.where(np.abs(r)<1e-4,0.5+r/6,(np.expm1(rr)-rr)/rr**2)
def logphi(r):
  r=np.asarray(r,float); big=r>30
  with np.errstate(all='ignore'): return np.where(big,r-2*np.log(np.where(big,r,1.0)),np.log(phi(np.where(big,0.0,r))))
def rem(aW,r,lw,taylor):
  """weight e^lw times the bound on |e^W - 1 - W|, computed in logs so that huge e^r times tiny weight is safe."""
  with np.errstate(all='ignore'):
    t=aW**2*np.exp(lw+logphi(r)) if taylor=='int' else 0.5*aW**2*np.exp(lw+np.maximum(0,r))
    return np.minimum(t,np.exp(lw+r)+(1+aW)*np.exp(lw))
def trace_to_depth(us,d,K,hp,D,s=0.0):
  """repo tracer, plus one last partial RK4 step (bisection on its length) so that the leg ends exactly at depth D.
  (The repo tracer stops one step short; at large s the path dives fast and that step matters.)"""
  smax=max(40.0,1.1*np.sqrt(2*np.pi*abs(s))+10); n=int(12000*smax/40)   # depth pi is reached near sigma^2 = 2 pi s
  S,U,J=trace(us,d,K,hp,1,lambda u: u.imag<-D,smax=smax,n=n)
  f=lambda sg,u: -sg/hp(u); hs=(smax-1e-6)/n
  def step(sg,u,hh):
    k1=f(sg,u);k2=f(sg+hh/2,u+hh/2*k1);k3=f(sg+hh/2,u+hh/2*k2);k4=f(sg+hh,u+hh*k3); return u+hh/6*(k1+2*k2+2*k3+k4)
  sg,u=S[-1],U[-1]
  if sg<smax-2*hs and np.isfinite(step(sg,u,hs)) and step(sg,u,hs).imag<-D:
    lo,hi=0.0,hs
    for _ in range(50):
      mid=(lo+hi)/2
      if step(sg,u,mid).imag<-D: hi=mid
      else: lo=mid
    un=step(sg,u,lo); S=np.append(S,sg+lo); U=np.append(U,un); J=np.append(J,abs(f(sg+lo,un))*np.sqrt(K))
  return S,U,J
def total(p,s,c=0.0,stretch='J',cut='half',taylor='int',peak='exact'):
  q,lmh,Eg,us,K,d,h,hp=setup(p,s,c); a=q+1; L=abs((a+1j*s)/(1+1j*s))
  D=min(p*np.pi/2,np.pi if cut=='half' else 2*np.pi)
  W=lambda u: 1j*s*(p*np.expm1(-u/p)+u-Eg); lpk=h(us).real-lmh; sk=np.sqrt(K)
  if peak=='B1': assert lpk<=0.5*np.log(K/(2*np.pi))+1e-9, 'B1 violated'; lpk=0.5*np.log(K/(2*np.pi))   # B1: peak*sqrt(2 pi/K) <= 1
  tot=tru=flo=0; worst=0
  for sign,stop in ((-1,lambda u: u.real<1e-7),(1,lambda u: u.imag<-D)):
    S,U,J=trace(us,d,K,hp,sign,stop) if sign<0 else trace_to_depth(us,d,K,hp,D,s)
    jm=np.ones_like(S) if sign<0 else (Jreal(S,q,L) if stretch=='J' else 1+np.sqrt(1+1/q)*S)
    worst=max(worst,np.max(J/jm))
    with np.errstate(over='ignore',invalid='ignore'):
      lw=lpk-S**2/2; Wu=W(U); b=rem(np.abs(Wu),Wu.real,lw,taylor)
      ok=Wu.real<600; ex=np.where(ok,np.minimum(np.exp(lw)*np.abs(np.expm1(np.where(ok,Wu,0))-Wu),b),b)
    ds=np.gradient(S); ds[-1]=(S[-1]-S[-2])/2; ds[-2]=(S[-1]-S[-3])/2; tot+=(b*jm*ds).sum()/sk; tru+=(b*J*ds).sum()/sk; flo+=(ex*J*ds).sum()/sk
    if sign>0: uend=U[-1]
  n=NFLAT; Lg=80+2*np.log(1+p); u=uend+Lg*((np.arange(n)+.5)/n)**2; du=2*Lg*(np.arange(n)+.5)/n**2; Wu=W(u); lw=h(u).real-lmh   # quadratic grid: fine near the start of the flat leg
  with np.errstate(all='ignore'):
    rb=rem(np.abs(Wu),Wu.real,lw,taylor); rest=(rb*du).sum(); frest=(np.where(Wu.real<600,np.minimum(np.exp(lw)*np.abs(np.expm1(np.where(Wu.real<600,Wu,0))-Wu),rb),rb)*du).sum()
  assert np.isfinite(tot+rest), (p,s)
  return tot+rest,tru+rest,flo+frest,worst,rest
NFLAT=40000
SG=np.geomspace(0.05,1000,48)
def worst(p,c=0.0,**kw):
  R=[total(p,s,c,**kw)+(s,) for s in SG]; w=max(R)   # total() asserts finiteness, so max is safe
  return dict(total=w[0],true_stretch=max(r[1] for r in R),floor=max(r[2] for r in R),ratio=max(r[3] for r in R),flat=w[4],s=w[5])
if __name__=='__main__':
  warnings.simplefilter('ignore'); import json; out={}
  print('worst over 48 s in [0.05, 1000].  old = line stretch, cut min(p pi/2, 2 pi), Taylor max  (the repo skeleton)')
  print('                                 J   = proved stretch J, cut min(p pi/2, pi), Taylor max')
  print('                                 new = proved stretch J, cut min(p pi/2, pi), Taylor with integral remainder')
  print('p      a      old     J       new     (true stretch  floor   max j/J  flat leg  worst s)')
  for p,c in ((1.2,0),(1.25,0),(1.3,0),(1.35,0),(1.4,0),(1.5,0),(1.7,0),(2,0),(2,0.5),(2.5,0),(3,0),(3,1),(4,0),(4,1),(5,0),(8,0),(8,1),(20,0),(50,0),(100,0),(1000,0)):
    o=worst(p,c,stretch='line',cut='old',taylor='max'); j=worst(p,c,taylor='max'); n=worst(p,c)
    out['%g,%g'%(p,c)]=dict(old=o,J=j,new=n)
    print('%-6g %-6g %.4f  %.4f  %.4f  (%.4f         %.4f  %.4f   %.4f    %.3g)'%(p,p-c,o['total'],j['total'],n['total'],n['true_stretch'],n['floor'],n['ratio'],n['flat'],n['s']),flush=True)
  json.dump(out,open('gamma_hand_total.json','w'),indent=1)
  print('With the peak height replaced by its hand bound B1 (new skeleton otherwise):')
  for p in (1.35,1.4,1.45,1.5,1.7,2,3,4,8):
    n=worst(p,0,peak='B1'); print('  p=%-5g total %.4f at s=%.3g'%(p,n['total'],n['s']),flush=True)
