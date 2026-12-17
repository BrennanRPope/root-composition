"""Lee-Yang l^p: the steepest path located by hand, as a straight ray bent by a bounded term (Dec 17, 2026).

On the steepest path of h(u) = q A(u) - (1+is)u, A = log(1 - e^{-u}), two things are exact: Im h = Im h* and
Re h = Re h* - sig^2/2. With u = x - iy these are two straight-line relations bent by q A:
    x = x* + [sig^2/2 + q(dAr + s dAi)]/(1+s^2),    y = y* + [s sig^2/2 + q(s dAr - dAi)]/(1+s^2),
so with q = 0 the path is the straight ray of e^{-(1+is)u}. On the box Re u > 0, 0 < y < pi the bend is bounded by
the size of e^{-u} alone:  log(1 - e^{-x}) <= Ar <= log(1 + e^{-x}),  -asin(e^{-x}) <= Ai <= 0.
Together with the disc |u - u*| <= (1/sqrt K) * int(stretch majorant) (Fable's stretch lemmas, proved on paper) this
pins each point of the path in a small box for each sig, with no traced path. On each box:
  Re W = s(y - p e^{-x/p} sin(y/p)) + s Im E[g] rises in x and in y, so its largest value is at the far corner;
  |W| <= |W0 + W1 (u - u*)| at the box's corners + s |u - u*|^2 e^{-x*/p}/(2p)   (Taylor, second order);
  the whole integrand |e^{h+W}| <= (1 + e^{-x})^q e^{-x} exp(-s p e^{-x/p} sin(y/p)) e^{s Im E[g]} / |m|.
The remainder |e^W - 1 - W| is bounded as in gamma_hand_total.py (Taylor's integral remainder, min-ed with the crude
bound). The flat leg at depth D = min(p pi/2, pi) starts no further left than relation I allows at y = D, and its
integrand is explicit there.
ONE STEP IS TESTED, NOT PROVED: the forward leg moves outward (x and y never fall) and the back leg inward. The test
at the bottom traces 360 paths (p 1.05 to 100, s 0.02 to 2000) and finds no exception, and the forward leg also stays
in the wedge Re v <= 0, Re(lam v) <= 0, opposite to the back leg's (proved) wedge.
STILL COMPUTED: the sums over sig (8,000 points per leg), the flat leg's sum, the constants E[g] and |m| (mpmath),
and the sampling of s (24 values from 0.05 to 1000). Floating point.
"""
import numpy as np, sys, warnings; warnings.simplefilter('ignore')
sys.path.insert(0,'.')
from gamma_steep_path import setup
from gamma_stretch import Jreal
from gamma_hand_total import rem, logphi
MONO=True
def boxes(S,dl,xs,ys,As,q,s,back):
  out=[]
  for sig,dd in zip(S,dl):
    xl,xh,yl,yh=max(0,xs-dd),xs+dd,max(0,ys-dd),min(np.pi,ys+dd)
    if MONO:
      if back: xh,yh=min(xh,xs),min(yh,ys)
      else: xl,yl=max(xl,xs),max(yl,ys)
    for _ in range(40):
      e=np.exp(-xl)
      Arl=np.log(-np.expm1(-xl)) if xl>0 else -np.inf; Arh=np.log1p(e)
      Ail=-np.arcsin(min(1.0,e)); Aih=0.0
      dRl,dRh=Arl-As.real,Arh-As.real; dIl,dIh=Ail-As.imag,Aih-As.imag
      c=1+s*s; t=sig**2/2
      nxl=xs+(t+q*(dRl+s*dIl))/c; nxh=xs+(t+q*(dRh+s*dIh))/c
      nyl=ys+(s*t+q*(s*dRl-dIh))/c; nyh=ys+(s*t+q*(s*dRh-dIl))/c
      xl,xh,yl,yh=max(xl,nxl),min(xh,nxh),max(yl,nyl),min(yh,nyh)
    out.append((xl,xh,yl,yh))
  return np.array(out)
def total(p,s,c0=0.0):
  q,lmh,Eg,us,K,d,h,hp=setup(p,s,c0); a=q+1; L=abs((a+1j*s)/(1+1j*s)); D=min(p*np.pi/2,np.pi)
  xs,ys=us.real,-us.imag; As=np.log(-np.expm1(-us)); sk=np.sqrt(K)
  lpk=h(us).real-lmh; Fm=lambda x,y: y-p*np.exp(-x/p)*np.sin(y/p)
  W=lambda u: 1j*s*(p*np.expm1(-u/p)+u-Eg)
  tot=0; info={}
  for back in (True,False):
    smax=max(40.0,1.1*np.sqrt(2*np.pi*s)+10); S=np.linspace(1e-6,smax,8000); ds=S[1]-S[0]
    jm=np.ones_like(S) if back else Jreal(S,q,L)
    dl=np.cumsum(jm)*ds/sk                       # |u - u*| <= int_0^sig majorant / sqrt K
    B=boxes(S,dl,xs,ys,As,q,s,back)
    xl,xh,yl,yh=B.T
    if not back:                                  # forward leg: stop once the depth D is surely reached
      keep=yl<D; keep[np.argmax(~keep) if (~keep).any() else -1]=True; S,jm,xl,xh,yl,yh=S[keep],jm[keep],xl[keep],xh[keep],yl[keep],yh[keep]
      yh=np.minimum(yh,D)
    lw=lpk-S**2/2
    r=s*Fm(xh,yh)+s*Eg.imag
    uc=(xl+xh)/2-1j*(yl+yh)/2; hd=np.hypot(xh-xl,yh-yl)/2; umax=np.hypot(xh,yh)
    W0=W(us); W1=1j*s*(-np.expm1(-us/p))      # W(u) = W0 + W1 (u-u*) + R2,  |R2| <= s |u-u*|^2 max|e^{-w/p}|/(2p)
    C=[xl-1j*yl,xl-1j*yh,xh-1j*yl,xh-1j*yh]
    lin=np.max([np.abs(W0+W1*(c-us)) for c in C],axis=0); dmax=np.max([np.abs(c-us) for c in C],axis=0)
    ef=1.0 if back else np.exp(-xs/p)
    aW=np.minimum(np.abs(W(uc))+s*umax/p*hd, lin+s*dmax**2*ef/(2*p))
    lH=q*np.log1p(np.exp(-xl))-xl-s*p*np.exp(-xh/p)*np.sin(yl/p)+s*Eg.imag-lmh
    with np.errstate(all='ignore'):
      t1=aW**2*np.exp(lw+logphi(r)); t2=np.exp(lH)+(1+aW)*np.exp(lw); b=np.minimum(t1,t2)
    tot+=(b*jm).sum()*ds/sk
    if not back:
      # at the cut y = D:  s x = s x* + (D - y*) + q (Ai - Ai*),  Ai >= -asin(e^-x)   (relation I)
      i1=np.argmax(yh>=D) if (yh>=D).any() else len(S)-1; xe=xl[i1]
      for _ in range(60): xe=max(xe,xs+((D-ys)+q*(-np.arcsin(min(1.0,np.exp(-xe)))-As.imag))/s)
      xend=xe
  n=40000; Lg=80+2*np.log(1+p); u=xend-1j*D+Lg*((np.arange(n)+.5)/n)**2; du=2*Lg*(np.arange(n)+.5)/n**2
  Wu=W(u); lw=h(u).real-lmh
  rest=(rem(np.abs(Wu),Wu.real,lw,'int')*du).sum()
  return tot+rest,rest
def monotone_test():
  from gamma_steep_path import trace
  from gamma_hand_total import trace_to_depth
  bad=0; n=0
  for p in [1.05,1.2,1.5,2,3,4,8,20,100]:
    for s in np.geomspace(0.02,2000,40):
      q,lmh,Eg,us,K,d,h,hp=setup(p,s,0); D=min(p*np.pi/2,np.pi); a=q+1; lam=(a+1j*s)/(1+1j*s)
      Sf,Uf,_=trace_to_depth(us,d,K,hp,D,s); Sb,Ub,_=trace(us,d,K,hp,-1,lambda u:u.real<1e-7); n+=1
      v=hp(Uf[1:])/(a+1j*s)
      if (np.diff(Uf.real)<-1e-12).any() or (np.diff(-Uf.imag)<-1e-12).any() or (np.diff(Ub.real)>1e-12).any() \
         or (np.diff(-Ub.imag)>1e-12).any() or ((v.real>1e-12)|((lam*v).real>1e-12)).any(): bad+=1
  return n,bad
if __name__=='__main__':
  import multiprocessing as mpr
  P=[1.5,2,2.5,3,4,8,20]
  def run(p):
    R=[total(p,s)+(s,) for s in np.geomspace(0.05,1000,24)]; return p,max(R)
  with mpr.Pool(len(P)) as pool: res=pool.map(run,P)
  print('worst over 24 s in [0.05, 1000] at a = p; must stay under 1')
  for p,w in res: print(f'  p = {p:5}: total {w[0]:.3f} at s = {w[2]:.2f}  (flat leg {w[1]:.3f})')
  n,bad=monotone_test(); print(f'outward/inward legs and the forward wedge: {n} traced paths, {bad} exceptions')
