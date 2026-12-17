"""Lee-Yang l^p: the steepest path located by hand, as a straight ray bent by a bounded term (Dec 17, 2026).

On the steepest path of h(u) = q A(u) - (1+is)u, A = log(1 - e^{-u}), two things are exact: Im h = Im h* and
Re h = Re h* - sig^2/2. With u = x - iy these are two straight-line relations bent by q A:
    x = x* + [sig^2/2 + q(dAr + s dAi)]/(1+s^2),    y = y* + [s sig^2/2 + q(s dAr - dAi)]/(1+s^2),
so with q = 0 the path is the straight ray of e^{-(1+is)u}. On the box Re u > 0, 0 < y < pi the bend is bounded by
the size of e^{-u} alone:  log(1 - e^{-x}) <= Ar <= log(1 + e^{-x}),  -asin(e^{-x}) <= Ai <= 0.
Together with the disc |u - u*| <= (1/sqrt K) * int(stretch majorant) (Fable's stretch lemmas, proved on paper) this
pins each point of the path in a small box for each sig, with no traced path.
SHARPER BOXES (Dec 17, later): the bend is bounded over the box itself, not only by the box's distance from 0
(bend_range: each extreme of log(1 - e^{-u}) over a box sits at a corner or at one named point, by two derivative
signs), and each box starts from the last one's near sides (the leg is monotone in sig, by the trap below). That cut
the path's share by about 40%; what is left is mostly the flat leg, the far end's own wave. On each box:
  Re W = s(y - p e^{-x/p} sin(y/p)) + s Im E[g] rises in x and in y, so its largest value is at the far corner;
  |W| <= |W0 + W1 (u - u*)| at the box's corners + s |u - u*|^2 e^{-x*/p}/(2p)   (Taylor, second order);
  the whole integrand |e^{h+W}| <= (1 + e^{-x})^q e^{-x} exp(-s p e^{-x/p} sin(y/p)) e^{s Im E[g]} / |m|.
The remainder |e^W - 1 - W| is bounded as in gamma_hand_total.py (Taylor's integral remainder, min-ed with the crude
bound). The flat leg at depth D = min(p pi/2, pi) starts no further left than relation I allows at y = D, and its
integrand is explicit there.
THE OUTWARD STEP (Dec 17, proved on paper): the forward leg moves outward (x and y never fall) and the back leg inward.
In zeta = 1/(e^u - 1) = A'(u), h'(u) = q zeta - (1+is), the saddle is the corner zeta* = (1+is)/q, and the steepest path
moves by d zeta/d sigma = sigma zeta(1+zeta)/h'. x rises iff Re h' < 0 and y rises iff Im h' < 0, i.e. iff zeta is in the
quarter-plane Q = {Re zeta < 1/q, Im zeta < s/q}. On Q's vertical wall the velocity's real part is
-sigma Im(zeta)(1 + 2/q)/|h'| < 0, on its horizontal wall the imaginary part is -sigma (s/q)(1 + 2 Re zeta)/|h'| < 0,
wherever Im zeta > 0 and Re zeta > -1/2, which is exactly the image of Fable's box (0 < y < pi, Re u > 0). So the forward
leg, which starts into Q, never leaves it; the back leg's quarter-plane (both inequalities reversed) traps it the same way.
Checked below: velocities on the walls at 200,000 random points, and 360 traced paths.
STILL COMPUTED: the sums over sig (8,000 points per leg), the flat leg's sum, the constants E[g] and |m| (mpmath),
and the sampling of s (24 values from 0.05 to 1000). Floating point.
"""
import numpy as np, sys, warnings; warnings.simplefilter('ignore')
sys.path.insert(0,'.')
from gamma_steep_path import setup
from gamma_stretch import Jreal
from gamma_hand_total import rem, logphi
def bend_range(xl,xh,yl,yh):
  """The exact range of A = log(1 - e^{-u}) over the box x in [xl, xh], y in [yl, yh] (u = x - iy, 0 <= y <= pi).
  With t = e^{-x}:  |1 - e^{-u}|^2 = (1 - t)^2 + 4t sin^2(y/2) rises in y, and in t it is a parabola lowest at t = cos y;
  the angle -Im A = atan(t sin y / (1 - t cos y)) rises in t, and in y it rises until cos y = t (value asin t), then falls.
  So each extreme sits at a corner or at one named interior point. (1 - t is written -expm1(-x) to avoid cancellation.)"""
  tl,th=np.exp(-xh),np.exp(-xl); om={tl:-np.expm1(-xh),th:-np.expm1(-xl)}
  g=lambda t,y: om[t]**2+4*t*np.sin(y/2)**2
  c=np.cos(yl); gmin=np.sin(yl)**2 if tl<=c<=th else min(g(tl,yl),g(th,yl))
  gmax=max(g(tl,yh),g(th,yh))
  ang=lambda t,y: np.arctan2(t*np.sin(y),om[t]+2*t*np.sin(y/2)**2)
  yc=np.arccos(min(1.0,th)); amax=np.arcsin(min(1.0,th)) if yl<=yc<=yh else max(ang(th,yl),ang(th,yh))
  amin=min(ang(tl,yl),ang(tl,yh))
  with np.errstate(divide='ignore'): return 0.5*np.log(gmin),0.5*np.log(gmax),-amax,-amin
def boxes(S,dl,xs,ys,As,q,s,back):
  """Boxes for the path at each sigma in S (increasing): start from the stretch disc, the saddle side (the trap) and the
  last box's near sides (the leg is monotone in sigma), then iterate the two path relations with the bend's exact range
  over the current box. Each step keeps the true point, so the boxes only shrink. A forward box that comes out empty
  means the path is already past depth pi there; it is marked at depth pi."""
  out=[]
  for sig,dd in zip(S,dl):
    xl,xh,yl,yh=max(0,xs-dd),xs+dd,max(0,ys-dd),min(np.pi,ys+dd)
    if back: xh,yh=min(xh,xs),min(yh,ys)
    else: xl,yl=max(xl,xs),max(yl,ys)
    if out:
      P=out[-1]
      if back: xh,yh=min(xh,P[1]),min(yh,P[3])
      else: xl,yl=max(xl,P[0]),max(yl,P[2])
    for _ in range(60):
      Arl,Arh,Ail,Aih=bend_range(xl,xh,yl,yh)
      dRl,dRh=Arl-As.real,Arh-As.real; dIl,dIh=Ail-As.imag,Aih-As.imag
      c=1+s*s; t=sig**2/2
      nxl=xs+(t+q*(dRl+s*dIl))/c; nxh=xs+(t+q*(dRh+s*dIh))/c
      nyl=ys+(s*t+q*(s*dRl-dIh))/c; nyh=ys+(s*t+q*(s*dRh-dIl))/c
      e=1e-9; nxl-=e*(1e-3+abs(nxl)); nyl-=e*(1e-3+abs(nyl)); nxh+=e*(1e-3+abs(nxh)); nyh+=e*(1e-3+abs(nyh))  # outward rounding
      xl,xh,yl,yh=max(xl,nxl),min(xh,nxh),max(yl,nyl),min(yh,nyh)
      if xl>xh or yl>yh:
        if back or yh<np.pi*(1-1e-9): raise ValueError('empty box at sigma %g'%sig)
        P=out[-1]; xl,xh,yl,yh=P[0],P[1],np.pi,np.pi; break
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
def barrier_test(N=200000):
  rng=np.random.default_rng(1); worst=[-1.0]*4
  for _ in range(N):
    p=1+10**rng.uniform(-2,2); q=p-1; s=10**rng.uniform(-2,3.5)
    for k,z in enumerate((1/q+1j*rng.uniform(0,s/q), rng.uniform(-0.5,1/q)+1j*s/q,
                          1/q+1j*s/q*(1+10**rng.uniform(-3,3)), 1/q*(1+10**rng.uniform(-3,3))+1j*s/q)):
      v=z*(1+z)/(q*z-(1+1j*s)); c=(v.real, v.imag, -v.real, -v.imag)[k]/abs(v); worst[k]=max(worst[k],c)
  return worst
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
  P=[1.33,1.5,2,2.5,3,4,8,20]
  def run(p):
    R=[total(p,s)+(s,) for s in list(np.geomspace(0.05,1000,24))+list(np.linspace(2,8,7))]; return p,max(R)
  with mpr.Pool(len(P)) as pool: res=pool.map(run,P)
  print('worst over 31 s in [0.05, 1000] (24 spread out, 7 more in [2, 8]) at a = p; must stay under 1')
  for p,w in res: print(f'  p = {p:5}: total {w[0]:.3f} at s = {w[2]:.2f}  (flat leg {w[1]:.3f})')
  w=barrier_test(); print('outward part of the velocity on the four walls, largest (must be <= 0):',[round(x,6) for x in w])
  n,bad=monotone_test(); print(f'outward/inward legs and the forward wedge: {n} traced paths, {bad} exceptions')
