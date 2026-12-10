"""Lee-Yang l^p, chain form with no quadrature (Dec 10, 2026). Numerical evaluation (mpmath, 15 digits) of an explicit bound.

gamma_chain_total.py integrates the chain's majorants by quadrature. Here every integral is replaced by a finite sum
of elementary terms, each one an upper bound proved by a one-line monotonicity or a Gaussian moment:
  * the two Gaussian windows at the saddle: int_0^inf x^2 exp(-Lm x^2/2 + b x) dx <= e^{b^2/(2Lm)} sqrt(2pi/Lm) (1/Lm + b^2/Lm^2)
    (the whole real line), after B(t) <= b x and W(t) <= w x^2 on each side; the near side is taken all the way to 0;
  * past the window, the slope bound phi' <= min(0, -D + q/m) is applied on a geometric grid: on each segment the bound
    is taken at the segment's left end, which is legitimate because q/(e^{tC}-1) and pi q/(2 S t) (from
    |e^u - 1| >= 2|sin(tS/2)| >= (2/pi) tS while tS <= pi) both fall with t, and W e^B rises with t, so each segment
    contributes e^{E_k + B(t_{k+1})} W(t_{k+1}) (1 - e^{sl h})/(-sl);
  * the tail of |mu e^{-isP}| e^{-Re Z}: the same step bound with slope min(0, -D + q/m) + sS - s e^{-tC/p} sin(T - tS/p),
    starting from E + B at the switch point (|Im X| <= B from |g'(w)| <= |w|/p), and far out the pointwise bound
    log|mu| <= -tC + q e^{-tC} with the exact bend factor e^{-sp e^{-tC/p} sin(tS/p)} (one hump in t, so its least value
    on a segment is at an end);
  * the tail of |mu e^{-isu}|(1 + |X'|): the step bound with the plain slope;
  * the flat leg: int_{x0}^inf e^{-y - sp e^{-y/p}} dy = p (sp)^{-p} gamma(p, w0), with gamma(p, w) <= w^p e^{-w}/(p - w)
    for w < p and <= Gamma(p) otherwise.
The window widths (kk), the grid scale and the switch point are chosen to make the bound smallest; any choice is a valid
bound. What is still numerical: these finite sums are evaluated in floating point, and s is sampled. The pointwise
bounds themselves are the chain's (gamma_chain.py, gamma_links.py, gamma_onehump.py and the page).
"""
import mpmath as mp, sys
pi=mp.pi
def M2(Lm,b): return mp.exp(b*b/(2*Lm))*mp.sqrt(2*pi/Lm)*(1/Lm+b*b/Lm**2)
def segint(sl,hh): return hh if sl==0 else (1-mp.exp(sl*hh))/(-sl)
def closed(p,c,s,kks=(0.5,1,2,4,8)):
  p=mp.mpf(p); s=mp.mpf(s)
  a=p-c; q=a-1; z=a+1j*s; r=abs(1+1j*s)
  us=mp.log(1+q/(1+1j*s)); R=abs(us); th=mp.arg(us); C=mp.cos(th); S=abs(mp.sin(th)); T=abs(th)
  L1=mp.re(us); Dl=-mp.im(us); Lam=abs(z)*r/q
  alpha=-(mp.arg(z)+mp.arg(1+1j*s))/2; c0=mp.cos(2*(th-alpha))
  x1b=s*R/p*(abs(a+1+2j*s)/(2*abs(z)*r)+1/(12*r)+1/(12*a*abs(z)))      # link 3
  Flo=mp.exp(-1/(6*(r+1))-1/(6*(a+1))-1/(12*a*(a-1)))                   # link 2
  K=mp.sqrt(Lam/(2*pi))/(Flo*(1-x1b))
  sg=1/mp.sqrt(Lam*c0); zs=us/2; ys=abs(mp.im(zs))
  phiR=q*mp.log(q/r)-a*L1-s*Dl
  g=lambda u: p*(mp.exp(-u/p)-1+u/p); ReZ=-s*mp.im(g(us))
  D=C+s*S; rh=(pi*p/2)/S
  b=s*R/p; left=(b*b/2+s/(2*p))*M2(Lam*c0,b)
  def qm(t0,t1):
    v=q/mp.expm1(t0*C)
    if t1*S<=pi: v=min(v,pi*q/(2*S*t0))
    return v
  def slB(t0,t1): return min(0,-D+qm(t0,t1))
  def slA(t0,t1):
    x1=T-t1*S/p
    w=mp.exp(-t1*C/p)*mp.sin(x1) if x1>=0 else mp.exp(-t0*C/p)*mp.sin(x1)
    return slB(t0,t1)+s*S-s*w
  Bt=lambda t: s*abs(t*t-R*R)/(2*p)
  W=lambda t: 0.5*(s*max(t,R)*abs(t-R)/p)**2+s*(t-R)**2/(2*p)
  def fAmax(t0,t1):
    e0=mp.exp(-t0*C/p)*mp.sin(t0*S/p); e1=mp.exp(-t1*C/p)*mp.sin(t1*S/p)
    return -t0*C+q*mp.exp(-t0*C)-s*p*min(e0,e1)-ReZ-phiR
  x0=rh*C; w0=s*p*mp.exp(-x0/p)
  if w0<p: fl1=mp.exp(q*mp.exp(-x0)-ReZ-x0-w0)*p/(p-w0)
  else: fl1=mp.exp(q*mp.exp(-x0)-ReZ+mp.loggamma(p+1)-p*mp.log(s*p))
  fl=(fl1+mp.exp(-x0+q*mp.exp(-x0)-s*pi*p/2)*(1+s*(rh+R+1)*R/p))/mp.exp(phiR)
  best=None
  for kk in kks:
    rc=min(R+kk*sg,(pi/2)/ys*R if ys>0 else mp.inf)
    lc=rc/R; A=mp.arg(mp.sinh(lc*zs)/(lc*zs))
    if mp.cos(2*A)<=0: continue
    cR=mp.cos(2*A)*abs(mp.sinh(zs))**2/abs(mp.sinh(lc*zs))**2
    xc=rc-R; r1=(0.5*(s*rc/p)**2+s/(2*p))*M2(Lam*cR,s*(2*R+xc)/(2*p))
    Ec=-Lam*cR*xc**2/2
    for h in [sg,1/D,mp.mpf(1)]:
      grid=[rc]; k=0
      while grid[-1]<rh:
        k+=1; grid.append(min(rh,rc+h*(mp.mpf(2)**(k/2.)-1)))
      n=len(grid)-1
      Eg=[Ec]; O=[mp.mpf(0)]
      for k in range(n):
        t0,t1=grid[k],grid[k+1]; sl=slB(t0,t1); hh=t1-t0
        O.append(O[-1]+mp.exp(Eg[-1]+Bt(t1))*W(t1)*segint(sl,hh)); Eg.append(Eg[-1]+sl*hh)
      TB=[mp.mpf(0)]*(n+1); PA=[mp.mpf(0)]*(n+1)
      for k in range(n-1,-1,-1):
        t0,t1=grid[k],grid[k+1]
        TB[k]=TB[k+1]+mp.exp(Eg[k])*(1+s*R*(t1-R)/p)*segint(slB(t0,t1),t1-t0)
        PA[k]=PA[k+1]+mp.exp(fAmax(t0,t1))*(t1-t0)
      for nsw in range(0,n,max(1,n//24)):
        EA=Eg[nsw]+Bt(grid[nsw]); acc=mp.mpf(0); tA=PA[nsw]
        for k in range(nsw,n):
          t0,t1=grid[k],grid[k+1]; hh=t1-t0; sl=slA(t0,t1)
          acc+=mp.exp(EA)*segint(sl,hh) if sl<=0 else mp.exp(EA+sl*hh)*hh
          EA+=sl*hh; tA=min(tA,acc+PA[k+1])
          if acc>tA: break
        x2=K*(left+r1+O[nsw]+TB[nsw]+tA+fl); tot=x1b+x2+x1b*x2
        if best is None or tot<best[0]:
          best=(tot,x1b,K*left,K*r1,K*O[nsw],K*(TB[nsw]+tA),K*fl)
  return best
if __name__=='__main__':
  sys.path.insert(0,'.')
  from gamma_chain_total import total
  # spot check of |Im X| <= B along the ray: psi(t) = s(Im P + tS) - Re Z against s|t^2 - R^2|/(2p)
  worst=-1
  for p in [50,1e3,1e6]:
    for s in [0.1,3,30,1e3,p,1e3*p]:
      for c in [0,1]:
        a=p-c; q=a-1; us=mp.log(1+q/(1+1j*s)); R=abs(us); th=mp.arg(us); C=mp.cos(th); S=abs(mp.sin(th))
        g=lambda u: p*(mp.exp(-u/p)-1+u/p); ReZ=-s*mp.im(g(us))
        for lam in [0.2,0.7,1.3,3,10,100]:
          t=lam*R; psi=s*(-p*mp.exp(-t*C/p)*mp.sin(t*S/p)+t*S)-ReZ; B=s*abs(t*t-R*R)/(2*p)
          if B>0: worst=max(worst,psi/B)
  print('|Im X| <= B along the ray: largest psi/B over 216 points = %.4f (need <= 1)'%worst)
  ps=[float(x) for x in sys.argv[1:]] or [50,100,1e3,1e4,1e6,1e9]
  print('closed-form chain total over s in [0.01, 1e4 p] (60 log-spaced points), c in {0, 0.5, 1}; need < 1')
  for p in ps:
    w=None
    for c in [0,0.5,1]:
      for e in mp.linspace(-2,mp.log10(1e4*p),60):
        s=10**e; b=closed(p,c,s)
        if b is None: print('no bound',p,c,float(s)); continue
        if w is None or b[0]>w[0]: w=(b[0],c,s)+b[1:]
    qd=total(p,w[1],w[2])[0]
    print('p=%g: sup %.3g at c=%g s=%.3g (quadrature there %.3g, ratio %.2f) | x1 %.2g, near window %.2g, right window %.2g, out to the switch %.2g, tails %.2g, flat leg %.1g | p*sup/log^2 p = %.3f'%((p,float(w[0]),w[1],float(w[2]),float(qd),float(w[0]/qd))+tuple(float(x) for x in w[3:9])+(float(w[0])*p/float(mp.log(p))**2,)))
    sys.stdout.flush()
