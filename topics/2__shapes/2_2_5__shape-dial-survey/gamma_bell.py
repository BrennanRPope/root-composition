"""Lee-Yang l^p, p >= 4: the bell-curve comparison for the Gamma ratio's weight along the steepest-crossing path
(Dec 11, 2026). Floating point.

Weight: e^{h(u)} = mu(u) e^{-isu},  h(u) = q log(1 - e^{-u}) - (1 + is)u,  q = a - 1.  Saddle u* = log(1 + q/(1+is)).
With mu_ = q^{-1}(1 + is) and lam = 1 + mu_, the change of h along the line u* + t d is a closed form:
    Delta(t) = h(u* + t d) - h(u*) = q [ log(1 + mu_(1 - e^{-td})) - mu_ t d ],   K = |h''(u*)| = q |mu_ lam|,
and d (d^2 = conj(mu_ lam)/|mu_ lam|) is the steepest direction. Three statements are tested here.
  B1 (peak):  e^{Re h(u*)} sqrt(2 pi / K) <= |m_hat|   (a Stirling-type fact about the Beta function).
  B2 (bell):  Re Delta(t) <= -tau^2 / (2(1 + beta tau)),  tau = t sqrt(K), on both legs of the line, with one beta.
              It depends only on the one complex number mu_; the needed beta is printed per q.
  B3 (joined): with the weight replaced by min(bell majorant from B1, B2;  e^{q e^{-x} - x - s y}/|m_hat|) and the
              real integrand by min(that times |e^W|;  e^{q e^{-x} - x - s p e^{-x/p} sin(y/p)}/|m_hat e^{is E g}|)
              (u = x - iy; from log|1 - e^{-u}| <= log(1 + e^{-x}) <= e^{-x} and sin(y/p) >= 0 for 0 <= y <= 2 pi),
              the skeleton of gamma_steep_centre.py is summed again; it must stay under 1. The short real segment
              and the flat leg past depth 2 pi still use the true weight (their share is printed).
"""
import numpy as np, mpmath as mp
BETA=0.62
def setup(p,s,c):
  a=p-c;q=a-1;z=1j*s
  lmh=float(mp.re(mp.loggamma(a)+mp.loggamma(1+z)-mp.loggamma(1+a+z)))
  ub=complex(mp.digamma(1+a+z)-mp.digamma(1+z))
  Eg=p*complex(mp.expm1(mp.loggamma(1+z+1/p)-mp.loggamma(1+a+z+1/p)-mp.loggamma(1+z)+mp.loggamma(1+a+z)))+ub
  us=complex(mp.log(1+q/(1+z))); K=abs(q*np.exp(us)/np.expm1(us)**2)
  d=np.exp(-1j*(np.angle(1+z)+np.angle(1+z+q))/2)
  h=lambda u: q*np.log(-np.expm1(-u))-(1+1j*s)*u
  return q,lmh,Eg,us,K,d,h
def peak_ratio(p,s,c=0.0):
  q,lmh,Eg,us,K,d,h=setup(p,s,c); return np.exp(h(us).real+0.5*np.log(2*np.pi/K)-lmh)
def beta_needed(r,s,n=4000):
  mu=r*(1+1j*s); lam=1+mu; q=1/r; d=np.exp(-1j*(np.angle(mu)+np.angle(lam))/2); K=q*abs(mu*lam)
  us=np.log(lam/mu); F=lambda w: q*(np.log1p(mu*(-np.expm1(-w)))-mu*w)
  tf=(2*np.pi+us.imag)/(-d.imag); L=us.imag/d.imag; A=us-L*d; out=0
  for dv,T in ((d,min(tf,1e4)),((-d,L) if A.real>0 else (-us/abs(us),abs(us)))):
    t=np.geomspace(1e-3/np.sqrt(K),T*(1-1e-9),n); w=(us+t*dv)-us
    D=F(w).real if dv is d or A.real>0 else (q*np.log(-np.expm1(-(us+t*dv)))-(1+1j*s)*(us+t*dv)).real-(q*np.log(-np.expm1(-us))-(1+1j*s)*us).real
    tau=t*np.sqrt(K); out=max(out,np.max((tau**2/(2*np.maximum(-D,1e-300))-1)/tau))
  return out
def joined(p,s,c=0.0,n=40000):
  q,lmh,Eg,us,K,d,h=setup(p,s,c)
  def W(u): return 1j*s*(p*np.expm1(-u/p)+u-Eg)
  L=us.imag/d.imag; A=us-L*d; tf=(2*np.pi+us.imag)/(-d.imag); lpk=h(us).real-lmh; tot=0; true=0
  for dv,T,back in ((((-d,L) if A.real>0 else (-us/abs(us),abs(us)))+(True,)),(d,tf,False)):
    t=(np.arange(n)+.5)/n*T; dt=T/n; tau=t*np.sqrt(K); u=us+t*dv; x=u.real; y=-u.imag
    wt=np.exp(h(u).real-lmh)
    with np.errstate(over='ignore'):
      m=np.minimum(np.exp(lpk-tau**2/(2*(1+BETA*tau))),np.exp(q*np.exp(-x)-x-s*y-lmh))
      Wu=W(u); eW=np.exp(Wu.real)
      m2=np.minimum(m*eW,np.exp(q*np.exp(-x)-x-s*p*np.exp(-x/p)*np.sin(y/p)-lmh+s*Eg.imag))
    assert (m>=wt*(1-1e-9)).all() and (m2>=wt*eW*(1-1e-9)).all()
    aW=np.abs(Wu)
    tot+=np.minimum(0.5*aW**2*np.maximum(m,m2),m2+(1+aW)*m).sum()*dt
    true+=(np.minimum(0.5*aW**2*np.maximum(1,eW),eW+1+aW)*wt).sum()*dt
  segs=([(0j,complex(A.real,0))] if A.real>0 else [])+[(us+tf*d,us+tf*d+80)]; rest=0
  for z0,z1 in segs:
    u=z0+(z1-z0)*(np.arange(n)+.5)/n; Wu=W(u); eW=np.exp(Wu.real)
    rest+=(np.minimum(0.5*np.abs(Wu)**2*np.maximum(1,eW),eW+1+np.abs(Wu))*np.exp(h(u).real-lmh)).sum()*abs(z1-z0)/n
  return tot+rest, true+rest, rest
if __name__=='__main__':
  print('B1. Peak ratio e^{Re h(u*)} sqrt(2pi/K)/|m_hat| over 30 s in [0.01, 1000] (need <= 1):')
  for p in (4,8,20,100,1000):
    v=[peak_ratio(p,s) for s in np.geomspace(0.01,1000,30)]; print('  p=%-5g min %.4f  max %.4f'%(p,min(v),max(v)))
  print('B2. Needed beta over 60 s in [0.003, 3000], both legs (the joined check uses beta = %.2f):'%BETA)
  for r in (0.5,0.3,0.1,0.01,0.001):
    print('  q=%-6g needed beta %.3f'%(1/r,max(beta_needed(r,s) for s in np.geomspace(0.003,3000,60))))
  print('B3. Joined skeleton with the majorants, worst over 24 s (true-weight value and real+flat legs in brackets):')
  for p,c in ((4,0),(4,1),(5,0),(8,0),(20,0),(100,0)):
    w=max((joined(p,s,c)+(s,)) for s in np.geomspace(0.05,6*np.sqrt(p)+30,24))
    print('  p=%-4g a=p-%g  %.3f  (true weight %.3f; real+flat legs %.2g) at s=%.3g'%(p,c,w[0],w[1],w[2],w[3]))
