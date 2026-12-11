"""Lee-Yang l^p, Gamma centre: the size-only bound along the exact steepest-descent path (Dec 11).

Phi(s) = int_0^inf mu(u) e^{-isu} e^{isg(u)} du and m(s) = int mu(u) e^{-isu} du, with
mu(u) = (1-e^{-u})^(a-1) e^{-u}, g(u) = p(e^{-u/p} - 1 + u/p) (s on the scaled axis).
Centre: m(s) e^{is g(M)}, M = psi(1+a+is) - psi(1+is) (the exact mean of u).
Path (one rule for every s and p): follow the steepest-descent path of Phi's own integrand through
its saddle, starting from u = 0, until it either runs out to the right or first reaches the edge
Re u = 0 (the unit circle |x| = 1); from that edge point go flat to the right (Im u fixed). When the
edge point is a branch point u = -2 pi i k (a corner x = w^k) the flat line carries a positive weight.
Stopping at the first edge point keeps every branch point outside the loop, so the path is legitimate.
Reports, per (p, a), over sampled s:
  L1  the mass ratio  int |mu e^{-isu}| |du| / |m|   (1 means nothing cancels)
  L2  the size-only bound  int |mu e^{-isu}| |e^{is(g(u)-g(M))} - 1| |du| / |m|  (need < 1)
Floating point; sampled s; run by hand (about ten minutes).
"""
import numpy as np, mpmath as mp

def g(u,p): return p*(np.exp(-u/p)-1+u/p)
def dH(u,p,a,s): return (a-1)*np.exp(-u)/(1-np.exp(-u))-1-1j*s*np.exp(-u/p)
def d2H(u,p,a,s): return -(a-1)*np.exp(-u)/(1-np.exp(-u))**2+1j*s*np.exp(-u/p)/p

def saddle(p,a,s):
    u=np.log(1+(a-1)/(1+1j*s))
    for _ in range(60): u=u-dH(u,p,a,s)/d2H(u,p,a,s)
    return u

def trace(u0,d0,p,a,s,h=2e-3):
    pts=[u0]; u=u0+h*d0
    for _ in range(800000):
        pts.append(u); D=dH(u,p,a,s)
        if abs(u)<1e-7 or u.real>60+abs(u.imag) or u.real<-1e-3 or not np.isfinite(u): break
        u=u-h*max(abs(u),0.01)*np.conj(D)/abs(D)
    return np.array(pts)

def segments(p,a,s):
    us=saddle(p,a,s); d=np.sqrt(-1/d2H(us,p,a,s)); d/=abs(d)
    A=trace(us,d,p,a,s); B=trace(us,-d,p,a,s)
    P=np.concatenate([A[::-1],B[1:]]) if abs(A[-1])<abs(B[-1]) else np.concatenate([B[::-1],A[1:]])
    e=P[-1]; segs=[P]; k=-1
    if e.real<5:   # reached the edge Re u = 0: go flat to the right
        e0=1j*e.imag; kk=-e.imag/(2*np.pi)
        k=int(round(kk)) if abs(kk-round(kk))<0.02 else -1   # -1: edge point between corners
        if k>=0: e0=-2j*np.pi*k
        t=np.concatenate([np.geomspace(1e-9,1,400),np.linspace(1,80,4000)[1:]])
        segs=[np.concatenate([P[:-1],[e0]]),np.concatenate([[e0],e0+t])]
    return segs,k

def bounds(p,a,s):
    segs,k=segments(p,a,s)
    with np.errstate(all='ignore'):
        mu=lambda u:(1-np.exp(-u))**(a-1)*np.exp(-u)
        M=complex(mp.psi(0,1+a+1j*s)-mp.psi(0,1+1j*s)); gM=g(M,p)
        m=abs(complex(mp.gamma(a)*mp.gamma(1+1j*s)/mp.gamma(1+a+1j*s)))
        mass=num=0.0; I=0j
        for S in segs:
            c=(S[1:]+S[:-1])/2; du=np.diff(S); f=mu(c)*np.exp(-1j*s*c)
            mass+=np.sum(np.abs(f*du)); num+=np.sum(np.abs(f*(np.exp(1j*s*(g(c,p)-gM))-1)*du)); I+=np.sum(f*du)
    return mass/m, num/m, abs(I-complex(mp.gamma(a)*mp.gamma(1+1j*s)/mp.gamma(1+a+1j*s)))/m, k

if __name__=="__main__":
    S=np.concatenate([np.arange(0.2,3,0.2),np.arange(3,16,1.0),[20,30,40]])
    print("L1 mass ratio and L2 size-only bound along the steepest-descent path, max over s in [0.2, 40]")
    print("(check = |path integral of m - Gamma formula| / |m|, a test that the path is legitimate)")
    for p,a in ((8/3,8/3),(8/3,5/3),(3,3),(3,2),(4,4),(4,3),(8,8),(8,7),(23,23),(23,22),(50,50)):
        r=[(s,)+bounds(p,a,s) for s in S]; R=np.array(r)
        i=int(np.argmax(R[:,2]))
        print("p=%-6.4g a=%-6.4g L1 max %.3f | L2 max %.3f at s=%.1f %s | worst check %.1e | edge corners hit %s (-1: between corners)"%(
            p,a,R[:,1].max(),R[i,2],R[i,0],"PASS" if R[i,2]<1 else "FAIL",R[:,3].max(),sorted(set(int(x) for x in R[:,4]))))
