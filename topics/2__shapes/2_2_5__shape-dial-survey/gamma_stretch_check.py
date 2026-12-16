"""Checks of the stretch lemmas for the exact steepest path (Fable, Dec 16 2026). Floating point; checks, not proofs.
Notation: h(u) = q log(1-e^{-u}) - (1+is)u, saddle e^{u*} = lam = (a+is)/(1+is), L = |lam|, w = e^{-u},
          v = (w - w*)/(1 - w)   (u = 0 <-> v = infinity;  u = +infinity <-> v = -1/lam;  saddle <-> v = 0).
S0 path:      h(u(sigma)) = h(u*) - sigma^2/2 on the traced points (independent evaluation of h).
S1 identity:  sigma^2/(2q) = Psi(v) = [lam Log(1+v) - Log(1+lam v)]/(lam-1), principal logs, on the back leg and
              on the forward leg down to depth pi (Im u >= -pi).
S2 closed form of the stretch: j = sigma/(sqrt(qL)|v|).
S3 back-leg sector: Re v >= 0 and Re(lam v) >= 0 (smallest values printed)  => j <= 1 (Lemma B).
S4 forward leg down to depth pi: Im w > 0 and |w| < 1 (so the chord formula is legal there).
S5 forward majorants: j <= J(sigma) <= 1 + sqrt(L/q) sigma <= 1 + sqrt(1+1/q) sigma  (Lemma F).
S6 past the half-turn (depth > pi) the principal formula is off by exactly 2 pi s/q (one turn about the far end),
   which is why Lemma F is stated down to depth pi only.
"""
import numpy as np, sys, warnings
warnings.simplefilter('ignore'); sys.path.insert(0,'.')
from gamma_steep_path import setup, trace
from gamma_stretch import Jreal
def run(p,s,c,depth=np.pi):
    q,lmh,Eg,us,K,d,h,hp=setup(p,s,c); a=q+1; lam=(a+1j*s)/(1+1j*s); L=abs(lam); ws=1/lam
    Psi=lambda v,w:(lam*np.log((1-ws)/(1-w))-np.log((w/ws)*(1-ws)/(1-w)))/(lam-1)   # 1+v and 1+lam v in stable form, principal logs
    r={}
    S,U,J=trace(us,d,K,hp,-1,lambda u:u.real<1e-7); w=np.exp(-U); v=(w-ws)/(1-w); k=slice(3,None)
    r['S0']=np.max(np.abs(h(U)-h(us)+S**2/2)/(1+S**2))
    r['S1']=np.max(np.abs(Psi(v,w)-S**2/(2*q))[k]/(1+S[k]**2))
    r['S2']=np.max(np.abs(S/(np.sqrt(q*L)*np.abs(v))-J)[k])
    r['S3']=min(np.min(v.real[k]/np.abs(v[k])),np.min((lam*v).real[k]/np.abs(lam*v[k]))); r['jb']=np.max(J)
    S,U,J=trace(us,d,K,hp,1,lambda u:u.imag<-depth); w=np.exp(-U); v=(w-ws)/(1-w)
    r['S0']=max(r['S0'],np.max(np.abs(h(U)-h(us)+S**2/2)/(1+S**2)))
    r['S1']=max(r['S1'],np.max(np.abs(Psi(v,w)-S**2/(2*q))[k]/(1+S[k]**2)))
    r['S2']=max(r['S2'],np.max(np.abs(S/(np.sqrt(q*L)*np.abs(v))-J)[k]))
    r['S4']=min(np.min(w.imag[k]/np.abs(w[k])) if s>0 else 1,np.min(1-np.abs(w)))
    Jm=Jreal(S,q,L); g=np.sqrt(L/q)
    r['S5a']=np.max(J[k]/Jm[k]); r['S5b']=np.max(Jm[k]/(1+g*S[k])); r['S5c']=g/np.sqrt(1+1/q)
    return r
if __name__=='__main__':
    rng=np.random.default_rng(7); W={}
    cases=[(p,s,c) for p in (1.05,1.2,1.5,2,2.5,3,4,6,10,30,100,1000) for c in (0,0.5,1) for s in (0.01,0.1,0.5,1,2,3.5,7,20,80,300) if p-c-1>0.02]
    cases+=[(float(np.exp(rng.uniform(np.log(1.03),np.log(2000)))),float(np.exp(rng.uniform(np.log(0.01),np.log(500)))),float(rng.uniform(0,1))) for _ in range(300)]
    cases=[(p,s,c) for p,s,c in cases if p-c-1>0.02]
    for p,s,c in cases:
        r=run(p,s,c)
        for key,val in r.items():
            if key in ('S3','S4'): W[key]=min(W.get(key,9),val)
            else: W[key]=max(W.get(key,0),val)
    print('%d cases: p in [1.03, 2000], a in [p-1, p] (q > 0.02), s in [0.01, 500]'%len(cases))
    print('S0 path check, largest |h(u)-h(u*)+sigma^2/2|/(1+sigma^2):      %.1e'%W['S0'])
    print('S1 principal-branch identity, largest relative error:          %.1e'%W['S1'])
    print('S2 closed form j = sigma/(sqrt(qL)|v|), largest error:         %.1e'%W['S2'])
    print('S3 back leg: smallest cos(arg v), cos(arg lam v) (need >= 0):  %.4f ;  largest j on the back leg %.6f (need <= 1)'%(W['S3'],W['jb']))
    print('S4 forward leg to depth pi: smallest Im w/|w| and 1-|w| (need > 0): %.2e'%W['S4'])
    print('S5 forward leg: largest j/J %.6f (need <= 1); largest J/(1+sqrt(L/q) sigma) %.6f (need <= 1); largest sqrt(L/q)/sqrt(1+1/q) %.6f (need <= 1)'%(W['S5a'],W['S5b'],W['S5c']))
    # S6: past the half-turn
    for p,s in ((4,2.25),(8,5.0),(20,3.0)):
        q,lmh,Eg,us,K,d,h,hp=setup(p,s,0); a=q+1; lam=(a+1j*s)/(1+1j*s); ws=1/lam
        S,U,J=trace(us,d,K,hp,1,lambda u:u.imag<-2*np.pi); w=np.exp(-U); v=(w-ws)/(1-w)
        df=(S**2/(2*q)-((lam*np.log((1-ws)/(1-w))-np.log((w/ws)*(1-ws)/(1-w)))/(lam-1)).real)
        i=np.argmax(df>1e-6); Jm=Jreal(S,q,abs(lam))
        print('S6 p=%g s=%g: formula exact down to depth %.3f (pi = 3.142...); past it the gap is %.6f = 2 pi s/q = %.6f; largest j/J past it %.4f'%(p,s,-U[i-1].imag,df[-1],2*np.pi*s/q,np.max(J[i:]/Jm[i:]) if i>0 else 0))
