"""Stretch of the exact steepest path: closed form and the two majorants (Fable, Dec 16 2026). Floating point checks.
v = (w - w*)/(1 - w), w = e^{-u}, lam = e^{u*} = (a+is)/(1+is), L = |lam|.
  Psi(v) = [lam log(1+v) - log(1+lam v)]/(lam-1) = lam v^2 * int_0^1 r dr /((1+rv)(1+lam r v)),  sigma^2 = 2 q Psi
  j^2 = sigma^2/(q L |v|^2) = | int_0^1 2r dr /((1+rv)(1+lam r v)) |        (exact)
"""
import numpy as np
def PsiL(X,L):
    # real comparison function Psi_L(-X), 0<=X<1/L ; series near 0 for accuracy
    X=np.asarray(X,float)
    if abs(L-1)<1e-9: return np.log1p(-X)+X/(1-X)      # limit L -> 1
    return (L*np.log1p(-X)-np.log1p(-L*X))/(L-1)
def Jreal(sig,q,L,it=80):
    """majorant J(sigma): sigma/(sqrt(qL) X), X solving 2 q Psi_L(-X) = sigma^2 (bisection)."""
    sig=np.asarray(sig,float); lo=np.zeros_like(sig); hi=np.full_like(sig,1/L)
    for _ in range(it):
        mid=(lo+hi)/2
        with np.errstate(divide='ignore',invalid='ignore'):
            g=2*q*PsiL(mid,L)
        big=~(g<sig**2)   # g>=sig^2 or nan/inf
        hi=np.where(big,mid,hi); lo=np.where(big,lo,mid)
    X=(lo+hi)/2
    return np.where(sig>0,sig/(np.sqrt(q*L)*X),1.0)
