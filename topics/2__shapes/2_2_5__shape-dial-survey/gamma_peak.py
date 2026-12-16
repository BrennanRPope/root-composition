"""Lee-Yang l^p, p >= 4: the peak statement B1, proved by hand (Dec 16, 2026). This script only checks the steps.

B1 says  e^{Re h(u*)} sqrt(2 pi / K) <= |m_hat|,  m_hat = Gamma(a) Gamma(1+is) / Gamma(1+a+is),  q = a - 1 > 0.
P1 (exact identity, a few lines of algebra): with Binet's function mu(z) = log Gamma(z) - [(z - 1/2) log z - z + log sqrt(2 pi)],
       log |m_hat| - [Re h(u*) + log sqrt(2 pi / K)] = mu(q) + Re mu(1 + is) - Re mu(a + is).
    So B1 says exactly that this combination of Stirling remainders is >= 0.
P2 (Binet's first formula, known): for Re z > 0, mu(z) = int_0^oo k(t) e^{-zt} dt with the positive kernel
       k(t) = (1/(e^t - 1) - 1/t + 1/2) / t = sum_{n>=1} 2 / (t^2 + (2 pi n)^2)   (partial fractions of coth, known).
P3 (the split, a = q + 1):  mu(q) + Re mu(1+is) - Re mu(a+is)
       = int k(t) e^{-qt} (1 - e^{-t} cos st) dt   +   int k(t) e^{-t} cos st dt.
    The first area is >= 0 because its integrand is (1 - e^{-t} cos >= 1 - e^{-t} > 0).
P4 (Polya's criterion, known; integrate by parts twice): if g > 0 falls and is convex on (0, oo), then
       int_0^oo g(t) cos(st) dt = (1/s^2) int_0^oo g''(t) (1 - cos st) dt >= 0.
    Each term g_n(t) = e^{-t} / (t^2 + c^2), c = 2 pi n, is convex: g''/g = (1 + 2t/(t^2+c^2))^2 - 2(c^2 - t^2)/(t^2+c^2)^2
    >= 1 - 2/c^2 >= 1 - 1/(2 pi^2) > 0. So the second area is >= 0 too, and B1 holds for every a > 1 and every s.
Printed: the largest error in P1, the kernel's partial fractions at a few t, and the smallest value of each area seen.
"""
import mpmath as mp
from gamma_bell import peak_ratio
mp.mp.dps=30
mu=lambda z: mp.loggamma(z)-((z-mp.mpf(1)/2)*mp.log(z)-z+mp.log(2*mp.pi)/2)
k=lambda t: (1/mp.expm1(t)-1/t+mp.mpf(1)/2)/t
kpf=lambda t: mp.nsum(lambda n: 2/(t**2+(2*mp.pi*n)**2),[1,mp.inf])
if __name__=='__main__':
  e1=0; m1=mp.inf; m2=mp.inf; grid=[]
  for c in (0,0.5,1):
    for p in (4,5,6.3,8,20,50,100,1000):
      for s in (0.01,0.1,0.5,1,2,3,5,10,30,100,1000):
        a=p-c;q=a-1;z=1j*s
        lhs=-mp.log(peak_ratio(p,s,c)); rhs=mu(q)+mp.re(mu(1+z))-mp.re(mu(a+z))
        e1=max(e1,abs(lhs-rhs)/max(1,abs(rhs)))
        A=mu(q)-mp.re(mu(a+z)); B=mp.re(mu(1+z)); m1=min(m1,A); m2=min(m2,B)
  print('P1 identity: largest relative error %.1e over p in 4..1000, a = p, p - 1/2, p - 1 and 11 s'%float(e1))
  print('P2 kernel: k(t) vs its partial fractions at t = 0.1, 1, 10: %s'%', '.join('%.12f / %.12f'%(float(k(t)),float(kpf(t))) for t in (0.1,1,10)))
  print('P3 first area  mu(q) - Re mu(a+is): smallest seen %.3e (proved >= 0 pointwise)'%float(m1))
  print('P4 second area Re mu(1+is):          smallest seen %.3e (proved >= 0 by Polya)'%float(m2))
  print('   convexity margin 1 - 1/(2 pi^2) = %.4f'%float(1-1/(2*mp.pi**2)))
