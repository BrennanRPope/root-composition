"""Lee-Yang l^p: one contour for every s (Dec 10, 2026). NUMERICAL ONLY (mpmath quadrature, not interval
arithmetic). Section N3, "Toward a hand proof: one ray".

Bounds sup_s |Phi(s)/(m(s) e^Z(s)) - 1| from above with absolute values inside the integral, along the contour
"ray from u = 0 through the saddle u*, then flat (horizontal) once Im u = -pi p/2". Notation as in gamma_limit.py:
  mu(u) = e^-u (1 - e^-u)^q, q = a - 1, a = p - c;  m(s) = int mu e^{-isu} = Gamma(a)Gamma(1+is)/Gamma(1+a+is);
  Phi(s) = int mu exp(-isp(1 - e^{-u/p}));  g(u) = p(e^{-u/p} - 1 + u/p);  u* = log(1 + q/(1+is));
  Z = i s g(u*) (the large-p limit's own factor);  ubar = psi(1+a+is) - psi(1+is) (the exact mean).
Second-order split (the first-order term has an exact mean):
  Phi/(m e^Z) - 1 = E[e^X - 1 - X] + E[X - X'] + i s g'(u*)(ubar - u*),  X = is(g(u)-g(u*)), X' = is g'(u*)(u-u*),
so |...| <= B1 + (1/|m|) int_ray |mu e^{-isu}| (|e^X-1-X| + s|u-u*|^2/(2p)) |du| + flat leg (size only).
Run: python3 gamma_ray.py  (several minutes).
"""
import mpmath as mp, numpy as np
mp.mp.dps = 20

def bound(p, c, s):
    a = p - c; q = a - 1
    us = mp.log(1 + q/(1 + 1j*s))
    g = lambda u: p*(mp.exp(-u/p) - 1 + u/p)
    Z = 1j*s*g(us)
    ub = mp.digamma(1 + a + 1j*s) - mp.digamma(1 + 1j*s)
    M = mp.gamma(a)*mp.gamma(1 + 1j*s)/mp.gamma(1 + a + 1j*s)
    B1 = s*abs(1 - mp.exp(-us/p))*abs(ub - us)
    th = mp.arg(us); e = mp.exp(1j*th); R = abs(us)
    logmuB = lambda u: -mp.re(u) + q*mp.log(abs(-mp.expm1(-u))) + s*mp.im(u)
    def f(r):
        u = r*e; X = 1j*s*(g(u) - g(us))
        return mp.exp(logmuB(u))*(abs(mp.exp(X) - 1 - X) + s*abs(u - us)**2/(2*p))
    rh = (mp.pi*p/2)/abs(mp.sin(th))
    pts = [x for x in [0, R*0.5, R*0.8, R, R*1.25, R*2, R*4, R*10] if x < rh] + [rh]
    ray = mp.quad(f, pts)/abs(M)
    uh = rh*e
    def fh(t):
        u = uh + t
        A = mp.exp(-1j*s*p*(1 - mp.exp(-u/p)))
        return mp.exp(-mp.re(u) + q*mp.log(abs(-mp.expm1(-u))))*(abs(A) + mp.exp(s*mp.im(u))*abs(mp.exp(Z)))
    flat = mp.quad(fh, [0, 1, 5, 20, mp.inf])/abs(mp.exp(Z))/abs(M)
    return float(B1), float(ray), float(flat), float(abs(th + (mp.arg(a + 1j*s) + mp.arg(1 + 1j*s))/2))

if __name__ == '__main__':
    print("sup over 50 values of s in [0.05, 30p] (log grid); delta = angle between ray and steepest direction")
    for p in [4, 6, 8, 10, 20, 50, 200]:
        for c in [0, 1]:
            best = (0,); dmax = 0
            for s in np.geomspace(0.05, 30*p, 50):
                b1, b2, b3, d = bound(p, c, float(s)); dmax = max(dmax, d)
                if b1 + b2 + b3 > best[0]: best = (b1 + b2 + b3, s, b1, b2, b3)
            print("p=%g c=%g: sup %.3f at s=%.2f (B1 %.3f, ray %.3f, flat %.1e); max delta %.3f (pi/4 = 0.785)"
                  % ((p, c) + best + (dmax,)), flush=True)
