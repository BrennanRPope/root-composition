"""Lee-Yang l^p, toward a hand proof: checks for the chain form (Dec 10, 2026).

Numerical only (mpmath, 30 digits). Checks:
 1. The chain lemma: |prod(1+x_i) - 1| <= |x_1| o_1 ... o_1 |x_n| (the operation at k = 1),
    and |prod(1+x_i)| >= 1 - (|x_1| o_-1 ... o_-1 |x_n|) (k = -1), on random complex samples.
 2. The turn of sinh at the saddle: A(1) = arg(sinh(z*)/z*) equals -delta,
    delta = angle between the ray to the saddle and the steepest direction.
 3. The curvature identity along the ray u = lam*u*:
    phi'' = -(q/4) cos(2 A(lam)) / |sinh(lam u*/2)|^2, phi = log|mu e^{-isu}|.
"""
import random
import mpmath as mp
mp.mp.dps = 30

def op(x, y, k):
    return x + y + k*x*y

random.seed(1)
bad = 0
for _ in range(20000):
    n = random.randint(2, 6)
    xs = [complex(random.uniform(-.6, .6), random.uniform(-.6, .6)) for _ in range(n)]
    prod = 1
    for x in xs: prod *= 1 + x
    up = 0; lo = 0
    for x in xs:
        up = op(up, abs(x), 1); lo = op(lo, abs(x), -1)
    if abs(prod - 1) > up + 1e-12 or abs(prod) < 1 - lo - 1e-12: bad += 1
print('1. chain lemma: 20000 random chains, failures =', bad)

w2 = w3 = 0
for p in [4, 8, 50, 1000, 1e6]:
    for s in [0.05, 0.5, 2, 10, 100, 1000]:
        for c in [0, 1]:
            a = p - c; q = a - 1
            us = mp.log(1 + q/(1 + 1j*s)); th = mp.arg(us); R = abs(us); e = mp.exp(1j*th)
            h = lambda u: -u + q*mp.log(1 - mp.exp(-u)) - 1j*s*u
            alpha = -(mp.arg(a + 1j*s) + mp.arg(1 + 1j*s))/2
            delta = th - alpha
            w2 = max(w2, abs(mp.arg(mp.sinh(us/2)/(us/2)) + delta))
            for lam in [0.3, 1, 1.7]:
                d2 = mp.diff(lambda t: mp.re(h(t*e)), lam*R, 2)
                z = lam*us/2
                f = -(q/4)*mp.cos(2*mp.arg(mp.sinh(z)/z))/abs(mp.sinh(z))**2
                w3 = max(w3, abs(d2 - f)/abs(f))
print('2. A(1) + delta: max |error| =', mp.nstr(w2, 3))
print('3. curvature identity: max relative error =', mp.nstr(w3, 3))
