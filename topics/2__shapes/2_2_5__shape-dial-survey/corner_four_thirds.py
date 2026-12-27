"""The hand proof's edge a = p, 1 < p <= 4/3, and the strip 1 <= a <= p, 1 < p <= 6/5: every closing number (Dec 27, 2026).

Notation as in corner_floor.py: d = p - 1, c = sin(pi d/2), alpha = (c/d)(1 - d/2) (called a in those scripts), kappa = p^2/2 + d/(2 pi).
FC1  the margin Phi, read against A = t^(2/3) with B = (1 + t^2)^(1/3), bends one way at d = 1/3 (paper; the two bends printed).
FC2  one touching line at A = 1.34 stays above 0 for every A >= 0, so Phi > 0 for every t (paper; its two ends printed).
FC3  the proof's other steps at p = 1.2, 1.3 and 4/3: fact (i), the averaging, Step 5 (arc) and Step 6 (deep, as a log).
FC4  the strip's hand bound on dM_a/da (base, near, far, total) and where the total first turns positive (kept miss).
FC5  sampled checks: H/(d^2 sin^2 beta sec^d beta) - Phi and the fall of Phi in d on a grid; the size bounds of Step 5 at
     points on rays; M on a grid; the first four zeros of F at p = 4/3 (all above the line).
Paper steps are on the page; the numbers are 25-digit floating point, not interval arithmetic. mpmath, under a minute; run by hand.
"""
import mpmath as mp

import corner_floor as cf

mp.mp.dps = 25
pi, third = mp.pi, mp.mpf(1)/3

def cons(d): return mp.sin(pi*d/2), (mp.sin(pi*d/2)/d)*(1 - d/2), (1 + d)**2/2 + d/(2*pi)

def mom(p, k, r=pi): return mp.gamma(p + k)/(mp.gamma(p)*r**k)      # E[T^k], T ~ Gamma(p, rate r)

d = third; c, alpha, kap = cons(d); C = (1 - d*d*kap*pi**2/4)/6
B = lambda A: (1 + A**3)**third
Phi = lambda A: alpha*A*A/mp.sqrt(B(A)) + (1 - A)/(2*d) + C - kap*B(A)
slope = lambda A: alpha*(2*A*B(A)**-0.5 - A**4*B(A)**-3.5/2) - 1/(2*d) - kap*A*A/B(A)**2

def edge(p):
    """Every step of the a = p proof other than (ii), at p; each entry says what it needs."""
    p = mp.mpf(p); d = p - 1; c, _, _ = cons(d); q = 2*d*p; assert q <= 1
    lo = -(p*mp.log(mp.cos(pi/4)) + mp.log(mp.cos(3*pi*d/8))); L = (1 + mp.sqrt(2))*p; m = lambda k: mom(p, k)
    near = d*mp.sqrt(L*L*(m(2) + q*m(3)) + 2*L*lo*(m(1) + q*m(2)) + lo*lo*(1 + q*m(1)))
    far = d*mp.sqrt(m(2*p) + 2*d*m(3*p))
    n, phi = mp.exp(-d*lo)*mp.cos(3*pi*d*p/8), mp.cos(pi*d/2); r = pi*mp.sqrt(2)
    return dict(i=(1 - d*d/pi)*(1 - d*d*p*p*pi**2/8) - d*p*p, averaging=p*pi/2*mom(p, p),
                near=near, far=far, n=n, phi=phi, arc=mp.sqrt(p)/pi*(near/n + far/phi),
                deep=mp.log(mp.cos(d*p*pi/2)*mp.cos(d*pi/2)**d*(pi/r)**(d*p)) + r/mp.sqrt(2) - mp.log(1 + d*mom(p, p, r)))

def strip(p):
    """Hand bound on dM_a/da for 1 <= a <= p (strip_monotone.py, SM2) with the same sharper size bound."""
    p = mp.mpf(p); d = e = p - 1; m = lambda k: mom(p, k); g = d*(1 + e); s2 = mp.sqrt(2)
    c0 = -(d*mp.log(mp.cos(pi/4)) + mp.log(mp.cos(3*pi*d/8))); k1 = d*s2 + e*d*(1 + s2); k0 = e*c0
    V = k1**2*(m(2) + 2*g*m(3)) + 2*k1*k0*(m(1) + 2*g*m(2)) + k0**2*(1 + 2*g*m(1))
    q = d*(1 + s2)*(m(1) + g*m(2)) + c0*(1 + g*m(1))
    near = (mp.sqrt(pi**2/6*V) + q)/(mp.exp(d*mp.log(mp.cos(pi/4)) - k0)*mp.cos(3*pi*d*(1 + e)/8))
    base = mp.log(p) + mp.digamma(p) - mp.log(pi); far = e*(m(2*p) + e*m(3*p))/mp.cos(e*pi/2)
    return base, near, far

def phi_t(t, d):
    """The one formula Phi(t) for any d <= 1/3 (its piece in (1 - t^(2d))/(2d) falls as d grows, like the rest)."""
    c, alpha, kap = cons(d)
    return alpha*t*(t*t/(1 + t*t))**(d/2) + (1 - t**(2*d))/(2*d) + (1 - d*d*kap*pi**2/4)/6 - kap*(1 + t*t)**third


def M(p, r, eta):
    d = p - 1; e = mp.exp(1j*eta)
    av = lambda w: r**p/mp.gamma(p)*mp.quad(lambda x: x**(p - 1)*cf.W_ray(w, x*e, p)*mp.exp(-r*x), [0, 1/r, 5/r, 2, 10, mp.inf])
    return d*mp.log(p) + mp.log(abs(av('N'))) - mp.log(abs(av('F'))) + r*mp.sin(eta)


if __name__ == "__main__":
    f = lambda x: mp.nstr(x, 5)
    print("FC1  upward bend at least 5 alpha/7 = %s, downward bend at most %s (at y = 2/9)" % (f(5*alpha/7), f(2*kap*(mp.mpf(2)/9)**third*(mp.mpf(7)/9)**(mp.mpf(7)/6))))
    A0 = mp.mpf('1.34')
    print("FC2  touching line at A = 1.34: height %s, slope %s, height at A = 0: %s" % (f(Phi(A0)), f(slope(A0)), f(Phi(A0) - A0*slope(A0))))
    print("     slope formula against numerical differentiation: %s" % ("same" if abs(slope(A0) - mp.diff(Phi, A0)) < 1e-15 else "DIFFERENT"))
    print("FC3  needs: i >= 0, averaging < 1, arc < %s, deep > 0" % f(2*mp.sqrt(2)/pi))
    for p in ('1.2', '1.3', 1 + third): print("     p %s  " % f(mp.mpf(p)) + "  ".join("%s %s" % (k, f(v)) for k, v in edge(p).items()))
    print("FC4  dM_a/da, base + near + far = total (needs < 0)")
    for p in ('1.1', '1.15', '1.2', '1.25'): print("     p %s  " % p + "  ".join(f(x) for x in strip(p)) + "  total " + f(sum(strip(p))))
    print("     the total first turns positive at p = %s" % f(mp.findroot(lambda q: sum(strip(q)), (1.2, 1.26), solver='bisect')))
    T = [mp.mpf(10)**(mp.mpf(e)/20) for e in range(-80, 121)]; last = None; gap = fall = mp.inf
    for d_ in ('0.02', '0.1', '0.2', '0.3', third):
        e = mp.mpf(d_); row = [phi_t(t, e) for t in T]
        gap = min([gap] + [cf.H_exact(t, 1 + e)/(e*e*t*t/(1 + t*t)*mp.sqrt(1 + t*t)**e) - v for t, v in zip(T, row)])
        if last: fall = min([fall] + [u - v for u, v in zip(last, row)])
        last = row
    print("FC5  smallest H/(...) - Phi: %s; smallest fall of Phi between values of d: %s; smallest Phi at d = 1/3: %s" % (f(gap), f(fall), f(min(last))))
    bad = n = 0
    for e in (mp.mpf('0.05'), mp.mpf('0.2'), third):
        p = 1 + e; lo = -(p*mp.log(mp.cos(pi/4)) + mp.log(mp.cos(3*pi*e/8))); L = (1 + mp.sqrt(2))*p; one = 1 + mp.mpf(10)**-12
        for eta in (0, mp.mpf('0.3'), mp.mpf('0.6'), pi/4):
            for t in T[::3]:
                N, F = (cf.W_ray(w, t*mp.exp(1j*eta), p) for w in 'NF'); n += 1
                bad += (abs(N - 1) > e*(L*t + lo)*(1 + t)**(e*p)*one or abs(F - 1) > e*t**p*(1 + t**p)**e*one or abs(N)*one < mp.exp(-e*lo))
    print("     size bounds of Step 5 at %d points on rays: %d failures" % (n, bad))
    print("     smallest M on the grid: %s" % f(min(M(1 + e, r, eta) for e in (mp.mpf('0.2'), mp.mpf('0.27'), third) for r in (pi, 4, 6, 9, 20, 60) for eta in (0, 0.05, 0.4, 0.75))))
    P = 1 + third; F = lambda s: P*P*mp.quad(lambda x: x**(P - 1)*(1 - x**P)**(P - 1)*mp.exp(1j*s*x), [0, .25, .5, .75, .95, 1])
    print("     zeros of F at p = 4/3: " + "  ".join(mp.nstr(mp.findroot(F, mp.mpc(g, 0.09)), 6) for g in (7.2, 13.6, 19.9, 26.2)))
