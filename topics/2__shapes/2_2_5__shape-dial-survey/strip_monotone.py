"""The strip 1 <= a <= p for 1 < p <= 1.1: lowering a only helps (Dec 22, 2026; paper proof, checked here).

For weight (1 - x^p)^(a - 1) the corner's two-end identity (corner_floor.py, CF3/CF10) becomes, with w = r e^{-i eta},
delta = p - 1, epsilon = a - 1, a zero of F needs
  M_a(w) = epsilon ln p + ln(Gamma(a)/Gamma(p)) + (p - a) ln r + ln|n_a| - ln|phi_a| + r sin eta = 0,
  n_a = E[(1 + iy)^delta q(y)^epsilon] over T ~ Gamma(a, rate r), phi_a = E[w_F(y)^epsilon] over T ~ Gamma(p, rate r),
  y = T e^{i eta}, q(y) = ((1 + iy)^p - 1)/(ipy), w_F(y) = 1 - (iy)^p (powers continued along the ray).
SM1  identity: at a computed zero of F (p = 1.08, a = 1.04), M_a = 0 to 1e-20 (printed).
SM2  dM_a/da = ln p + psi(a) - ln r + d ln|n_a|/da - d ln|phi_a|/da. For r >= pi the first three are at most
     ln 1.1 + psi(1.1) - ln pi = -1.473. The other two, for 0 <= eta <= pi/4, are bounded by hand:
       d n_a/da = E[(ln rT - psi(a))(V - 1)] + E[ln q . V]  (the first mean is zero), Cauchy-Schwarz with
       Var ln(rT) = psi'(a) <= pi^2/6; |ln(1 + iy)| <= sqrt 2 t (the segment stays at distance >= cos eta from -1);
       |ln q| <= delta (1 + sqrt 2) t + c0; |n_a| >= 0.93; the far end as in CF10 with epsilon <= delta.
     Every bound grows with p, a and 1/r, so p = a = 1.1, r = pi is the worst case: near 0.286, far 0.119, total
     dM_a/da <= -1.068 < 0 (printed for several p: it closes up to about p = 1.18, fails at 1.2).
     So M_a(w) >= M_p(w) > 0 (the edge proof) for every 1 <= a <= p, eta <= pi/4, Re w >= pi.
SM3  eta >= pi/4: the edge proof's Step 6 goes through unchanged (|n_a| >= 0.72 (pi/r)^(2 delta) since epsilon <= delta;
     the constant terms epsilon ln p, ln(Gamma(a)/Gamma(p)) and (p - a) ln r are all >= 0 for 1 <= a <= p <= 1.1).
     Re w <= pi: Step 1 holds for any weight on (0, 1). The reduction (product formula) holds for any a.
SM4  numerical check: dM_a/da at sampled p <= 1.2, a in [1, p], r in [pi, 30], eta in [0, 1.2] (largest printed).
Result (paper, given the edge proof for 1 < p <= 6/5): G_a has only real zeros for every 1 <= a <= p, 1 < p <= 1.1.
mpmath; about a minute; run by hand.
"""
import mpmath as mp

mp.mp.dps = 20


def pieces(w, p, a):
    r = abs(w); e = mp.exp(-1j*mp.arg(w)); d = p - 1; ep = a - 1
    def V(t):
        y = t*e; A = 1j*y
        return mp.exp(d*mp.log(1 + A) + ep*mp.log(((1 + A)**p - 1)/(p*A)))
    def Wf(t):
        return mp.exp(ep*mp.log(1 - (1j*t*e)**p))
    pts = [0, 1/r, 5/r, 1, 10, mp.inf]
    n = r**a/mp.gamma(a)*mp.quad(lambda t: t**(a - 1)*V(t)*mp.exp(-r*t), pts)
    f = r**p/mp.gamma(p)*mp.quad(lambda t: t**(p - 1)*Wf(t)*mp.exp(-r*t), pts)
    return n, f


def M(w, p, a):
    n, f = pieces(w, p, a); r = abs(w)
    return (a - 1)*mp.log(p) + mp.loggamma(a) - mp.loggamma(p) + (p - a)*mp.log(r) + mp.log(abs(n)) - mp.log(abs(f)) + r*mp.sin(-mp.arg(w))


def hand_bound(p):
    p = mp.mpf(p); d = e = p - 1; r = mp.pi; a = p
    base = mp.log(p) + mp.digamma(p) - mp.log(r)
    mom = lambda q: mp.gamma(p + q)/(mp.gamma(p)*r**q)
    far = 2*mp.sqrt(mom(2*p))*2*e*mp.exp(e*mp.pi/2)*mp.sqrt(mom(2*p) + 2*e*mom(3*p))/mp.cos(e*mp.pi/2)
    c0 = -(d*mp.log(mp.cos(mp.pi/4)) + mp.log(mp.cos(3*mp.pi*d/8)))
    k1 = d*mp.sqrt(2) + e*d*(1 + mp.sqrt(2)); k0 = e*c0
    Mo = lambda c, k: (r/(r - c))**a*mp.gamma(a + k)/(mp.gamma(a)*(r - c)**k)
    V2 = mp.exp(2*k0)*(k1**2*Mo(2*k1, 2) + 2*k1*k0*Mo(2*k1, 1) + k0**2*Mo(2*k1, 0))
    lnq = mp.exp(k0)*(d*(1 + mp.sqrt(2))*Mo(k1, 1) + c0*Mo(k1, 0))
    nlo = mp.exp(-(-d*mp.log(mp.cos(mp.pi/4)) + k0))*mp.cos((d + e*d)*3*mp.pi/4)
    near = (mp.sqrt(mp.pi**2/6)*mp.sqrt(V2) + lnq)/nlo
    return base, near, far


if __name__ == "__main__":
    p, a = mp.mpf('1.08'), mp.mpf('1.04')
    F = lambda w: a*p*mp.quad(lambda x: x**(p - 1)*(1 - x**p)**(a - 1)*mp.exp(1j*w*x), [0, 0.5, 1])
    z = mp.findroot(F, mp.mpc(6.45, 0.1))
    print("SM1  zero %s: M_a = %.1e" % (mp.nstr(z, 8), abs(M(z, p, a))))
    print("SM2  hand bound on dM_a/da (base, near, far, total):")
    for q in ('1.05', '1.1', '1.15', '1.18', '1.2'):
        b, n, f = hand_bound(q); print("     p %s: %.3f  %.3f  %.3f  total %.3f" % (q, b, n, f, b + n + f))
    worst = -mp.inf
    for q in ('1.02', '1.1', '1.2'):
        P = mp.mpf(q)
        for fr in ('0.01', '0.5', '1'):
            A_ = 1 + mp.mpf(fr)*(P - 1)
            for r in (mp.pi, 5, 10, 30):
                for eta in (0, 0.4, 0.78, 1.2):
                    w = r*mp.exp(-1j*eta)
                    if mp.re(w) < mp.pi: continue
                    h = mp.mpf('1e-6'); worst = max(worst, (M(w, P, A_ + h) - M(w, P, A_ - h))/(2*h))
    print("SM4  largest dM_a/da on the grid: %.3f" % worst)
