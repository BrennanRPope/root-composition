"""N3 follow-up (Dec 11, 2026): the middle stretch of the axis closes for the Kummer leash, 1 < p < 4.

Same set-up as kummer_disc.py: c(t) = t^(p-1)(1 - t^p)^(a-1), m(t) = t^(A-1)(1 - t)^(a-1), A = 1 + (p - 1)(a + 1)/2,
F(w) = int_0^1 c e^(wt) dt, M(w) = int_0^1 m e^(wt) dt, g = p^(a-1). The plain leash is |F - g M| < g |M| on w = iy.
Write E = c - g m = m (h - g). Because h = c/m is monotone with h(1) = g (kummer_disc.py, D1), E has one sign.

W1 near the start: the averages decide. For a one-signed weight E, |E^(iy)|^2 = int int E(s)E(t) cos(y(s - t)),
   and E(s)E(t) >= 0, so any Taylor truncation of cos that ends on a + term is an upper bound, at every y; one that
   ends on a - term bounds |M^(iy)|^2 from below. Every coefficient is an exact sum of Beta functions (the moments
   int t^k c = B(1 + k/p, a)/p and int t^k m = B(A + k, a)). With 40 terms the bound holds out to y = 14 for every
   (p, a) tested.
W2 far out: the two ends decide. For 1 < p < 4 the contour moves onto the rays t = i tau and t = 1 + i tau (no root of
   1 - t^p lies between them), so F = i(F_0 - e^(iy) F_1) and the same for M; then |E_0| + |E_1| < g(|M_1| - |M_0|)
   is enough. It holds from y = 10.2 at worst (p -> 4, a = p) out to 10^4. Past that only the leading terms of the
   two ends are left, and they keep S below 1/g = p^(1-p) (a short computation, not checked here); that margin
   thins as p -> 1.
W3 the two overlap: W1 reaches 14 everywhere, W2 starts by 10.2, so the plain leash holds on the whole axis.
W1 is exact arithmetic (mpmath, 90 digits) checked on a grid of y; W2 is floating-point quadrature (Gauss-Laguerre
on the rays). Sampled (p, a). Not a proof; about fifteen minutes, run by hand."""
import numpy as np, mpmath as mp, contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import kummer_leash as K
mp.mp.dps = 90
J, Y1 = 40, 14.0

def _centred(raw):
    return [mp.fsum(mp.binomial(k, i)*raw[i]*(-mp.mpf(1)/2)**(k - i) for i in range(k + 1)) for k in range(len(raw))]
def _D(mu, n):
    return [mp.fsum(mp.binomial(2*j, i)*(-1)**i*mu[i]*mu[2*j - i] for i in range(2*j + 1)) for j in range(n + 1)]
def _env(Dl, y, n):
    y = mp.mpf(y); return mp.fsum((-1)**j*y**(2*j)*Dl[j]/mp.factorial(2*j) for j in range(n + 1))
def near(p, a, step=0.1):
    """W1: largest bound sqrt(U_E/(g^2 L_M)) on 0 <= y <= Y1, or the first y where the envelope stops working."""
    P, Aa = mp.mpf(p), mp.mpf(a); A = 1 + (P - 1)*(Aa + 1)/2; g = P**(Aa - 1); n = 2*J + 2
    mc = _centred([mp.beta(1 + mp.mpf(k)/P, Aa)/P for k in range(n + 1)])
    mm = _centred([mp.beta(A + k, Aa) for k in range(n + 1)])
    DE, DM = _D([x - g*y for x, y in zip(mc, mm)], J), _D(mm, J + 1)
    worst = 0.0
    for y in np.arange(0, Y1 + 1e-9, step):
        U, L = _env(DE, y, J), _env(DM, y, J + 1)
        if L <= 0 or U >= g**2*L: return float(y), worst
        worst = max(worst, float(mp.sqrt(max(U, 0)/(g**2*L))))
    return None, worst

L_, U_ = K._lap, K._ulog
def _pieces(p, a, y):
    A = K.A_formula(p, a)
    g1 = lambda tau: (p - 1)*np.log(1 + 1j*tau) + (a - 1)*U_(np.concatenate([[-1j*p*1e-12], 1 - (1 + 1j*tau)**p]))[1:]
    g0 = lambda tau: (p - 1)*(np.log(tau) + 1j*np.pi/2) + (a - 1)*U_(np.concatenate([[1.0 + 0j], 1 - (1j*tau)**p]))[1:]
    m1 = lambda tau: (A - 1)*np.log(1 + 1j*tau) + (a - 1)*(np.log(tau) - 1j*np.pi/2)
    m0 = lambda tau: (A - 1)*(np.log(tau) + 1j*np.pi/2) + (a - 1)*np.log(1 - 1j*tau)
    return L_(g0, y), L_(g1, y), L_(m0, y), L_(m1, y)
YS = np.concatenate([np.linspace(8, 40, 129), np.geomspace(40, 1e4, 80)])
def far(p, a):
    """W2: last y on the grid where the two-end bound S >= 1 (None if never), and S at y = 1e4."""
    g = p**(a - 1); S = []
    for y in YS:
        F0, F1, M0, M1 = _pieces(p, a, y); E0, E1 = F0 - g*M0, F1 - g*M1
        S.append((abs(E0) + abs(E1))/(g*(abs(M1) - abs(M0))) if abs(M1) > abs(M0) else np.inf)
    S = np.array(S); bad = YS[S >= 1]
    return (float(bad.max()) if len(bad) else None), float(S[-1])

w1 = w2 = w3 = True
print(f"W1 near: exact-moment envelope ({J} terms) on 0 <= y <= {Y1}; W2 far: two-end bound on 8 <= y <= 1e4")
for p in [1.05, 1.5, 2, 2.5, 3, 3.5, 3.8, 3.9, 3.95, 3.99]:
    for a in [p - 0.99, p - 0.5, p - 0.1, float(p)]:
        yfail, wn = near(p, a); yb, s_end = far(p, a)
        start = (yb if yb is not None else 8.0)
        ok1 = yfail is None; ok2 = start < Y1 - 1 and s_end < 1; ok3 = ok1 and ok2
        w1 &= ok1; w2 &= ok2; w3 &= ok3
        print(f"  p = {p:>4}, a = {a:4.2f}: near holds to {Y1 if ok1 else yfail} (largest {wn:.3f}); "
              f"far holds from {'<8' if yb is None else f'{yb:.1f}'} (S at 1e4 {s_end:.3f})", flush=True)
for name, ok in [("W1 the exact-moment envelope holds out to y = 14", w1),
                 ("W2 the two-end bound holds from y <= 13 out to 1e4", w2),
                 ("W3 the two overlap, so the plain leash holds on the whole axis (sampled p, a)", w3)]:
    print(f"{name}: {'PASS' if ok else 'FAIL'}")
print(f"{sum([w1, w2, w3])} of 3 pass")
