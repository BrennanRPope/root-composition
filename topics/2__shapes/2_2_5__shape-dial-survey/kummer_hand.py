"""Toward a hand proof of the plain Kummer leash below p = 4 (Dec 11, 2026).

The plain leash: |F - g M| < g |M| on the imaginary axis w = iy, with
c(t) = t^(p-1) (1 - t^p)^(a-1), m(t) = t^(A-1) (1 - t)^(a-1), A = 1 + (p-1)(a+1)/2, g = p^(a-1),
F = int_0^1 c e^(wt) dt, M = int_0^1 m e^(wt) dt, for 1 < p < 4 and p - 1 < a <= p.

H1  one even function: c = g m K^(a-1), K(t) = sinh(p v)/(p sinh v), v = (1/2) ln t; K(t) = K(1/t), K >= 1 on (0, 1].
H2  the 1 end: K(1 + s) = 1 + (p^2 - 1) s^2/24 + ..., so the first-order term cancels (that is the slope matching).
H3  far bound with every end piece taken pointwise: |F - gM| <= int |E(i tau)| e^(-y tau) + int |E(1 + i tau)| e^(-y tau),
    |M| >= |M1| - int |m(i tau)| e^(-y tau), where E = g m (K^(a-1) - 1); where it starts to hold, a = p and a = p - 1/2.
H4  near bound: exact Beta moments, cosine cut after J + 1 terms (as kummer_window.py W1), reach at a = p for J = 4, 6, 8.
H5  the overlap: the near reach at J = 8 passes the far start for every p sampled.
H6  a miss kept: the second-order lower bound for the 1 end of M starts too late (it loses where |M1| - |M0| is small).

Floating point for H3 and H6 (trapezoid rule in ln tau on each ray), mpmath at 60 digits for H4. A few minutes; run by hand.
Writes kummer_hand_data.csv for figures_kummer_hand.py.
"""
import numpy as np, mpmath as mp
from scipy.special import gamma

PS = [1.05, 1.5, 2.0, 2.5, 3.0, 3.5, 3.9, 3.99]


def A_of(p, a): return 1 + (p - 1)*(a + 1)/2


def K_real(t, p):
    v = np.log(t)/2
    return np.sinh(p*v)/(p*np.sinh(v))


# ---------- H1, H2
def h1():
    worst = 0; sym = 0; low = np.inf
    for p, a in [(1.05, 1.05), (1.5, 1.2), (2.2, 2.2), (3.7, 3.1), (3.99, 3.99)]:
        A = A_of(p, a); g = p**(a - 1)
        t = np.linspace(0.001, 0.999, 400)
        c = t**(p - 1)*(1 - t**p)**(a - 1); m = t**(A - 1)*(1 - t)**(a - 1)
        worst = max(worst, np.max(np.abs(c/(g*m*K_real(t, p)**(a - 1)) - 1)))
        sym = max(sym, np.max(np.abs(K_real(t, p)/K_real(1/t, p) - 1)))
        low = min(low, np.min(K_real(t, p)))
    print(f"H1  c = g m K^(a-1): worst relative error {worst:.1e}; K(t)/K(1/t) - 1 at most {sym:.1e}; "
          f"smallest K on (0,1) {low:.6f} (>= 1)")
    return worst < 1e-12 and sym < 1e-12 and low >= 1


def h2():
    rows = []
    for p in (1.5, 2.5, 3.5):
        for s in (1e-2j, 1e-3j):
            u = np.log(1 + s)/2
            K = np.sinh(p*u)/(p*np.sinh(u))
            rows.append(abs((K - 1)/((p*p - 1)*s*s/24) - 1))
    print(f"H2  (K(1+s) - 1)/((p^2-1) s^2/24) - 1 at s = 0.01i, 0.001i: at most {max(rows):.1e}")
    return max(rows) < 2e-2


# ---------- H3, H6: the two rays
def _ul(z): return np.log(np.abs(z)) + 1j*np.unwrap(np.angle(z))


def _grid(y, N=6000):
    u = np.linspace(np.log(1e-12/y), np.log(90/y), N); t = np.exp(u); du = u[1] - u[0]
    w = t*du; w[0] *= .5; w[-1] *= .5
    return t, w*np.exp(-y*t)


def ends(p, a, y):
    A = A_of(p, a); g = p**(a - 1)
    tau, w = _grid(y); t0 = 1j*tau; t1 = 1 + 1j*tau
    lm0 = (A - 1)*(np.log(tau) + 1j*np.pi/2) + (a - 1)*np.log(1 - 1j*tau)
    lm1 = (A - 1)*np.log(1 + 1j*tau) + (a - 1)*(np.log(tau) - 1j*np.pi/2)
    lK0 = _ul(1 - t0**p) - np.log(p) - (p - 1)/2*(np.log(tau) + 1j*np.pi/2) - np.log(1 - t0)
    ph = np.unwrap(np.angle(1 - t1**p)); ph = ph - (ph[0] + np.pi/2)
    lK1 = np.log(np.abs(1 - t1**p)) + 1j*ph - np.log(p) - (p - 1)/2*np.log(1 + 1j*tau) - (np.log(tau) - 1j*np.pi/2)
    E0 = g*np.exp(lm0)*(np.exp((a - 1)*lK0) - 1); E1 = g*np.exp(lm1)*(np.exp((a - 1)*lK1) - 1)
    M1 = abs(np.sum(w*np.exp(lm1)))
    R2 = np.sum(w*tau**(a - 1)*np.abs((1 + 1j*tau)**(A - 1) - 1 - 1j*(A - 1)*tau))
    M1low = gamma(a)*y**(-a)*np.sqrt(1 + ((A - 1)*a/y)**2) - R2
    return np.sum(w*abs(E0)), np.sum(w*abs(E1)), np.sum(w*np.exp(lm0.real)), M1, M1low, g


YS = np.concatenate([np.linspace(0.25, 30, 120), np.geomspace(30, 1e4, 30)])


def far_start(p, a, second=False):
    last = 0.0
    for y in YS:
        U0, U1, M0, M1, M1low, g = ends(p, a, y)
        den = g*((M1low if second else M1) - M0)
        if not (den > 0 and (U0 + U1)/den < 1): last = y
    return last


# ---------- H4: near bound (exact moments)
mp.mp.dps = 60


def _mom(f, K):
    raw = [f(k) for k in range(K + 1)]
    return [mp.fsum(mp.binomial(k, i)*raw[i]*(-mp.mpf(1)/2)**(k - i) for i in range(k + 1)) for k in range(K + 1)]


def _D(mu, J):
    return [mp.fsum(mp.binomial(2*j, i)*(-1)**i*mu[i]*mu[2*j - i] for i in range(2*j + 1)) for j in range(J + 1)]


def near_reach(p, a, J, ymax=16, step=0.05):
    p = mp.mpf(p); a = mp.mpf(a); A = A_of(p, a); g = p**(a - 1)
    muc = _mom(lambda k: mp.beta(1 + mp.mpf(k)/p, a)/p, 2*J + 2)
    mum = _mom(lambda k: mp.beta(A + k, a), 2*J + 2)
    DE = _D([muc[k] - g*mum[k] for k in range(len(muc))], J); DM = _D(mum, J + 1)
    env = lambda Dl, y, n: mp.fsum((-1)**j*mp.mpf(y)**(2*j)*Dl[j]/mp.factorial(2*j) for j in range(n + 1))
    y = 0.0
    while y <= ymax:
        Up = env(DE, y, J); Lo = env(DM, y, J + 1)
        if Lo <= 0 or Up >= g**2*Lo: return y
        y += step
    return ymax


if __name__ == "__main__":
    ok = [h1(), h2()]
    rows = []
    print("H3  far bound, every end piece pointwise: holds from Im w = (a = p | a = p - 1/2)")
    for p in PS:
        fp = far_start(p, p); fh = far_start(p, p - 0.5) if p - 0.5 > 0.05 else 0.0
        print(f"      p = {p:<5} {fp:6.2f} | {fh:6.2f}", flush=True)
        rows.append([p, fp])
    print("H4  near bound, a = p: reaches Im w = (J = 4, 6, 8)")
    for r in rows:
        nr = [near_reach(r[0], r[0], J) for J in (4, 6, 8)]
        r += nr
        print(f"      p = {r[0]:<5} {nr[0]:6.2f} {nr[1]:6.2f} {nr[2]:6.2f}", flush=True)
    gap = min(r[4] - r[1] for r in rows)
    print(f"H5  overlap at J = 8: smallest margin (near reach - far start) = {gap:.2f} (needs > 0)")
    ok.append(gap > 0)
    print("H6  a miss kept: second-order lower bound for the 1 end of M instead of its exact size, a = p:")
    for p in (1.05, 2.0, 3.99):
        f2 = far_start(p, p, second=True)
        print(f"      p = {p:<5} far start {f2:6.2f}" + ("  (past the J = 8 reach)" if f2 > [r for r in rows if r[0] == p][0][4] else ""))
    with open("kummer_hand_data.csv", "w") as f:
        f.write("p,far_start,near_J4,near_J6,near_J8\n")
        for r in rows: f.write(",".join(f"{x:.4g}" for x in r) + "\n")
    print(f"{sum(ok)} of {len(ok)} pass")
