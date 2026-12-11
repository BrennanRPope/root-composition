"""The corner of the Kummer strip, p -> 1 with a = p (Dec 11, 2026): the two-end bound has an exact limit.

Set-up as in kummer_hand.py: E = F - gM = g m (K^(a-1) - 1), and on w = iy
    S = (|E0| + |E1|) / (g (|M1| - |M0|)),   where X0, X1 are the pieces of X from the 0 end and the 1 end.
The plain leash |E| < g|M| holds wherever S < 1. Near p = 1 both sides of S shrink like eps = A - a = (p - 1)^2/2:
  numerator:   (a - 1) log K -> (p - 1)^2 f(v),  f(v) = v coth v - 1,  v = (1/2) ln t   (K at p = 1 + delta is 1 + delta f + ...)
  denominator: |M1| - |M0| = Phi(a, A) - Phi(A, a) is antisymmetric in (a, A), so it is (A - a) times
               (ln y + gamma + G(y))/y + ...,   G(y) = int_0^inf tau e^(-y tau)/(1 + tau^2) d tau.
So S tends to one function of y alone:
  S1(y) = 2 y (|int f e^(-y tau)|_(0 end) + |int f e^(-y tau)|_(1 end)) / (ln y + gamma + G(y)).

KC1  S1(y) < 1 for every y on a grid from 1 to 1e9 (also with |f| taken inside the integrals), and S1 -> 1 from below,
    matching the large-y form sqrt((L - 2 + gamma)^2 + pi^2/4)/(L + gamma), L = ln y.
KC2  the exact S at p = 1.05, 1.01, 1.002 (a = p) approaches S1(y); the gap shrinks with p - 1.
KC3  the denominator: D = y (|M1| - |M0|) / ((A - a)(ln y + gamma + G(y))) -> 1 as p -> 1, the gap shrinking
    in step with p - 1 (at y = 100 the gap over p - 1 stays near 5: the next correction carries (p - 1) ln y).

Floating point (trapezoid in ln tau, 20000 nodes), mpmath for G. About a minute; run by hand.
"""
import numpy as np, mpmath as mp

EG = float(mp.euler)
YS = [1, 1.5, 2, 3, 4, 6, 10, 30, 100, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9]


def grid(y, N=20000):
    u = np.linspace(np.log(1e-14/y), np.log(120/y), N); t = np.exp(u); du = u[1] - u[0]
    w = t*du; w[0] *= .5; w[-1] *= .5
    return t, w*np.exp(-y*t)


def f1(z): return z/np.tanh(z) - 1


def G(y): return float(mp.quad(lambda t: t*mp.e**(-y*t)/(1 + t*t), [0, 1/y, 1, mp.inf]))


def S1(y, inside=False):
    t, w = grid(y)
    a0 = f1(0.5*(np.log(t) + 1j*np.pi/2)); a1 = f1(0.5*np.log(1 + 1j*t))
    I0, I1 = (np.sum(w*abs(a0)), np.sum(w*abs(a1))) if inside else (abs(np.sum(w*a0)), abs(np.sum(w*a1)))
    return 2*y*(I0 + I1)/(np.log(y) + EG + G(y))


def large_y(y):
    L = np.log(y); return np.sqrt((L - 2 + EG)**2 + np.pi**2/4)/(L + EG)


def _ul(z): return np.log(np.abs(z)) + 1j*np.unwrap(np.angle(z))


def exact(p, y):
    """exact two-end S and |M1| - |M0| at a = p (same end pieces as kummer_hand.ends, integrals taken whole)."""
    a = p; A = 1 + (p - 1)*(a + 1)/2; g = p**(a - 1)
    tau, w = grid(y); t0 = 1j*tau; t1 = 1 + 1j*tau
    lm0 = (A - 1)*(np.log(tau) + 1j*np.pi/2) + (a - 1)*np.log(1 - 1j*tau)
    lm1 = (A - 1)*np.log(1 + 1j*tau) + (a - 1)*(np.log(tau) - 1j*np.pi/2)
    lK0 = _ul(1 - t0**p) - np.log(p) - (p - 1)/2*(np.log(tau) + 1j*np.pi/2) - np.log(1 - t0)
    ph = np.unwrap(np.angle(1 - t1**p)); ph = ph - (ph[0] + np.pi/2)
    lK1 = np.log(np.abs(1 - t1**p)) + 1j*ph - np.log(p) - (p - 1)/2*np.log(1 + 1j*tau) - (np.log(tau) - 1j*np.pi/2)
    E0 = abs(np.sum(w*np.exp(lm0)*np.expm1((a - 1)*lK0))); E1 = abs(np.sum(w*np.exp(lm1)*np.expm1((a - 1)*lK1)))
    dM = abs(np.sum(w*np.exp(lm1))) - abs(np.sum(w*np.exp(lm0)))
    return (E0 + E1)/dM, dM*y/((A - a)*(np.log(y) + EG + G(y)))


if __name__ == "__main__":
    ok = []
    print("KC1  corner limit S1(y) (needs < 1), with |f| inside, and the large-y form")
    s1 = {}
    worst = 0
    for y in YS:
        s, si = S1(y), S1(y, True); s1[y] = s; worst = max(worst, s, si)
        print(f"      y = {y:<8g} S1 {s:.4f}   inside {si:.4f}   large-y form {large_y(y):.4f}")
    tail = max(abs(s1[y] - large_y(y)) for y in YS if y >= 1e3)
    print(f"      largest S1 = {worst:.4f}; S1 against the large-y form from y = 1e3: within {tail:.1e}")
    ok.append(worst < 1 and tail < 1e-3 and s1[1e9] > s1[1e6] > s1[1e3])
    print("KC2  exact S at a = p against S1(y);  KC3  denominator ratio (needs -> 1)")
    gaps = {}
    for p in (1.05, 1.01, 1.002):
        line = f"      p = {p:<6}"; gaps[p] = 0
        for y in (2, 10, 100, 1e4):
            s, d = exact(p, y); gaps[p] = max(gaps[p], abs(s - s1[y]))
            line += f"  y={y:g}: S {s:.4f} D {d:.4f}"
        print(line + f"   largest |S - S1| = {gaps[p]:.4f}")
    ok.append(gaps[1.002] < gaps[1.01] < gaps[1.05] and gaps[1.002] < 0.01)
    r = [(1 - exact(p, 100)[1])/(p - 1) for p in (1.05, 1.01, 1.002)]
    print("      KC3 at y = 100: (1 - D)/(p - 1) = " + ", ".join(f"{x:.2f}" for x in r))
    ok.append(all(0 < x < 6 for x in r))
    print("KC4  far out at fixed p: exact S (needs < 1/g, rising toward it)")
    c4 = True
    for p in (1.01, 1.05, 1.2):
        ss = [exact(p, y)[0] for y in (1e4, 1e12, 1e40, 1e80)]; cap = p**(1 - p)
        c4 &= all(x < cap for x in ss) and ss == sorted(ss) and cap - ss[-1] < 0.02
        print(f"      p = {p:<5} " + "  ".join(f"{x:.4f}" for x in ss) + f"   1/g = {cap:.4f}")
    ok.append(c4)
    print(f"{sum(ok)} of {len(ok)} pass")
