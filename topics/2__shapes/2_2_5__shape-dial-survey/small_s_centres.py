"""Lee-Yang, Dec 10: looking for a centre that works at small s (Brennan: "Keep going").

The slope transform F_g(s) = int_0^1 g(x) e^{isx} dx, g = a p x^(p-1) (1 - x^p)^(a-1), has no zeros on or below the
real line exactly when the Lee-Yang rule holds (the Hermite-Biehler form, section "N3"). A "centre" is a zero-free
function C with |F/C - 1| < 1 on the real line; Phragmen-Lindelof then keeps F zero-free below the line too.

C1  first half-turn, PROVED by hand: for 0 < s <= pi, Im F_g(s) = E[sin(sX)] > 0 with X = U^(1/p) in (0,1), since
    0 < sX < pi. So F_g has no zero before the first half-turn, for every p and a. (Checked numerically here only as a
    sanity check.)
C2  the two-end centre (Brennan's dot test, D = B0/B1 from ends_split.py), largest |D| for pi <= s <= 12. The split
    is exact only for p < 4; past p = 4 the straight paths cross branch cuts, so the p = 4.5 number is not a real test.
C3  the Gamma centre m(s) = Gamma(a)Gamma(1+is)/Gamma(1+a+is) (the p = infinity shape), in the rescaled form
    Phi(s) = (1/a) e^{-isp} F_g(sp); largest |Phi/m - 1| for 0 < s <= 12.
C4  the corrected Gamma centre m(s) e^{Z}, Z = i s g(u*), g(u) = p(e^{-u/p} - 1 + u/p), u* = log(1 + (a-1)/(1+is))
    (section "Toward a hand proof: one ray"), largest |Phi/(m e^Z) - 1| for 0 < s <= 20.
Result: every p tested from 1.2 to 4.5 has a centre that works (C2 at small p, C4 from about p = 2.5 up), but no single
centre works for all of them. Floating point (mpmath quadrature); numerical only, apart from C1.
"""
import mpmath as mp, numpy as np
from scipy.integrate import quad
mp.mp.dps = 15

def g(z, p, a): return a*p*mp.exp((p - 1)*mp.log(z))*mp.exp((a - 1)*mp.log(1 - mp.exp(p*mp.log(z))))
def lap(f, s): return mp.quad(lambda y: f(y)*mp.exp(-s*y), [0, 0.5/s, 2/s, 8/s, mp.inf])
def imFg(s, p, a): return quad(lambda x: a*p*x**(p - 1)*(1 - x**p)**(a - 1), 0, 1, weight='sin', wvar=s, limit=400)[0]
def phihat(p, a, s):
    f = lambda u: mp.e**(-u)*(-mp.expm1(-u))**(a - 1)*mp.e**(-1j*s*p*(-mp.expm1(-u/p)))
    return mp.quad(f, [0, 0.5, 2, 6, 15, 40])
def mhat(a, s): return mp.gamma(a)*mp.gamma(1 + 1j*s)/mp.gamma(1 + a + 1j*s)
def corr(p, a, s):
    us = mp.log(1 + (a - 1)/(1 + 1j*s)); return mhat(a, s)*mp.e**(1j*s*p*(mp.e**(-us/p) - 1 + us/p))

P = [1.2, 1.5, 2, 2.5, 2.7, 3, 3.3, 3.6, 3.9, 4.5]
out = []; rows = []; c1 = True; covered = True; single = []
for p in P:
    a = p
    c1 &= min(imFg(s, p, a) for s in np.linspace(0.05, np.pi, 40)) > 0
    d2 = max(float(abs(lap(lambda y: g(1j*y, p, a), s)/lap(lambda y: g(1 + 1j*y, p, a), s))) for s in np.linspace(np.pi, 12, 90))
    d3 = max(float(abs(phihat(p, a, s)/mhat(a, s) - 1)) for s in np.arange(0.2, 12.01, 0.2))
    d4 = max(float(abs(phihat(p, a, s)/corr(p, a, s) - 1)) for s in np.arange(0.2, 20.01, 0.2))
    rows.append(f"  p = {p:<4} a = p | two-end {d2:5.3f} | Gamma {d3:5.3f} | corrected Gamma {d4:5.3f}")
    covered &= min(d2, d4) < 1
    single.append((d2 < 1, d3 < 1, d4 < 1))
out.append(f"{'PASS' if c1 else 'FAIL'} C1 first half-turn: Im F_g > 0 for 0 < s <= pi at every p tested (proved by hand; sanity check)")
out.append(f"{'PASS' if covered else 'FAIL'} C2-C4 every p tested has a centre inside the circle (two-end or corrected Gamma)")
out.append("INFO largest |ratio - 1| per centre (under 1 = inside; two-end measured for pi <= s <= 12):")
out += rows
alone = [n for n, k in zip(["two-end", "Gamma", "corrected Gamma"], range(3)) if all(t[k] for t in single)]
out.append(f"INFO miss kept: centres that work alone for every p tested: {alone if alone else 'none'}")
npass = sum(l.startswith('PASS') for l in out); nfail = sum(l.startswith('FAIL') for l in out)
out.append(f"{npass} of {npass + nfail} pass")
print("\n".join(out))
