"""Lee-Yang, Dec 10: the two ends of the rim, written exactly, and Brennan's dot test.

For 1 < p < 4 the integral over (0, 1) can be turned into two paths straight up the complex plane, one from the
corner x = 0 and one from the far end x = 1 (no branch point of (1 - z^p) lies between them when p < 4):

  int_0^1 g(x) e^{isx} dx = i*B0(s) - i*e^{is}*B1(s),
  B0(s) = int_0^inf g(iy) e^{-sy} dy   (the corner: the "push", no turning),
  B1(s) = int_0^inf g(1+iy) e^{-sy} dy (the far end: the "wave", times e^{is}).

g is the slope weight a p x^(p-1) (1 - x^p)^(a-1); s G(s) = Im of the left side. The same split with
h = (1 - x^p)^a in place of g rebuilds G itself. No logarithm of 0 is taken: z^p = exp(p log z) is used only for z != 0
on the paths, and the value at z = 0 is the true limit 0.

E1  the split rebuilds the integral (h and g), against direct quadrature
E2  the race: at p = 3, a = 4 the zero crossings of G stop near s* = (A/B)^(1/(a-p)) = 81
E3  peak test: at every peak of the wave in (0.5, 40], |Re(i A0)| / |A1| < 1 when a <= p
E4  Brennan's dot test: D(s) = B0/B1 (push divided by the wave's radius) stays inside the unit circle?
    Far out yes (limit p^(1-p) at a = p); at small s both pieces blow up and nearly cancel, D rides the rim, and at
    p = 3, a = 3 it pokes outside (about 1.18). Recorded as a miss: the split is the wrong centre at small s.
Floating point (mpmath quadrature, scipy QAWO); numerical only.
"""
import mpmath as mp, numpy as np
from math import gamma, sin, pi
from scipy.integrate import quad
mp.mp.dps = 20

def pw(z, p): return mp.exp(p*mp.log(z))
def h(z, p, a): return mp.exp(a*mp.log(1 - pw(z, p)))
def g(z, p, a): return a*p*pw(z, p - 1)*mp.exp((a - 1)*mp.log(1 - pw(z, p)))
def lap(f, s): return mp.quad(lambda y: f(y)*mp.exp(-s*y), [0, 0.5/s, 2/s, 8/s, mp.inf])
def G(s, p, a): return quad(lambda x: (1 - x**p)**a, 0, 1, weight='cos', wvar=s, limit=400)[0]
def Fg(s, p, a):
    w = lambda x: a*p*x**(p - 1)*(1 - x**p)**(a - 1)
    return complex(quad(w, 0, 1, weight='cos', wvar=s, limit=400)[0], quad(w, 0, 1, weight='sin', wvar=s, limit=400)[0])

out = []; ok = True
# E1
gap = 0.0
for p, a in [(3, 2), (1.5, 1.2), (2.5, 2.5)]:
    for s in [0.7, 3, 11]:
        Fh = 1j*lap(lambda y: h(1j*y, p, a), s) - 1j*mp.exp(1j*s)*lap(lambda y: h(1 + 1j*y, p, a), s)
        gap = max(gap, abs(float(mp.re(Fh)) - G(s, p, a))/abs(G(s, p, a)))
        F2 = 1j*lap(lambda y: g(1j*y, p, a), s) - 1j*mp.exp(1j*s)*lap(lambda y: g(1 + 1j*y, p, a), s)
        gap = max(gap, abs(complex(F2) - Fg(s, p, a))/abs(Fg(s, p, a)))
e1 = gap < 1e-7; ok &= e1
out.append(f"{'PASS' if e1 else 'FAIL'} E1 two-end split rebuilds the integral (h and g, 9 points each) | max relative gap {gap:.1e}")
# E2
p, a = 3, 4
S = np.arange(1, 200, 0.05); v = np.array([G(s, p, a) for s in S])
last = S[1:][np.sign(v[1:]) != np.sign(v[:-1])][-1]
A = p**a*gamma(a + 1); B = a*gamma(p + 1)*abs(sin(pi*p/2)); pred = (A/B)**(1/(a - p))
e2 = abs(last - pred) < 10; ok &= e2
out.append(f"{'PASS' if e2 else 'FAIL'} E2 race at p = 3, a = 4: crossings stop near the predicted s* | last crossing {last:.1f}, predicted {pred:.1f}")
# E3 and E4
rows3 = []; rows4 = []; worst3 = 0
for p, a in [(1.5, 1.5), (2.5, 2.5), (3, 3), (3, 1.5)]:
    S = np.linspace(0.5, 40, 400)
    a1 = [lap(lambda y: h(1 + 1j*y, p, a), s) for s in S]
    th = np.unwrap([float(s + mp.arg(-1j*x)) for s, x in zip(S, a1)])
    k = np.floor(th/pi - 0.5); idx = np.where(np.diff(k) != 0)[0]
    r = max(abs(float(mp.re(1j*lap(lambda y: h(1j*y, p, a), S[i]))))/float(abs(a1[i])) for i in idx)
    worst3 = max(worst3, r); rows3.append(f"p={p},a={a}: {r:.2f}")
for p, a in [(1.5, 1.5), (2.5, 2.5), (3, 3), (3.9, 3.9)]:
    S = np.concatenate([np.geomspace(0.02, 1, 12), np.linspace(1.1, 40, 60), [3000]])
    D = [float(abs(lap(lambda y: g(1j*y, p, a), s)/lap(lambda y: g(1 + 1j*y, p, a), s))) for s in S]
    rows4.append(f"p={p},a={a}: max {max(D):.3f}, at s=3000 {D[-1]:.3f} (p^(1-p) = {p**(1-p):.3f})")
e3 = worst3 < 1; ok &= e3
out.append(f"{'PASS' if e3 else 'FAIL'} E3 push under wave at every peak, s in (0.5, 40] | worst ratio per case: " + "; ".join(rows3))
out.append("INFO E4 dot test |B0/B1| (miss kept: above 1 at p = 3, a = 3 and p = 3.9; rides the rim as s -> 0) | " + "; ".join(rows4))
out.append(f"\n{sum(l.startswith('PASS') for l in out)} of {sum(l[:4] in ('PASS','FAIL') for l in out)} pass")
print("\n".join(out))
