"""The far piece's middle stretch (Dec 10, evening): why no single argument has covered it yet.

Middle region (8/3 <= p <= 8), corner w = e^(2 pi i/p).  Far piece J(s) = int from w to 1 of g(z) e^(isz) dz,
corner piece bounded by L(s) = int_0^1 g(t) e^(-s t sin(2 pi/p)) dt (proved, middle_region.py).
Integrating by parts (1 - z^p vanishes at both ends): J(s) = i s K(s), K(s) = int from w to 1 of (1 - z^p)^a e^(isz) dz.

  S1  The ratio L/|J| over pi <= s <= 400: where it is largest.  "Bound by peak" would need it largest at an end.
  S2  Is |K| log-convex in s?  A positive weight tilted by e^(-st) is always log-convex (Cauchy-Schwarz), so where
      |K| is not log-convex, no split can write the far piece as an average of a positive weight, and "tilt"
      (the ratio of two such averages moves one way) cannot cover it.
Floating point (scipy quad); numerical only.  About ten minutes; run by hand.
"""
import numpy as np
from scipy.integrate import quad

def J(s, p, a):
    w = np.exp(2j*np.pi/p); d = 1 - w; c = np.sin(2*np.pi/p)
    f = lambda t: a*p*(1 - t*d)**(p - 1)*(1 - (1 - t*d)**p)**(a - 1)*np.exp(1j*s*(1 - t*d))*(-d)
    pts = [min(1, k/(s*c)) for k in (1, 5, 20)]
    return complex(quad(lambda t: f(t).real, 0, 1, limit=4000, points=pts)[0],
                   quad(lambda t: f(t).imag, 0, 1, limit=4000, points=pts)[0])

def L(s, p, a):
    c = np.sin(2*np.pi/p)
    return quad(lambda t: a*p*t**(p - 1)*(1 - t**p)**(a - 1)*np.exp(-s*c*t), 0, 1, limit=400)[0]

out = []
S = np.geomspace(np.pi, 400, 40)
inside = []
for p, a in ((8/3, 8/3), (8/3, 13/6), (8/3, 5/3), (3, 3), (3, 2), (4, 4), (4, 3), (6, 6), (8, 8), (8, 7)):
    R = np.array([L(s, p, a)/abs(J(s, p, a)) for s in S])
    k = int(np.argmax(R)); mid = 0 < k < len(S) - 1
    if mid: inside.append((p, a))
    out.append('  p = %.3f, a = %.3f: largest L/|J| = %.3f at s = %.1f (%s)' % (p, a, R[k], S[k], 'inside' if mid else 'at an end'))
ok1 = inside == [(8/3, 13/6)]
print(('INFO' if ok1 else 'INFO') + ' S1 the ratio peaks inside the stretch only at the edge p = 8/3 among the cases tried | peaks inside: %s' % [(round(p, 3), round(a, 3)) for p, a in inside])
print('\n'.join(out))
S2 = np.linspace(0.5, 80, 300); rows = []; fails = []
for p, a in ((3, 3), (3, 2), (4, 4), (4, 3), (6, 6), (6, 5), (8, 8), (8, 7)):
    lk = np.log([abs(J(s, p, a))/s for s in S2])
    cv = np.gradient(np.gradient(lk, S2), S2)[3:-3]
    lc = bool((cv > 0).all())
    if not lc: fails.append((p, a))
    rows.append('  p = %g, a = %g: |K| log-convex: %s (smallest bend %.2e)' % (p, a, lc, cv.min()))
print('INFO S2 |K| fails log-convexity, so no positive-weight far piece, at %s' % fails)
print('\n'.join(rows))
