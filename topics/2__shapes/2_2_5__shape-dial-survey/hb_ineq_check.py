"""N3, Hermite–Biehler route (Dec 9, 2026). Hermite–Biehler test: F(z) = int_0^1 g(x) e^{izx} dx, g = a p x^(p-1) (1-x^p)^(a-1) (minus the weight's slope).
z G(z) = (F(z) - F(-z)) / (2i). If |F(z)| < |F(-z)| for every Im z > 0, G has only real zeros.
Report min over a grid of (|F(-z)| - |F(z)|) / |F(-z)| in 0 < Im z <= Y."""
import numpy as np
from scipy.special import roots_jacobi
def nodes(p, a, n=600):
    t, w = roots_jacobi(n, a - 1, 0.0)          # weight (1-t)^(a-1) on [-1,1]
    x = (t + 1)/2; w = w*(0.5)**a               # (1-x)^(a-1) dx
    smooth = np.where(x < 1, ((1 - x**p)/np.where(x < 1, 1 - x, 1))**(a - 1), p**(a - 1))
    return x, w*a*p*x**(p - 1)*smooth
def F(xs, ws, z):
    return np.exp(1j*np.outer(z, xs)) @ ws
def test(p, a, X=80, Y=4.0):
    xs, ws = nodes(p, a)
    xr = np.linspace(-X, X, 1601); yr = np.concatenate([np.geomspace(1e-3, 0.1, 12), np.linspace(0.2, Y, 20)])
    worst = (np.inf, None)
    for y in yr:
        z = xr + 1j*y
        Fp, Fm = np.abs(F(xs, ws, z)), np.abs(F(xs, ws, -z))
        r = (Fm - Fp)/Fm; i = np.argmin(r)
        if r[i] < worst[0]: worst = (r[i], z[i])
    return worst
res = {}
for p, aa in [(1.5, [0.6, 1.0, 1.4, 1.5, 1.7, 2.0]), (3.0, [1.0, 2.0, 2.9, 3.0, 3.5, 5.0]), (4.0, [3.0, 5.0, 8.0])]:
    for a in aa:
        r, z = test(p, a); res[(p, a)] = r
        print(f"p={p} a={a}: min rel gap {r:+.3e} at z={z:.3f}", flush=True)
h1 = all(r > 0 for (p, a), r in res.items() if a <= p)
h2 = res[(1.5, 1.7)] < 0 and res[(3.0, 5.0)] < 0 and res[(4.0, 8.0)] < 0
print(f"H1 inequality holds at every a <= p tested: {'PASS' if h1 else 'FAIL'}")
print(f"H2 inequality fails above p (1.5/1.7, 3/5, even 4/8): {'PASS' if h2 else 'FAIL'}")
print(f"{int(h1) + int(h2)} of 2 pass")
# Pass marks: H1 holds (min gap > 0) at every a <= p tested; H2 fails somewhere at a = p + 0.2 (p = 1.5) and at
# a well above p (p = 3, a = 5; p = 4, a = 8). p = 3, a = 3.5 breaks only beyond the window (far crossover).
