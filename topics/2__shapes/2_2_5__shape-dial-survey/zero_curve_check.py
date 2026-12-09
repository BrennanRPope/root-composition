"""N3, where the slope transform's zeros sit (Dec 9, 2026).
F(z) = int_0^1 g(x) e^{izx} dx with g = a p x^(p-1) (1-x^p)^(a-1). F has no zeros in the lower half-plane
exactly when the Hermite-Biehler inequality |F(z)| < |F(-z)| holds above (classical). The two ends of the
interval give F(z) ~ a Gamma(p+1) (-iz)^(-p) + p^a Gamma(a+1) e^{iz} (iz)^(-a), so large zeros follow
    Im z = (p - a) log|z| - log C,   C = a Gamma(p+1) / (p^a Gamma(a+1)),
and at a = p the line is Im z = (p - 1) log p >= 0. Find the zeros by Newton from that guess and compare."""
import numpy as np
from math import gamma, log, pi
from scipy.special import roots_jacobi
def nodes(p, a, n=1200):
    t, w = roots_jacobi(n, a - 1, 0.0)
    x = (t + 1)/2; w = w*(0.5)**a
    smooth = np.where(x < 1, ((1 - x**p)/np.where(x < 1, 1 - x, 1))**(a - 1), p**(a - 1))
    return x, w*a*p*x**(p - 1)*smooth
def zeros(p, a, kmax=40):
    xs, ws = nodes(p, a); C = a*gamma(p + 1)/(p**a*gamma(a + 1)); out = []
    for k in range(3, kmax):
        R = 2*pi*k + pi + pi*(a + p)/2                       # phase of the guess
        z = R + 1j*((p - a)*log(R) - log(C))
        for _ in range(60):
            e = np.exp(1j*z*xs); f = e @ ws; df = (1j*xs*e) @ ws
            step = f/df; z -= step
            if abs(step) < 1e-11: break
        if abs(np.exp(1j*z*xs) @ ws) < 1e-9*abs(ws.sum()) and z.real > 0:
            out.append((z, (p - a)*log(abs(z)) - log(C)))
    return out
rows = []
for p, a in [(1.5, 1.0), (1.5, 1.5), (1.5, 2.0), (3.0, 2.0), (3.0, 3.0), (3.0, 4.0), (4.0, 4.0), (4.0, 6.0)]:
    zs = zeros(p, a)
    big = [z for z in zs if abs(z[0]) > 60]
    err = max(abs(z.imag - pred) for z, pred in big)
    minim = min(z.imag for z, _ in zs)
    rows.append((p, a, minim, err))
    print(f"p={p} a={a}: {len(zs)} zeros found, lowest Im z = {minim:+.3f}, "
          f"max |Im z - prediction| past |z| = 60: {err:.3f}", flush=True)
h1 = all(m > 0 for p, a, m, e in rows if a <= p)
h2 = all(m < 0 for p, a, m, e in rows if a > p)
h3 = all(e < 0.15 for p, a, m, e in rows)
print(f"Z1 every zero found sits above the line when a <= p: {'PASS' if h1 else 'FAIL'}")
print(f"Z2 zeros sit below the line when a > p (even p = 4 too): {'PASS' if h2 else 'FAIL'}")
print(f"Z3 large zeros follow Im z = (p - a) log|z| - log C within 0.15: {'PASS' if h3 else 'FAIL'}")
print(f"{int(h1) + int(h2) + int(h3)} of 3 pass")
