"""N3, toward a proof (Dec 9, 2026). Two tests of what could carry the holding range 1 < a <= p.
K: the Beta model of the slope, x^(p-1) (1-x)^(a-1), has transform proportional to Kummer's M(p, p+a, iz).
   Count zeros of M(A, C, w) in Re w > 0 (the bad side) by the argument principle: expect none iff C <= 2A (a <= p).
S: a symmetric weight (t(1-t))^b cut to [c, 1] (an increasing step times a good weight). Expect zeros on the bad
   side for c > 0, so 'good weight times increasing factor' is NOT a general principle; a negative result."""
import numpy as np, mpmath as mp
from scipy.special import roots_jacobi
mp.mp.dps = 20
def wind(f, R, Y, n):
    s = np.linspace(0, 1, n)
    path = np.concatenate([0.01 + (R - 0.01)*s - 1j*Y, R + 1j*(-Y + 2*Y*s), R - (R - 0.01)*s + 1j*Y, 0.01 + 1j*(Y - 2*Y*s)])
    v = np.array([f(w) for w in path]); return round(float(np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi)), 3)
K = {}
for A, C in [(1.5, 2.5), (1.5, 3.0), (1.5, 3.5), (3, 5), (3, 6), (3, 7), (2, 4.5)]:
    K[(A, C)] = wind(lambda w: complex(mp.hyp1f1(A, C, w)), 40, 120, 1500)
    print(f"K  M({A}, {C}, w): zeros with Re w > 0 in box = {K[(A, C)]}  ({'C <= 2A' if C <= 2*A else 'C > 2A'})", flush=True)
def stepT(c, b, n=800):
    t, w = roots_jacobi(n, b, 0.0); x = c + (1 - c)*(t + 1)/2; w = w*((1 - c)/2)**(b + 1)*x**b
    return lambda z: np.exp(z*x) @ w
S = {}
for b in [0.5, 2.0]:
    for c in [0.0, 0.2, 0.5]:
        S[(b, c)] = wind(stepT(c, b), 40, 150, 20000)
        print(f"S  (t(1-t))^{b} on [{c}, 1]: zeros with Re w > 0 in box = {S[(b, c)]}", flush=True)
k = all((v == 0) == (C <= 2*A) for (A, C), v in K.items())
s = all(v == 0 for (b, c), v in S.items() if c == 0) and all(v > 0 for (b, c), v in S.items() if c > 0)
print(f"K1 Beta model: no bad-side zeros exactly when a <= p: {'PASS' if k else 'FAIL'}")
print(f"S1 a good weight times an increasing step can fail: {'PASS' if s else 'FAIL'}")
print(f"{int(k) + int(s)} of 2 pass")
