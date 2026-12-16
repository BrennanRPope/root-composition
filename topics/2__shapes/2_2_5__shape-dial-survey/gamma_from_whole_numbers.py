"""Lee-Yang l^p: the Gamma facts the traditional proof uses, rebuilt from whole-number steps (Dec 16, 2026).

Brennan, Dec 16, 2026 (10:33-10:34 AM CT call): derive every Gamma fact from the repo's whole-number work rather than
cite it ("maybe things are known, that aren't really known"), in Root Composition Language; mark the rest as assumptions.
mpmath is used only to compare with the textbook values; nothing below uses a Gamma function to build anything.

1. The centre B(1+is, a), no Gamma at all. Two moves:
   shift by parts            B(z, a) = (z+a)/z * B(z+1, a)          (complex z, Re z > 0)
   whole-number Beta          B(n, a) = (n-1)! / (a(a+1)...(a+n-1))  (the same shift in the real slot, down to B(1, a) = 1/a)
   far tail, chord <= arc     |B(n+is, a) - B(n, a)| <= s*a/(n-1) * B(n, a)
       because |t^(is) - 1| <= s*|log t| <= s*(1-t)/t and the (1-t)/t moment of B(n, a) is B(n-1, a+1)/B(n, a) = a/(n-1).
   So B(1+is, a) = prod_{k=0}^{n-2} (1+k+a+is)/(1+k+is) * B(n, a) * (1 + e), |e| <= s*a/(n-1):
   once n - 1 > s*a the disc misses 0, so the centre is never zero, and its size and phase come out to any accuracy.
2. Binet's function from Robbins' step summed (Gudermann's series), no Gamma either:
   f(w) = (w + 1/2) log(1 + 1/w) - 1 = int_0^1 (1/2 - x)/(w + x) dx,  mu(z) = sum_k f(z + k) = int_0^inf (1/2 - {t})/(z + t) dt.
3. A miss: the peak gap B1 = mu(q) + Re mu(1+is) - Re mu(q+1+is) is >= 0, but not term by term in that sum
   (term k = f(q+k) + Re f(1+k+is) - Re f(q+1+k+is) goes negative once q > about 3.56).
"""
import mpmath as mp, numpy as np
mp.mp.dps = 30

print('1. Centre B(1+is, a) from the shift and whole-number Beta values; error vs the bound s*a/(n-1)*|...|')
worst = 0
for a in [1.05, 1.5, 2, 3, 4.5, 8, 20]:
    for s in [0.1, 1, 5, 20, 100]:
        n = int(4*s*a) + 3
        z = 1 + 1j*s; P = mp.mpf(1)
        for k in range(n - 1): P *= (z + k + a)/(z + k)
        Bn = mp.factorial(n - 1)/mp.rf(a, n)
        m, err = P*Bn, abs(P)*Bn*s*a/(n - 1)
        true = mp.beta(1 + 1j*s, a)
        assert abs(m - true) <= err < abs(m)
        worst = max(worst, abs(m - true)/err)
print('   35 points (a 1.05 to 20, s 0.1 to 100): true error / bound at most', mp.nstr(worst, 4), '(must be <= 1); disc misses 0 at every point')

print('2. Binet from Robbins steps summed: f as an area, and the sum vs log Gamma minus Stirling (comparison only)')
f = lambda w: (w + mp.mpf(1)/2)*mp.log(1 + 1/w) - 1
for z in [mp.mpf(3), mp.mpc(1, 2), mp.mpc(0.5, 7), mp.mpc(4, 0.3)]:
    area = mp.quad(lambda x: (0.5 - x)/(z + x), [0, 1])
    mu = mp.nsum(lambda k: f(z + k), [0, mp.inf])
    ref = mp.loggamma(z) - ((z - 0.5)*mp.log(z) - z + mp.log(2*mp.pi)/2)
    print('   z =', mp.nstr(z, 3), ' |f - area| =', mp.nstr(abs(f(z) - area), 2), ' |sum - reference| =', mp.nstr(abs(mu - ref), 2))

print('3. Miss: B1 term by term in that sum (q 0.01 to 1000, s 0 to 10^4, first 300 terms)')
F = lambda z: (z + 0.5)*np.log(1 + 1/z) - 1
bad, worst = [], (1, None)
for q in np.geomspace(0.01, 1000, 50):
    for s in np.concatenate([[0], np.geomspace(0.01, 1e4, 70)]):
        T = np.array([F(q + k) + (F(1 + k + 1j*s) - F(q + 1 + k + 1j*s)).real for k in range(300)])
        if T.min() < -1e-12: bad.append(q)
        worst = min(worst, (T.min(), (round(float(q), 2), round(float(s), 2), int(T.argmin()))))
print('   negative terms at', len(bad), 'of 3550 points, all with q from', round(float(min(bad)), 2), 'up; worst term', round(float(worst[0]), 5), 'at (q, s, k) =', worst[1])
