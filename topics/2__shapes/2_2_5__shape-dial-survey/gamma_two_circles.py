"""Two circles around the Gamma centre, true values (Dec 17, 2026): where the corner at p = 1 bites.

F(s) = p int_0^1 (1-x^p)^(a-1) x^(p-1) e^{isp(x-1)} dx at a = p, centre C = B(1+is, a) e^{is Eg} (as gamma_true_distance.py).
Cut F exactly at its two ends (as ends_split.py, valid p < 4): Far runs from x = 0 straight up the imaginary axis,
Near from x = 1 straight up (taken with the sign that makes F = Far + Near). F is not 0 if either circle keeps 0 out:
  size test    |F - C| < |C|              (the circle around the Gamma centre)
  circle test  |Near - C| < |C + Far|     (the circle around the Gamma centre plus the far end's own wave)
TC1  the better of the two is below 1 at every s tried (0.2 to 60, plus the points s = 2 pi k) for 1.08 <= p <= 3.9,
     with room to spare from p = 1.1 on (worst 0.83 at p = 1.1, 0.45 at p = 1.3).
TC2  at the first wave, s just under 2 pi, neither has any margin for p near 1: the better test sits at 0.99 to 1.00
     for 1.02 <= p <= 1.08 (a finer scan found 1.001 at p = 1.005 and 1.02), because F/C passes within a hair of 0 there
     (the corner p = a = 1, where F = (1 - e^{-is})/(is) touches 0 at s = 2 pi k), so no circle with a fixed
     margin can work. Later waves (k = 2, 3) pass with room to spare. The corner needs the expansion in p - 1.
True values by mpmath quadrature (20 digits); about four minutes on four cores; run by hand. A numerical scan, not a proof.
"""
import mpmath as mp, numpy as np, multiprocessing as mpr
from gamma_true_distance import centre as _centre

mp.mp.dps = 20


def pieces(p, s):
    q = mp.mpf(p) - 1
    f = lambda x: p*mp.exp(q*mp.log(1 - mp.exp(p*mp.log(x))))*mp.exp((p-1)*mp.log(x))*mp.exp(1j*s*p*(x-1))
    sc = 1/(s*p); cut = [0, sc, 4*sc, 16*sc, mp.inf]
    far = mp.quad(lambda y: f(1j*y)*1j, cut); near = -mp.quad(lambda y: f(1+1j*y)*1j, cut)
    return complex(far), complex(near)


def tests(ps):
    p, s = ps; Fa, Ne = pieces(p, s); C = complex(_centre(p, s))
    return p, s, abs(Fa/C), abs(Ne + Fa - C)/abs(C), abs(Ne - C)/abs(C + Fa)


if __name__ == "__main__":
    P1 = [1.08, 1.1, 1.15, 1.2, 1.3, 1.5, 2, 2.5, 3, 3.5, 3.9]
    S = np.unique(np.concatenate([np.geomspace(0.2, 60, 60), 2*np.pi*np.arange(1, 6),
                                  (2*np.pi + np.linspace(-0.6, 0.3, 10))]))
    P2 = [1.005, 1.02, 1.05, 1.08, 1.12]
    S2 = [(k, 2*np.pi*k + d) for k in (1, 2, 3) for d in np.linspace(-0.6, 0.3, 10)]
    with mpr.Pool(4) as pool:
        R = pool.map(tests, [(p, s) for p in P1 for s in S])
        R2 = pool.map(tests, [(p, s) for p in P2 for _, s in S2])
    print("TC1  better of the two tests, worst over s (passes if below 1)")
    for p in P1:
        rr = [r for r in R if r[0] == p]; m = [min(r[3], r[4]) for r in rr]; i = int(np.argmax(m))
        print("  p %.2f  worst %.3f at s %.2f (size %.3f, circle %.3f, |Far/C| %.2f)  %s"
              % (p, m[i], rr[i][1], rr[i][3], rr[i][4], rr[i][2], "ok" if m[i] < 1 else "FAIL"))
    print("TC2  the waves near s = 2 pi k: worst of the better test over s in 2 pi k - 0.6 .. 2 pi k + 0.3")
    for p in P2:
        row = []
        for k in (1, 2, 3):
            rr = [r for r, (kk, _) in zip([x for x in R2 if x[0] == p], S2) if kk == k]
            row.append(max(min(r[3], r[4]) for r in rr))
        print("  p %.3f  k=1 %.3f  k=2 %.3f  k=3 %.3f" % (p, *row))
