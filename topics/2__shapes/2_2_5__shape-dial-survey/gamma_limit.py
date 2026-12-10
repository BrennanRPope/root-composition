"""Lee-Yang l^p ball: the large-p limit of the disc ratio (Dec 10, 2026).

With s = p*sigma and a = p - c (0 <= c <= 1), the saddle picture gives
    Phi_hat(s)/m_hat(s)  ->  exp(z),   z = i*sigma*u*^2/2,   u* = log(1 - i/sigma),
so the disc bound |Phi_hat/m_hat - 1| < 1 becomes, in the limit,
    exp(stretch) < 2*cos(turn),   stretch = Re z,  turn = Im z.
With t = 1/sigma:  stretch = atan(t)*log(1+t^2)/(2t),  turn = (log(1+t^2)^2/4 - atan(t)^2)/(2t).

Part 1 checks exp(stretch) < 2 cos(turn) for every sigma > 0 in interval arithmetic
(t in [0, 1e4] in cells, t >= 1e4 by the hand bound in the README).
Part 2 compares the limit with certified finite-p values (arb, saddle contour).
Part 3 (numerical, floats) shows that putting absolute values inside the integral
along the saddle path loses little: no cancellation is needed.
Run:  python3 gamma_limit.py      (a few seconds)
"""
import cmath, math, sys, os
from flint import arb, ctx
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gamma_rouche_cert as G

def stretch_turn(t):           # t an arb interval, t > 0
    L = (1 + t*t).log()/2; th = t.atan()
    return th*L/t, (L*L - th*th)/(2*t)

def part1():
    ctx.prec = 60
    worst = None; n = 0
    edges = [0.0]
    t = 0.0
    while t < 1e4:             # cells that grow with t
        t = t + max(1e-3, 0.002*t); edges.append(min(t, 1e4))
    for lo, hi in zip(edges[:-1], edges[1:]):
        if lo == 0.0:          # t in (0, 1e-3]: stretch <= t^2/2, |turn| <= t/2 (README)
            continue
        T = arb((lo + hi)/2, (hi - lo)/2)
        x, y = stretch_turn(T)
        m = 2*y.cos() - x.exp()           # must be > 0
        assert m > 0, (lo, hi, m)
        n += 1
        if worst is None or m.lower() < worst[0]:
            worst = (float(m.lower()), lo, hi)
    xs = mp.findroot(lambda u: mp.diff(lambda v: mp.atan(v)*mp.log(1+v*v)/(2*v), u), 3.0)
    return n, worst, float(1/xs), float(mp.atan(xs)*mp.log(1+xs*xs)/(2*xs))

def Flim(sig):
    u = cmath.log(1 - 1j/sig); return cmath.exp(1j*sig*u*u/2) - 1

def part2():
    rows = []
    for p in [20, 50, 100, 200]:
        for c in [0, 1]:
            for sig in [0.1, 0.34, 1.0]:
                D, M, V = G.center_values(p, c, p*sig, 40)
                r = abs(D/M)
                rows.append((p, c, sig, float(r.mid()), float(r.rad()), abs(Flim(sig))))
    return rows

def part3():
    mp.mp.dps = 20
    out = []
    for p in [10, 20, 50, 100, 200]:
        a = p; row = []
        for sig in [0.02, 0.1, 0.34, 1, 3]:
            s = p*sig
            us = mp.log(1 + (a-1)/(1+1j*s))
            V = [0, us, mp.mpc(mp.re(us)+3, -5), mp.mpc(mp.re(us)+43, -5)]
            lm = lambda u: -u + (a-1)*mp.log(1-mp.exp(-u)) - 1j*s*u
            g = lambda u: p*(mp.exp(-u/p) - 1 + u/p)
            I = 0
            for z0, z1 in zip(V[:-1], V[1:]):
                pts = [0, 0.5, 0.9, 0.97, 1] if z1 == us else [0, 0.03, 0.1, 0.5, 1]
                I += mp.quad(lambda t: abs(mp.exp(lm(z0+t*(z1-z0))))*abs(mp.exp(1j*s*g(z0+t*(z1-z0)))-1)*abs(z1-z0), pts)
            M = mp.gamma(a)*mp.gamma(1+1j*s)/mp.gamma(1+a+1j*s)
            row.append((sig, round(float(I/abs(M)), 3), round(abs(Flim(sig)), 3)))
        out.append((p, row))
    return out

if __name__ == "__main__":
    n, worst, sx, xmax = part1()
    print("Part 1: exp(stretch) < 2 cos(turn) for every sigma > 0")
    print("  %d interval cells for t = 1/sigma in [1e-3, 1e4], all pass; smallest margin %.4f near t = %.3f" % (n, worst[0], worst[1]))
    print("  largest stretch %.6f at sigma = %.4f (log 2 = %.6f)" % (xmax, sx, math.log(2)))
    best = max((abs(Flim(k/10000)), k/10000) for k in range(100, 100000))
    print("  largest |limit ratio - 1| = %.6f at sigma = %.4f" % best)
    print("Part 2: certified |Phi_hat/m_hat - 1| at finite p versus the limit")
    print("  p   c  sigma   finite p         limit")
    for p, c, sig, m, r, f in part2():
        print("  %-3d %d  %-5g   %.5f(+-%.0e)  %.5f" % (p, c, sig, m, r, f))
    print("Part 3 (numerical): absolute values inside the integral, a = p, polygon saddle contour")
    print("  (sigma, |integrand| total / |m_hat|, limit)")
    for p, row in part3():
        print("  p = %-3d" % p, row)
