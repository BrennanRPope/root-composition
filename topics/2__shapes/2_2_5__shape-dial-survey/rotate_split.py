"""Lee-Yang, Dec 10: meet the two paths at the complex corner (Brennan: bend the paths, "I think so").

Bending a path changes nothing while its ends stay put (Cauchy). What sets a two-piece split is where the two paths
meet. The straight split meets at i*infinity, which loads both pieces with the region where g is huge. The natural
low point to meet at instead is a zero of the weight: the complex corner w = e^{2 pi i/p}, where 1 - z^p = 0. For
p > 2 it sits above the real line. Along the ray from 0 to w, z^p is real, and g(w t) w = g(t) because w^p = 1 (the
weight is unchanged by a 1/p turn), so the corner's piece is the same function at a turned argument:

  F_g(s) = F_g(w s) + J(s),   J(s) = int from w to 1 of g(z) e^{isz} dz   (exact, every p > 2).

Dot test: F_g(s) != 0 whenever |F_g(w s)| < |J(s)|.
R1  the identity, with J along the straight chord from w to 1, against direct quadrature
R2  past the first half-turn (s >= pi; s <= pi is proved separately), the largest |F_g(w s)/J(s)| for a range of p
    and a. It degenerates at both ends of p: as p -> 2 the turn becomes a half-turn (w -> -1, the complex corner
    reaches the real line) and as p -> infinity it becomes no turn (w -> 1).
Floating point (mpmath quadrature); numerical only, apart from the identity, which is a contour rotation on paper.
"""
import mpmath as mp, numpy as np
mp.mp.dps = 15
def gw(t, p, a): return a*p*t**(p - 1)*(1 - t**p)**(a - 1)
def Fg(s, p, a): return mp.quad(lambda t: gw(t, p, a)*mp.exp(1j*s*t), [0, 0.25, 0.5, 0.75, 1])
def gz(z, p, a): return a*p*mp.exp((p - 1)*mp.log(z))*mp.exp((a - 1)*mp.log(1 - mp.exp(p*mp.log(z))))
def J(s, p, a):
    w = mp.exp(2j*mp.pi/p); d = 1 - w
    return mp.quad(lambda t: gz(w + t*d, p, a)*mp.exp(1j*s*(w + t*d))*d, [0, 0.5, 1])
out = []; gap = 0
for p, a in [(2.5, 2.5), (3.3, 3), (6, 6)]:
    w = mp.exp(2j*mp.pi/p)
    for s in [0.7, 4, 15]:
        F = Fg(s, p, a); gap = max(gap, float(abs(F - Fg(s*w, p, a) - J(s, p, a))/abs(F)))
out.append(f"{'PASS' if gap < 1e-8 else 'FAIL'} R1 F_g(s) = F_g(ws) + J(s), J along the chord from w to 1 | max relative gap {gap:.1e}")
S = np.linspace(np.pi, 40, 140); rows = []; mid = []
for p, a in [(2.05, 2.05), (2.1, 2.1), (2.2, 2.2), (2.5, 2.5), (3, 3), (3.3, 3.3), (3.6, 3.6), (3.9, 3.9), (4.5, 4.5),
             (6, 6), (10, 10), (15, 15), (20, 20), (30, 30), (3, 2), (3.8, 2), (10, 9)]:
    w = mp.exp(2j*mp.pi/p); best = (0, 0)
    for s in S:
        A = Fg(s*w, p, a); r = float(abs(A/(Fg(s, p, a) - A)))
        if r > best[0]: best = (r, s)
    rows.append(f"  p = {p:<5} a = {a:<5} largest |corner/rest| = {best[0]:.3f} at s = {best[1]:.2f}")
    if 2.2 <= p <= 20: mid.append(best[0])
ok = max(mid) < 1
out.append(f"{'PASS' if ok else 'FAIL'} R2 inside the circle for every case with 2.2 <= p <= 20 (largest {max(mid):.3f}); fails toward p = 2 and past p = 20")
out += rows
n = sum(l.startswith('PASS') for l in out); f = sum(l.startswith('FAIL') for l in out)
out.append(f"{n} of {n + f} pass"); print("\n".join(out))
