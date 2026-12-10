"""Lee-Yang, Dec 10: the three regions, set by where the complex corner w = e^{2 pi i/p} sits, and the first step of the
middle region's proof. Brennan: the regions count "because you were just able to describe them to me."

Regions (past the first half-turn s >= pi, which is proved for every p):
  near the negative real line: the corner leans past 3/8 of a turn (p <= 8/3; for p <= 2 there is no corner above the
                               line) -> the straight split (ends_split.py)
  middle:                      the corner within 1/8 of a turn of straight up (8/3 <= p <= 8) -> meet at the corner
                               (rotate_split.py)
  near 1:                      the corner inside 1/8 of a turn of the real line (p >= 8) -> the Gamma centre
                               (certified for 8 <= p <= 50, gamma_rouche_cert.py; past 50 open)
Middle region, step 1, PROVED by hand: |F_g(ws)| <= L(s) = int_0^1 g(t) e^{-s t sin(2 pi/p)} dt, since
|e^{isw t}| = e^{-s t sin(2 pi/p)}. L is real, positive and falls with s. So the dot test needs only L(s) < |J(s)|.
M1  sanity check of the bound |F_g(ws)| <= L(s)
M2  L(s)/|J(s)| < 1 across the middle region (edges and inside, a = p and a = p - 1, pi <= s <= 60)
M3  the straight split still works at the edge p = 8/3 (a = p, p - 1/2, p - 1)
Why the edge sits at 3/8 of a turn: far out the hand bound loses the factor sin(2 pi/p)^p against the true corner
piece, so L/|J| tends to p^(1-p)/sin(2 pi/p)^p, which passes 1 near p = 2.5 (corner at 144 degrees).
Floating point (mpmath quadrature); numerical only, apart from step 1.
"""
import mpmath as mp, numpy as np
mp.mp.dps = 15
def gw(t, p, a): return a*p*t**(p - 1)*(1 - t**p)**(a - 1)
def Fg(s, p, a): return mp.quad(lambda t: gw(t, p, a)*mp.exp(1j*s*t), [0, 0.25, 0.5, 0.75, 1])
def L(s, p, a): return mp.quad(lambda t: gw(t, p, a)*mp.exp(-s*mp.sin(2*mp.pi/p)*t), [0, 0.25, 0.5, 0.75, 1])
def g(z, p, a): return a*p*mp.exp((p - 1)*mp.log(z))*mp.exp((a - 1)*mp.log(1 - mp.exp(p*mp.log(z))))
def lap(f, s): return mp.quad(lambda y: f(y)*mp.exp(-s*y), [0, 0.5/s, 2/s, 8/s, mp.inf])
S = np.linspace(np.pi, 60, 100); out = []; rows = []; m1 = True; worst = 0
for p in [mp.mpf(8)/3, 3, 4, 5, 6, 8]:
    w = mp.exp(2j*mp.pi/p)
    for a in [p, p - 1]:
        best = 0
        for s in S:
            A = Fg(s*w, p, a); l = L(s, p, a); m1 &= abs(A) <= l*(1 + 1e-12)
            best = max(best, float(l/abs(Fg(s, p, a) - A)))
        worst = max(worst, best)
        rows.append(f"  p = {float(p):.3f} (corner at {360/float(p):.0f} degrees), a = {float(a):.3f}: largest L/|J| = {best:.3f}")
out.append(f"{'PASS' if m1 else 'FAIL'} M1 |F_g(ws)| <= L(s) at every point checked (proved by hand; sanity check)")
out.append(f"{'PASS' if worst < 1 else 'FAIL'} M2 L/|J| < 1 across the middle region | largest {worst:.3f}")
out += rows
p = mp.mpf(8)/3; worst3 = 0
for a in [p, p - 0.5, p - 1]:
    worst3 = max(worst3, max(float(abs(lap(lambda y: g(1j*y, p, a), s)/lap(lambda y: g(1 + 1j*y, p, a), s))) for s in S))
out.append(f"{'PASS' if worst3 < 1 else 'FAIL'} M3 straight split at the edge p = 8/3 | largest dot {worst3:.3f}")
n = sum(l.startswith('PASS') for l in out); f = sum(l.startswith('FAIL') for l in out)
out.append(f"{n} of {n + f} pass"); print("\n".join(out))
