"""Lee-Yang, Dec 10: why each small-s centre fails where it does (Brennan: "can we find a root cause?").

R1  The two-end centre is e^{is} B1(s), the far end's piece of the exact split (ends_split.py). A centre must have no
    zeros near the real line. B1 does have zeros, and they reach the real line: at a = 2 they close in as p rises
    toward 4, and at p = 3.3, a = 3 one sits essentially on it. So the dot test fails because the radius it divides
    by passes through (or next to) zero: the candidate move's own condition, "radius never zero", is what breaks.
    Why B1 has zeros: the two paths meet at i*infinity, so each end's piece takes in the region where |g| grows like
    |y|^(pa - 1), a large shared term that cancels between the two ends (F_g itself stays bounded), and inside one
    piece that term can cancel the end's own wave. Bending the paths with the same ends changes nothing (Cauchy);
    only the meeting point matters (rotate_split.py).
R2  The corrected Gamma centre is built from the far end along a path bent through its saddle, so it has no such
    term and no zeros; its miss is the first neglected order of the 1/p expansion: p times its largest miss stays
    near 2.3 for p from 2 to 4, so the miss passes 1 near p = 2.3. Data from small_s_centres_output.txt.
So the two failures have different causes, and the hand-off near p = 2.5 is where two unrelated error curves cross,
not a change of shape. Floating point (mpmath quadrature and root finding); numerical only.
"""
import re, mpmath as mp
mp.mp.dps = 15
def g(z, p, a): return a*p*mp.exp((p - 1)*mp.log(z))*mp.exp((a - 1)*mp.log(1 - mp.exp(p*mp.log(z))))
def B1(s, p, a):
    r = abs(s); return mp.quad(lambda y: g(1 + 1j*y, p, a)*mp.exp(-s*y), [0, 0.5/r, 2/r, 8/r, 30/r, mp.inf])
out = []; near = []
for p, a, s0 in [(3.4, 2, 3.2), (3.6, 2, 3.3), (3.8, 2, 3.6), (3, 3, 3.7), (3.3, 3, 4.5), (3.3, 3.3, 4.9)]:
    z = complex(mp.findroot(lambda s: B1(s, p, a), mp.mpc(s0, -0.3)))
    near.append(abs(z.imag)); out.append(f"  p = {p}, a = {a}: zero of the far piece at s = {z.real:.3f} {z.imag:+.3f}i")
r1 = min(near) < 0.05
rows = [l for l in open('small_s_centres_output.txt') if l.strip().startswith('p =')]
pm = []
for l in rows:
    n = [float(x) for x in re.findall(r'[\d.]+', l)]
    pm.append((n[0], n[0]*n[3]))
mid = [v for q, v in pm if 2 <= q <= 4]
r2 = max(mid) - min(mid) < 0.3
out = [f"{'PASS' if r1 else 'FAIL'} R1 the far piece B1 (the two-end centre's radius) has zeros reaching the real line"] + out
out.append(f"{'PASS' if r2 else 'FAIL'} R2 corrected Gamma centre: p x (largest miss) stays near {sum(mid)/len(mid):.2f} for 2 <= p <= 4, so the miss passes 1 near p = {sum(mid)/len(mid):.1f}")
out += [f"  p = {q}: p x miss = {v:.2f}" for q, v in pm]
n = sum(l.startswith('PASS') for l in out); f = sum(l.startswith('FAIL') for l in out)
out.append(f"{n} of {n + f} pass"); print("\n".join(out))
