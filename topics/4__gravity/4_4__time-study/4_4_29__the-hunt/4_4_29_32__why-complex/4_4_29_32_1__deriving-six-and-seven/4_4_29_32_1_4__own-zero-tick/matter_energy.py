"""Round 75: how energy is stored in matter. Run as fixed in the README before computing. W1: spring energy of one
count's settled field on a grid, as the grid grows, and the cell size it would need to be the electron's whole rest
energy. W2: a whole turn round a loop under random nudges: the count changes only past a gap."""
import math, random
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator

print("== W1: energy in the springs ==")
def G00(N):
    shape = (N, N, N); c = N // 2
    def lap(v):
        u = v.reshape(shape); out = 6 * u.copy()
        for ax in range(3):
            for s in (1, -1):
                r = np.roll(u, s, axis=ax); idx = [slice(None)] * 3; idx[ax] = 0 if s == 1 else -1
                r[tuple(idx)] = 0.0; out -= r
        return out.ravel()
    b = np.zeros(shape); b[c, c, c] = 1.0
    x, _ = cg(LinearOperator((N ** 3, N ** 3), matvec=lap), b.ravel(), rtol=1e-12, maxiter=20000)
    return x.reshape(shape)[c, c, c]
vals = [(N, G00(N)) for N in (21, 41, 61, 81)]
for N, g in vals:
    print("  grid %2d a side: G(0,0) = %.6f" % (N, g))
# finite-box correction falls as 1/N; extrapolate from the two largest
(n1, g1), (n2, g2) = vals[-2], vals[-1]
ginf = (g2 * n2 - g1 * n1) / (n2 - n1)
print("  extended to an endless grid: %.5f (the known lattice value is 0.25273)" % ginf)
alpha, hbarc, me = 1 / 137.036, 197.327, 0.511
# energy = (1/2) q^2 G00 / (eps0 a) = (1/2) G00 4 pi (alpha hbar c) / a in units where G is the 1/(4 pi r) lattice kernel
E_coeff = 0.5 * ginf * 4 * math.pi * alpha * hbarc
a = E_coeff / me
print("  spring energy of one electron charge = %.3f MeV fm / a" % E_coeff)
print("  cell size a for this to be the whole 0.511 MeV: %.2f fm (classical electron radius 2.82 fm)" % a)
print("  measured bound on the electron's size: 1e-3 fm: W1 %s by a factor of about %.0f" % ("passes" if a < 1e-3 else "FAILS", a / 1e-3))
print("  with a cell at the bound, the springs would hold %.0f MeV, far above 0.511" % (E_coeff / 1e-3))

print("\n== W2: a whole turn round a loop under nudges ==")
random.seed(3)
def winding(steps):
    tot = 0.0
    for t in steps:
        t = (t + math.pi) % (2 * math.pi) - math.pi      # smallest turn
        tot += t
    return round(tot / (2 * math.pi))
for n in (6, 12, 24):
    base = [2 * math.pi / n] * n
    gap = math.pi - 2 * math.pi / n
    below = all(winding([b + random.uniform(-gap * 0.999, gap * 0.999) for b in base]) == 1 for _ in range(20000))
    above = sum(winding([b + random.uniform(-math.pi, math.pi) for b in base]) != 1 for _ in range(20000))
    print("  loop of %2d cells: nudges below the gap (%.3f of a half turn): count always 1: %s; full-size nudges change it in %d of 20000"
          % (n, gap / math.pi, below, above))
print("  the circulation changes only by a whole step: W2 passes if every 'always 1' is True")

print("\n== W2 rerun, after the miss: nudge the cells' turns, not the steps ==")
print("  (the fixed test nudged each step on its own, which breaks the loop: n free steps need not add to whole turns)")
def winding_cells(vals):
    n = len(vals); tot = 0.0
    for k in range(n):
        t = vals[(k + 1) % n] - vals[k]
        tot += (t + math.pi) % (2 * math.pi) - math.pi
    return tot / (2 * math.pi)
for n in (6, 12, 24):
    base = [2 * math.pi * k / n for k in range(n)]
    gap = (math.pi - 2 * math.pi / n) / 2
    worst = 0.0; below = True
    for _ in range(20000):
        w = winding_cells([b + random.uniform(-gap * 0.999, gap * 0.999) for b in base])
        worst = max(worst, abs(w - round(w))); below &= round(w) == 1
    above = sum(round(winding_cells([b + random.uniform(-math.pi, math.pi) for b in base])) != 1 for _ in range(20000))
    print("  loop of %2d cells: every count a whole number (worst %.1e); nudges below the gap keep it 1: %s; full-size nudges change it in %d of 20000"
          % (n, worst, below, above))
