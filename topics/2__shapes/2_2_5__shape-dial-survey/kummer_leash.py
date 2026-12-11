"""N3, the Kummer leash (Dec 11, 2026). Does the real Lee-Yang transform stay on a Kummer model's leash?

Real slope weight c(t) = t^(p-1) (1 - t^p)^(a-1) on [0,1]; Kummer model m(t) = t^(A-1) (1 - t)^(B-1).
F(w) = int c(t) e^(w t) dt, M(w) = int m(t) e^(w t) dt, R = F/M. MathlibMap/LeeYangWinding proves M has no zeros
in Re w > 0 whenever B <= A. MathlibMap/ArgPrinciple proves Rouche on a circle: its proof only uses that R stays off
the negative real axis there (the leash |F - M| < |M| is one way to guarantee that). Both weights are real, so
R(conj w) = conj R(w), and on the real axis R > 0. So the test is the turn of R: follow arg R continuously from
w = 0 up the imaginary axis (and round circles in the half-plane); "on the leash" means it never reaches half a turn.
Only the strip p - 1 < a <= p matters (the proved step down carries a + 1 to a); the edge a = p is the hard end.

K1 the same-a model (A = p, B = a) turns more than half a turn at the edge a = p once p >= 5 (kept miss; B10).
K2 one formula, A = 1 + (p - 1)(a + 1)/2, B = a, stays under half a turn across the strip for every p tested from
   1.01 to 20. It matches the two weights' slope at the far end t = 1: log c = log(p^(a-1)(1-t)^(a-1))
   - (p - 1)(a + 1)/2 (1 - t) + ..., and log m has -(A - 1)(1 - t) there. B <= A holds for every a <= p.
K3 the same formula crosses half a turn at a = p between p = 23 and 25 (kept miss: the formula's limit).
K4 past it a Kummer model still fits at p = 25 with a smaller A (B = a kept, so the far-end powers match; one fit,
   no formula yet). Kept miss on the way: a first fit at p = 30 let B drift to 21 and looked good on Im w <= 400,
   but with B != a the ratio behaves like w^(B - a) far out and turns (a - B)/4 turns, so it fails there.
K5 kept miss: matching the weights' mean and spread instead (moment matching) fails from p = 8 on.
K6 round circles |w - c| = c - 0.01 in the half-plane: the turn along each stays below the axis value.
Floating point only, on 0 <= Im w <= 400, where two quadrature grids agree (the largest turn comes by Im w = 200); far out both transforms are led by the
t = 1 end, whose leading terms agree after the slope match, so R tends to a positive constant. Not a proof."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import roots_jacobi, roots_laguerre
from scipy.optimize import minimize

def gl_grid(n_per, m, hmax):
    """Composite Gauss-Legendre on [0, 1], panels clustered at both ends."""
    e = np.geomspace(1e-10, 0.05, m); mid = np.linspace(0.05, 0.95, int(np.ceil(0.9/hmax)) + 1)
    edges = np.unique(np.concatenate([[0], e, mid, 1 - e[::-1], [1]])); x, w = leggauss(n_per); T = []; Wt = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        T.append(lo + (hi - lo)*(x + 1)/2); Wt.append(w*(hi - lo)/2)
    return np.concatenate(T), np.concatenate(Wt)
G1, G2 = gl_grid(40, 40, 0.02), gl_grid(60, 60, 0.012)

def transform(logw, W, G):
    """int e^(logw(t)) e^(w (t - 1)) dt up to a positive constant (it cancels in the turn)."""
    T, WT = G; lw = logw(T); wt = WT*np.exp(lw - lw.max()); return np.exp(np.outer(W, T - 1)) @ wt

def jacobi_pair(p, a, A, B, W, n=2400):
    """For p < 2 (singular end powers): Gauss-Jacobi, real and model weights."""
    x, wt = roots_jacobi(n, a - 1, p - 1); t = (1 + x)/2; hh = np.where(t < 1 - 1e-12, (1 - t**p)/np.maximum(1 - t, 1e-300), p)
    F = np.exp(np.outer(W, t - 1)) @ (wt*hh**(a - 1))
    x2, w2 = roots_jacobi(n, B - 1, A - 1); t2 = (1 + x2)/2
    return F/(np.exp(np.outer(W, t2 - 1)) @ w2)

def ratio(p, a, A, B, W, G=G2):
    if p < 2: return jacobi_pair(p, a, A, B, W)
    fr = lambda t: (p - 1)*np.log(t) + (a - 1)*np.log1p(-t**p); fm = lambda t: (A - 1)*np.log(t) + (B - 1)*np.log1p(-t)
    return transform(fr, W, G)/transform(fm, W, G)

def turn(R):
    """Largest |arg R| in turns, arg followed continuously from the first point (where R > 0)."""
    return float(np.abs(np.unwrap(np.angle(R/R[0]))).max()/(2*np.pi))

A_formula = lambda p, a: 1 + (p - 1)*(a + 1)/2

# far out: each end's integral on a vertical ray in t (t = 1 + i tau and t = i tau), Laplace form in tau
xL, wL = roots_laguerre(160); _k = np.isfinite(wL) & (wL > 0); xL, lwL = xL[_k], np.log(wL[_k])
def _lap(logg, y): return np.sum(np.exp(lwL + logg(xL/y)))/y
def _ulog(z): return np.log(np.abs(z)) + 1j*np.unwrap(np.angle(z))
def F_ray(p, a, y):
    def g1(tau):   # t = 1 + i tau; branch continued from t < 1 through the upper half-plane
        t = 1 + 1j*tau; return (p - 1)*np.log(t) + (a - 1)*_ulog(np.concatenate([[-1j*p*1e-12], 1 - t**p]))[1:]
    def g0(tau):   # t = i tau
        t = 1j*tau; return (p - 1)*(np.log(tau) + 1j*np.pi/2) + (a - 1)*_ulog(np.concatenate([[1.0 + 0j], 1 - t**p]))[1:]
    return 1j*_lap(g0, y) - 1j*np.exp(1j*y)*_lap(g1, y)
def M_ray(A, B, y):
    g1 = lambda tau: (A - 1)*np.log(1 + 1j*tau) + (B - 1)*(np.log(tau) - 1j*np.pi/2)
    g0 = lambda tau: (A - 1)*(np.log(tau) + 1j*np.pi/2) + (B - 1)*np.log(1 - 1j*tau)
    return 1j*_lap(g0, y) - 1j*np.exp(1j*y)*_lap(g1, y)
def far_turn(p, a, A, Yt=np.geomspace(300, 1e7, 1500)):
    """direct vs ray at 300 and 400 (turns), then largest turn and end turn on [300, 1e7] by the ray method."""
    dif = 0.0
    for y in (300, 400):
        Rd = ratio(p, a, A, a, np.array([0, 1j*y])); Rr = F_ray(p, a, y)/M_ray(A, a, y)
        dif = max(dif, abs(np.angle((Rd[1]/Rd[0])/Rr))/(2*np.pi))
    Rt = np.array([F_ray(p, a, y)/M_ray(A, a, y) for y in Yt]); ph = np.unwrap(np.angle(Rt))/(2*np.pi)
    return dif, float(np.abs(ph).max()), float(ph[-1])
Y = np.concatenate([np.linspace(0, 50, 1001), np.geomspace(50, 400, 1200)[1:]]); W0 = 1j*Y

# reliability: the two grids agree on the axis range used
worst = 0.0
for p in [2, 8, 20, 25]:
    r1 = ratio(p, p, A_formula(p, p), p, W0, G1); r2 = ratio(p, p, A_formula(p, p), p, W0, G2)
    worst = max(worst, float(np.max(np.abs((r1/r1[0])/(r2/r2[0]) - 1))))
grid_ok = worst < 1e-4
print(f"grid check: the two quadrature grids agree to {worst:.1e} on 0 <= Im w <= 400 (p = 2, 8, 20, 25, formula model)")

print("K1 same-a model (A = p, B = a): largest turn on the axis")
k1 = {}
for p in [1.5, 2, 3, 5, 8]:
    a = float(p); k1[p] = turn(ratio(p, a, p, a, W0))
    print(f"  p = {p:>4}, a = p: {min(k1[p], 9.999):.3f} turn" + ("   off the leash" if k1[p] >= 0.5 else ""), flush=True)
K1 = all(k1[p] >= 0.5 for p in [5, 8]) and all(k1[p] < 0.5 for p in [1.5, 2, 3])

print("K2 formula model A = 1 + (p - 1)(a + 1)/2, B = a: largest turn on the axis across the strip")
k2 = {}
for p in [1.01, 1.05, 1.1, 1.5, 2, 3, 5, 8, 13, 20]:
    lo = max(p - 1, 0.05); row = []
    for a in sorted({lo, (lo + p)/2, p - 0.1*(p - lo), float(p)}):
        assert a <= A_formula(p, a) + 1e-12
        k2[(p, a)] = turn(ratio(p, a, A_formula(p, a), a, W0)); row.append(f"a = {a:.2f}: {k2[(p, a)]:.3f}")
    print(f"  p = {p:>5}: " + ", ".join(row), flush=True)
K2 = all(v < 0.5 for v in k2.values())

print("K3 the formula at the edge a = p, large p")
k3 = {}
for p in [20, 22, 23, 24, 25, 30]:
    k3[p] = turn(ratio(p, p, A_formula(p, p), p, W0)); print(f"  p = {p}: {k3[p]:.3f} turn", flush=True)
K3 = k3[23] < 0.5 < k3[25]

print("K4 refit A at p = 25, a = p, with B = a (whole axis: direct sums, then the ray method)")
k4 = []
for f in np.linspace(0.6, 1.0, 9):
    A = f*A_formula(25, 25); d = turn(ratio(25, 25, A, 25, W0)); dif, ft, _ = far_turn(25, 25, A, np.geomspace(300, 1e7, 400))
    k4.append((max(d, ft), A, dif))
best4 = min(k4)
print(f"  best A = {best4[1]:.1f} ({best4[1]/A_formula(25, 25):.2f} of the formula's {A_formula(25, 25):.1f}): "
      f"{best4[0]:.3f} turn; direct and ray methods differ by {best4[2]:.1e} turn at Im w = 300, 400", flush=True)
K4 = best4[0] < 0.5 and best4[2] < 1e-5
print("K5 kept miss: moment-matched Beta model (same mean and spread of 1 - t)")
k5 = {}
T2, WT2 = G2
for p in [3, 8, 13]:
    lw = (p - 1)*np.log(T2) + (p - 1)*np.log1p(-T2**p); w = WT2*np.exp(lw - lw.max()); s = 1 - T2
    m1 = (w*s).sum()/w.sum(); v = (w*s*s).sum()/w.sum() - m1**2; kk = m1*(1 - m1)/v - 1
    k5[p] = turn(ratio(p, p, (1 - m1)*kk, m1*kk, W0)); print(f"  p = {p}: A = {(1 - m1)*kk:.2f}, B = {m1*kk:.2f}: {min(k5[p], 9.999):.3f} turn", flush=True)
K5 = k5[3] < 0.5 and k5[8] >= 0.5 and k5[13] >= 0.5

print("K6 round circles |w - c| = c - 0.01, upper half, formula model at a = p")
k6 = True
th = np.linspace(0, np.pi, 3001)
for p in [2, 5, 13, 20]:
    ax = turn(ratio(p, p, A_formula(p, p), p, W0)); row = []
    for c in [1, 5, 20, 80, 190]:
        Wc = c + (c - 0.01)*np.exp(1j*th); tc = turn(ratio(p, p, A_formula(p, p), p, Wc)); row.append(f"c = {c}: {tc:.3f}")
        k6 &= tc <= ax + 1e-9
    print(f"  p = {p}: axis {ax:.3f}; " + ", ".join(row), flush=True)

print("K7 far out on the axis, formula model: largest turn on 300 <= Im w <= 10^7 (ray method)")
K7 = True
for p in [1.5, 3, 7, 13, 19]:
    for a in [p - 0.5, float(p)]:
        dif, ft, end = far_turn(p, a, A_formula(p, a))
        print(f"  p = {p:>4}, a = {a:5.2f}: methods differ by {dif:.1e}; largest {ft:.3f}, at 10^7 {end:+.4f} turn", flush=True)
        K7 &= dif < 1e-5 and ft < 0.5 and abs(end) < 0.2
for name, ok in [("K1 same-a model breaks at the edge from p = 5 (kept miss)", K1),
                 ("K2 the slope-matched formula stays under half a turn for 1.01 <= p <= 20, whole strip", K2),
                 ("K3 the formula crosses half a turn between p = 23 and 25 (kept miss)", K3),
                 ("K4 a refitted Kummer model (B = a) still holds at p = 25", K4),
                 ("K5 moment matching fails from p = 8 (kept miss)", K5),
                 ("K6 circles in the half-plane turn no more than the axis", k6),
                 ("K7 far out the formula's turn stays under half a turn and settles", K7)]:
    print(f"{name}: {'PASS' if ok else 'FAIL'}")
print(f"grid check below 1e-4: {'PASS' if grid_ok else 'FAIL'}")
print(f"{sum([K1, K2, K3, K4, K5, k6, K7])} of 7 pass")
