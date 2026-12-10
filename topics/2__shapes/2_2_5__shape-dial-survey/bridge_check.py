"""N3, the bridge from the Kummer model to the real weight (Dec 9, 2026).
The real slope weight is c(t) = t^(p-1) (1 - t^p)^(a-1) on [0,1]; the model is t^(p-1) (1 - t)^(a-1).
Centre the transform at t = 1/2: V(w) = int_0^1 c(t) e^(w (t - 1/2)) dt. On the imaginary axis w = iy,
W(y) = Im(conj(V) dV/dy) is |V|^2 times the turning speed of the arrow V(iy).
B1 the boundary helix: W(y) > 0 for 0 < y <= 400 whenever 0 < a < p (the arrow winds one way, so V has no zeros on
   the axis), and at a = p too when p > 1.
B2 past the cutoff: for a > p, W(y) turns negative (the winding reverses), as the zero curve predicts.
B3 kept miss: the model's energy r^C e^(-r x)(Im(ubar u') - (y/2)|u|^2), C = p + a, does not carry over. For the real
   weight its slope picks up an extra term that is negative near the imaginary axis (p = 2, a = 2).
B4 kept miss: W is the cosine transform of m(d) = int (s + t - 1) c(s) c(t) over t - s = d. m is positive and
   decreasing but not convex near d = 0, so Polya's convexity test for positive cosine transforms does not apply.
B5 the axis energy: Y W' + C W = (p - a)/2 |V|^2 + Re(conj(V) D) holds exactly (C = p + a, D as in B3), so Y^C W rises
   wherever the right side is positive. Kept miss: at p = 2, a = 1.8 the right side goes negative near y = 9 while W
   itself stays positive, so the energy is not monotone there and does not prove the winding.
B6 the root-factor route: multiplying the weight by (t - z) keeps the winding one way when Re z <= 1/2 and can break it
   when Re z > 1/2; the roots of h(t) = (1 - t^p)/(1 - t) have Re <= 1/2 for whole-number p up to 6 (one crosses at
   p = 7); and multiplying the model weight by h's roots one at a time (p = 5, a = 3) keeps the winding one way at
   every stage. This is the numerical side of the Gauss-Lucas proof for whole-number p <= 6 and whole-number a <= p.
B7 kept miss: a rising multiplier is not enough. Beta(3,2) times a sharp doubling (width 0.005) has zeros in Re w > 0;
   a smooth doubling (width 0.1) and h itself have none.
B8 the step down in a: Phi_a = (w Phi_(a+1)' + (a + 1) p Phi_(a+1))/(a p) for the transforms of the real slope weights
   (exact), and w P' + K P keeps every zero of P in the closed left half-plane when K > 0 (Gauss-Lucas with the extra
   term K/w), so a one-way winding at a + 1 gives it at a. Only the top strip p - 1 < a <= p is left.
B9 fractional a, what was tried: (i) smooth weights in the class times a fractional power of a good root factor kept
   the winding one way in every random test; (ii) a square root of (t + 1) can't be fitted by products of allowed
   root factors (the error stalls near 0.008 however many roots), so the whole-number proof can't be stretched;
   (iii) kept miss: the ratio of real to model moments is not a Polya-Schur multiplier sequence (a Jensen polynomial
   has non-real roots already at degree 3 for p = 3, a = 2, a case the root-factor proof covers).
B10 the helix comparison (Brennan's idea, Dec 9): read the real transform and a model transform on the axis as two
   helices and compare them (symmetric Rouche: equal zero counts in Re w > 0 if the ratio never points along the
   negative real axis). Kept miss: the same-a model helix turns more than half a turn from the real one near a = p.
   A retuned model, t^(A-1) (1 - t)^(B-1) with A larger and B just under a, stays under half a turn at a = p for
   p = 5, 8, 13. A numerical certificate for each p, not yet one proof for the whole range.
B11 one formula (Dec 10): write the real transform as (1/p) int_0^1 (1 - x)^(a-1) exp(w x^(1/p)) dx and replace
   x^(1/p) by its first-order form 1 + (log x)/p. That gives K(w) = e^w Gamma(a) Gamma(1 + w/p)/(p Gamma(1 + a + w/p)),
   whose zeros are all at w = -p(1 + a + k), far in the left half-plane. Its far-out terms match the real ones exactly,
   and the real helix stays well under half a turn from it across the top strip (numerical; far out by exact series).
   Not yet proved: the half-turn bound for all p at once."""
import numpy as np
from scipy.special import roots_jacobi
from scipy.integrate import quad

def h(t, p):
    t = np.asarray(t, float); out = np.full_like(t, float(p)); m = t < 1 - 1e-12
    out[m] = (1 - t[m]**p)/(1 - t[m]); return out

def rule(p, a, real=True, n=1200):
    x, wt = roots_jacobi(n, a - 1, p - 1); t = (1 + x)/2; wt = wt/2**(a + p - 1)
    if real: wt = wt*h(t, p)**(a - 1)
    return t, wt

def turning(p, a, Y, real=True):
    t, wt = rule(p, a, real); s = t - 0.5
    E = np.exp(1j*np.outer(Y, s)); V = E @ wt; dV = (E*(1j*s)) @ wt
    return np.imag(np.conj(V)*dV)/np.abs(V)**2

Y = np.linspace(1e-3, 400, 40000)
ok1 = True
for p in [1.5, 2, 2.5, 3, 4, 5]:
    for a in sorted({0.3, 0.7, 1.0, (1 + p)/2, p - 0.1, float(p)}):
        if a > p: continue
        mn = turning(p, a, Y).min(); ok1 &= mn > 0
        print(f"B1 p = {p}, a = {a:.2f}: least turning speed on the axis = {mn:.3g}", flush=True)
print(f"B1 the boundary helix winds one way for a <= p: {'PASS' if ok1 else 'FAIL'}")

ok2 = True
for p, a in [(2, 3.0), (3, 4.0), (2, 2.5)]:
    T = turning(p, a, Y); neg = T < 0; ok2 &= bool(neg.any())
    print(f"B2 p = {p}, a = {a}: winding reverses first at y = {Y[neg.argmax()]:.1f}" if neg.any() else f"B2 p = {p}, a = {a}: no reversal up to 400")
print(f"B2 past the cutoff the winding reverses: {'PASS' if ok2 else 'FAIL'}")

# B3: slope of the model energy for the real weight. E'/(y P e |u|^2) = x r/2 + (p - a)/2 + S, with
# S = Im(conj(u) w D)/(Im w |u|^2), D = int delta c e^(w t), delta = tau_real - tau_model = (a-1) t (1 - p t^(p-1)/h).
def energy_slope(p, a, W):
    t, wt = rule(p, a); d = (a - 1)*t*(1 - p*t**(p - 1)/h(t, p))
    E = np.exp(np.outer(W, t)); U = E @ wt; D = E @ (wt*d)
    S = np.imag(np.conj(U)*W*D)/(W.imag*np.abs(U)**2)
    return W.real/2 + (p - a)/2 + S       # r = 1 at the point W itself
W = 0.05 + 1j*np.linspace(0.1, 30, 3000)
mn3 = energy_slope(2, 2.0, W).min()
print(f"B3 model energy on the real weight, p = 2, a = 2, Re w = 0.05: least slope = {mn3:.3g}")
print(f"B3 the model's energy does not carry over (slope goes negative): {'PASS' if mn3 < 0 else 'FAIL'}")

def mfun(p, a, d):
    c = lambda t: 0.0 if t >= 1 else t**(p - 1)*(1 - t**p)**(a - 1)
    return quad(lambda s: (2*s + d - 1)*c(s)*c(s + d), 0, 1 - d, limit=200)[0]
D = np.linspace(0, 0.3, 61); M = np.array([mfun(2, 2.0, d) for d in D]); d2 = np.diff(M, 2)
ok4 = M.min() > 0 and np.diff(M).max() < 0 and d2.min() < 0
print(f"B4 m(d) for p = 2, a = 2: positive {M.min() > 0}, decreasing {np.diff(M).max() < 0}, convex {d2.min() >= 0}")
print(f"B4 Polya's convexity test does not apply: {'PASS' if ok4 else 'FAIL'}")

def axis_parts(p, a, Yv):
    t, wt = rule(p, a); s = t - 0.5; d = (a - 1)*t*(1 - p*t**(p - 1)/h(t, p))
    E = np.exp(1j*np.outer(Yv, s)); V = E @ wt; dV = (E*(1j*s)) @ wt; D = E @ (wt*d)
    return V, np.imag(np.conj(V)*dV), (p - a)/2*np.abs(V)**2 + np.real(np.conj(V)*D)
err = 0.0
for p, a in [(2, 1.5), (3, 2.0), (2.5, 0.6)]:
    Yv = np.array([0.7, 3.1, 9.5, 27.0]); hY = 1e-5; C = p + a
    V, Wv, R = axis_parts(p, a, Yv); dW = (axis_parts(p, a, Yv + hY)[1] - axis_parts(p, a, Yv - hY)[1])/(2*hY)
    err = max(err, np.max(np.abs(Yv*dW + C*Wv - R))/np.abs(R).max())
Yv = np.linspace(0.01, 30, 6000); V, Wv, R = axis_parts(2, 1.8, Yv)
ok5 = err < 1e-8 and R.min() < 0 and Wv.min() > 0
print(f"B5 identity error {err:.1e}; p = 2, a = 1.8: right side least {R.min():.3g} at y = {Yv[R.argmin()]:.1f}, W least {Wv.min():.3g}")
print(f"B5 the axis energy holds exactly but is not monotone near the edge: {'PASS' if ok5 else 'FAIL'}")
def turning_w(t, wt, Y):
    s = t - 0.5; E = np.exp(1j*np.outer(Y, s)); V = E @ wt; dV = (E*(1j*s)) @ wt
    return np.imag(np.conj(V)*dV)/np.abs(V)**2
Y6 = np.concatenate([np.linspace(1e-3, 60, 6000), np.linspace(60, 400, 6000)])
tb, wb = rule(3, 2, real=False)          # Beta(3,2): weight t^2 (1 - t)
inside = [0.4 + 0.3j, 0.5 + 0.8j, -1 + 2j, 0.5 + 0.05j]; outside = [0.8 + 0.3j, 0.95 + 0.1j]
mi = [turning_w(tb, wb*(tb - z), Y6).min() for z in inside]; mo = [turning_w(tb, wb*(tb - z), Y6).min() for z in outside]
print("B6 Beta(3,2) times (t - z), least winding speed: " + ", ".join(f"z = {z}: {m:.3g}" for z, m in zip(inside + outside, mi + mo)))
reroot = {p: max(np.cos(2*np.pi*k/p) for k in range(1, p)) for p in range(2, 10)}
print("B6 largest Re of a root of h, whole-number p: " + ", ".join(f"p = {p}: {r:.3f}" for p, r in reroot.items()))
tm, wm = rule(5, 3, real=False); roots = [np.exp(2j*np.pi*k/5) for k in range(1, 5)]*2; stages = []; wcur = wm.astype(complex)
for z in roots:
    wcur = wcur*(tm - z); stages.append(turning_w(tm, wcur, Y6).min())
print("B6 p = 5, a = 3, model times h's roots one at a time, least speed per stage: " + ", ".join(f"{m:.3g}" for m in stages))
ok6 = min(mi) > 0 and max(mo) < 0 and all(reroot[p] <= 0.5 + 1e-12 for p in range(2, 7)) and reroot[7] > 0.5 and min(stages) > 0
print(f"B6 root factors with Re z <= 1/2 keep the winding one way, and h's roots qualify for p <= 6: {'PASS' if ok6 else 'FAIL'}")

def wind(f, R, Yb, n):
    u = np.linspace(0, 1, n)
    path = np.concatenate([0.01 + (R - 0.01)*u - 1j*Yb, R + 1j*(-Yb + 2*Yb*u), R - (R - 0.01)*u + 1j*Yb, 0.01 + 1j*(Yb - 2*Yb*u)])
    v = np.array([f(w) for w in path]); return int(round(float(np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi))))
sig = lambda u: 1/(1 + np.exp(-u))
tb2, wb2 = rule(3, 2, real=False, n=2000)
Phi = lambda m: (lambda z: np.exp(z*tb2) @ (wb2*m(tb2)))
z_sharp = wind(Phi(lambda t: 1 + sig((t - 0.5)/0.005)), 40, 150, 20000)
z_smooth = wind(Phi(lambda t: 1 + sig((t - 0.5)/0.1)), 40, 150, 20000)
z_h = wind(Phi(lambda t: 1 + t + t*t), 40, 150, 20000)
print(f"B7 zeros of Beta(3,2) x multiplier in 0 < Re w < 40, |Im w| < 150: sharp doubling {z_sharp}, smooth doubling {z_smooth}, h for p = 3 {z_h}")
ok7 = z_sharp > 0 and z_smooth == 0 and z_h == 0
print(f"B7 rising is not enough, the multiplier must rise gently: {'PASS' if ok7 else 'FAIL'}")
def Phi_axis(p, a, Yv, n=1500):
    t, wt = rule(p, a, n=n); E = np.exp(np.outer(1j*Yv, t)); return E @ wt, (E*t) @ wt
err8 = 0.0
for p, a in [(2, 0.7), (3, 1.4), (4.5, 2.2), (7, 5.5)]:
    Yv = np.array([0.5, 3.0, 11.0, 37.0]); Wv = 1j*Yv
    P1, dP1 = Phi_axis(p, a + 1, Yv); P0, _ = Phi_axis(p, a, Yv)
    err8 = max(err8, np.max(np.abs((Wv*dP1 + (a + 1)*p*P1)/(a*p) - P0))/np.abs(P0).max())
rng8 = np.random.default_rng(3); okgl = True
for _ in range(300):
    z = -rng8.uniform(0, 3, 6) + 1j*rng8.normal(0, 3, 6); K = rng8.uniform(0.01, 10)
    P = np.poly(z); Q = np.polyadd(np.polymul([1, 0], np.polyder(P)), K*P)
    okgl &= np.roots(Q).real.max() <= 1e-9
ok8 = err8 < 1e-8 and okgl
print(f"B8 step-down identity error {err8:.1e}; w P' + K P keeps zeros in Re <= 0 in 300 random tests: {okgl}")
print(f"B8 a one-way winding at a + 1 gives it at a: {'PASS' if ok8 else 'FAIL'}")

rng9 = np.random.default_rng(1); Y9 = np.concatenate([np.linspace(1e-3, 40, 2500), np.linspace(40, 300, 2500)]); low = 1.0
for _ in range(60):
    A = rng9.uniform(1.2, 6); B = rng9.uniform(0.3, A); x, w = roots_jacobi(700, B - 1, A - 1); t = (1 + x)/2; w = w/2**(A + B - 1)
    for _ in range(rng9.integers(0, 3)):
        z = complex(rng9.uniform(-2, 0.5), rng9.uniform(0.02, 2)); w = w*np.abs(t - z)**2
    g = np.abs(t - complex(rng9.uniform(-3, 0.5), rng9.uniform(0.01, 2)))**2 if rng9.integers(0, 2) else t + rng9.uniform(0.01, 3)
    for beta in [0.3, 0.7]:
        low = min(low, turning_w(t, w*g**beta, Y9).min())
from scipy.optimize import minimize
tt = np.linspace(0, 1, 201); tgt = 0.5*np.log(tt + 1)
def fiterr(n, seed):
    r = np.random.default_rng(seed); best = 9
    for _ in range(12):
        def f(x):
            z = 0.5 - np.exp(np.clip(x[:n], -20, 20)) + 1j*x[n:]; res = np.sum(np.log(np.abs(tt[:, None] - z[None, :])), 1) - tgt
            return np.sqrt(np.mean((res - res.mean())**2))
        x = minimize(f, np.concatenate([r.normal(0, 1.5, n), r.normal(0, 2, n)]), method='BFGS').x
        z = 0.5 - np.exp(np.clip(x[:n], -20, 20)) + 1j*x[n:]; res = np.sum(np.log(np.abs(tt[:, None] - z[None, :])), 1) - tgt
        best = min(best, (res.max() - res.min())/2)
    return best
fe = [fiterr(n, n) for n in (1, 4, 8)]
import mpmath as mp
mp.mp.dps = 50
lam = lambda n, p, a: mp.gamma(1 + mp.mpf(n)/p)*mp.gamma(n + p + a)/(p*mp.gamma(1 + a + mp.mpf(n)/p)*mp.gamma(n + p))
L = [lam(n, 3, 2) for n in range(4)]; jr = mp.polyroots([mp.binomial(3, j)*L[j] for j in range(4)][::-1])
jim = max(abs(mp.im(z)) for z in jr)
ok9 = low > 0 and min(fe) > 0.005 and max(fe) - min(fe) < 0.002 and jim > 1e-3
print(f"B9 (i) least winding speed, 120 fractional-power tests: {low:.3g}; (ii) fit error with 1, 4, 8 roots: " + ", ".join(f"{e:.4f}" for e in fe) + f"; (iii) degree-3 Jensen polynomial, p = 3, a = 2: largest |Im| of a root {float(jim):.3g}")
print(f"B9 fractional powers hold in tests but are out of the root-factor proof's reach: {'PASS' if ok9 else 'FAIL'}")
def helix_turn(p, a, A, B, Ymax, n=1500):
    x, w = roots_jacobi(n, B - 1, A - 1); t = (1 + x)/2
    lh = np.where(t < 1 - 1e-12, np.log(np.maximum(1 - t**p, 1e-300)) - np.log(np.maximum(1 - t, 1e-300)), np.log(p))
    lr = (p - A)*np.log(t) + (a - B)*np.log(np.maximum(1 - t, 1e-300)) + (a - 1)*lh
    wr = w*np.exp(lr - lr.max())
    Yh = np.linspace(0, Ymax, int(Ymax*150)); E = np.exp(1j*np.outer(Yh, t))
    return np.abs(np.unwrap(np.angle((E @ wr)/(E @ w)))).max()/(2*np.pi)
same = [helix_turn(p, a, p, a, 15*p) for p, a in [(3, 1.8), (5, 4.95), (8, 8)]]
tuned = [helix_turn(p, p, A, p - 0.3 if p > 9 else p - 0.5, 15*p) for p, A in [(5, 8), (8, 24), (13, 65)]]
ok10 = same[0] < 0.5 and same[1] > 0.5 and same[2] > 0.5 and max(tuned) < 0.5
print("B10 most the real helix turns from the model helix, in turns (Rouche needs < 0.5): same-a model, p = 3 a = 1.8 / p = 5 a = 4.95 / p = 8 a = 8: " + ", ".join(f"{v:.3f}" for v in same) + "; retuned model at a = p, p = 5 / 8 / 13: " + ", ".join(f"{v:.3f}" for v in tuned))
print(f"B10 the same-a model helix fails near a = p, a retuned one passes: {'PASS' if ok10 else 'FAIL'}")
from scipy.special import loggamma
def gamma_helix_turn(p, a, Ymax, n=2500):
    x, w = roots_jacobi(n, a - 1, p - 1); t = (1 + x)/2; w = w/2**(a + p - 1)
    lh = np.where(t < 1 - 1e-12, np.log(np.maximum(1 - t**p, 1e-300)) - np.log(np.maximum(1 - t, 1e-300)), np.log(p))
    w = w*np.exp((a - 1)*lh)
    Yg = np.linspace(0, Ymax, int(Ymax*60)); u = 1j*Yg/p
    Kg = np.exp(1j*Yg + loggamma(a) + loggamma(1 + u) - loggamma(1 + a + u))/p
    r = np.concatenate([np.exp(1j*np.outer(Yg[i:i + 2000], t)) @ w for i in range(0, len(Yg), 2000)])/Kg
    return np.abs(np.unwrap(np.angle(r))).max()/(2*np.pi)
cases11 = [(p, a) for p in (1.05, 1.5, 2, 3, 5, 8.5, 13, 20) for a in (max(p - 1, 0) + 0.02*min(1, p), max(p - 1, 0) + 0.5*min(1, p), p)]
g11 = [gamma_helix_turn(p, a, max(100, 20*p)) for p, a in cases11]
import mpmath as mp
def gamma_ratio_far(p, a, y):
    mp.mp.dps = int(y/2) + 60; p, a, w = mp.mpf(p), mp.mpf(a), 1j*mp.mpf(y); term, s, k = mp.mpf(1), mp.mpc(0), 0
    while True:
        tk = term*mp.exp(mp.loggamma((k + p)/p) + mp.loggamma(a) - mp.loggamma((k + p)/p + a))/p; s += tk
        if k > 3*y + 50 and abs(tk) < mp.mpf(10)**(-40)*abs(s): break
        k += 1; term = term*w/k
    v = complex(s/(mp.exp(w + mp.loggamma(a) + mp.loggamma(1 + w/p) - mp.loggamma(1 + a + w/p))/p)); mp.mp.dps = 50; return v
far11 = gamma_ratio_far(25, 25, 1000)
ok11 = max(g11) < 0.3 and far11.real > 0 and abs(np.angle(far11)) < 0.25*np.pi
print(f"B11 the Gamma comparison helix e^w Gamma(a) Gamma(1 + w/p)/(p Gamma(1 + a + w/p)), {len(cases11)} cases in the top strip, 1.05 <= p <= 20, y <= 20p: most the real helix turns from it {max(g11):.3f} turn; far out, p = a = 25, y = 1000 (exact series): ratio {far11.real:.3f}{far11.imag:+.3f}i")
print(f"B11 one closed-form comparison helix stays well under half a turn across the top strip: {'PASS' if ok11 else 'FAIL'}")
print(f"{int(ok1) + int(ok2) + int(mn3 < 0) + int(ok4) + int(ok5) + int(ok6) + int(ok7) + int(ok8) + int(ok9) + int(ok10) + int(ok11)} of 11 pass")
