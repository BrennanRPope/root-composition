"""N3 follow-up (Dec 11, 2026): two facts about the slope-matched Kummer model, toward proving its leash.

Same set-up as kummer_leash.py: c(t) = t^(p-1)(1 - t^p)^(a-1), m(t) = t^(A-1)(1 - t)^(a-1), A = 1 + (p - 1)(a + 1)/2.

D1 (proved by hand; checked here) the weight ratio h = c/m is monotone: decreasing for a > 1, increasing for a < 1,
   with h'(1) = 0 and h(1) = p^(a-1). Proof: d log h / d log t = (a - 1)(L'(x) - (p - 1)/2), x = log t, where
   L(x) = log(1 - e^(p x)) - log(1 - e^x). L is convex: L'' = 1/(4 sinh^2(u/2)) - p^2/(4 sinh^2(p u/2)), u = -x > 0,
   which is >= 0 because sinh(z)/z increases. So L' rises to its value (p - 1)/2 at t = 1 and stays below it.
D2 (numerical) the plain leash |F - g M| < g |M| with g = h(1) = p^(a-1) holds on the imaginary axis for the whole
   strip p - 1 < a <= p up to p = 5, and fails from p = 5.5 (kept miss). From p = 3 the tightest point is w = 0,
   where |R - g|/g = R(0)/g - 1 is an explicit Gamma ratio: R(0) = B(1, a)/(p B(A, a)).
   Below p = 3 the tightest point is in the middle of the axis or far out (radius tends to p^(1-p) at a = p).
Floating point on 0 <= Im w <= 400 (kummer_leash.py's grids). Not a proof of the leash."""
import numpy as np, contextlib, io
from scipy.special import beta
with contextlib.redirect_stdout(io.StringIO()):
    import kummer_leash as K

print("D1 h = c/m monotone, h'(1) = 0")
d1 = True
t = np.linspace(1e-4, 1 - 1e-6, 20001)
for p in [1.2, 2, 3, 4, 8, 20]:
    for a in [p - 0.99, p - 0.5, float(p)]:
        A = K.A_formula(p, a); lh = (p - A)*np.log(t) + (a - 1)*np.log((1 - t**p)/(1 - t))
        ok = bool(np.all(np.sign(1 - a)*np.diff(lh) >= -1e-12)); d1 &= ok
        print(f"  p = {p:>4}, a = {a:5.2f}: {'increasing' if a < 1 else 'decreasing'} {ok}")

print("D2 plain leash around g = p^(a-1): largest |R/g - 1| on the axis (must stay below 1)")
W = 1j*np.linspace(0, 400, 8001); worst = {}
for p in [1.01, 1.1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6]:
    row = []
    for a in [p - 0.99, p - 0.5, p - 0.1, float(p)]:
        A = K.A_formula(p, a); R = K.ratio(p, a, A, a, W); R0 = (beta(1, a)/p)/beta(A, a); R = R/R[0]*R0
        g = p**(a - 1); d = np.abs(R/g - 1); worst[p] = max(worst.get(p, 0), d.max())
        row.append(f"a = {a:4.2f}: {d.max():.3f} at Im w = {abs(W[d.argmax()]):.1f}")
    print(f"  p = {p:>4}: " + "; ".join(row), flush=True)
d2 = all(worst[p] < 1 for p in worst if p <= 5) and worst[5.5] > 1 and worst[6] > 1
for name, ok in [("D1 the weight ratio c/m is monotone with zero slope at t = 1", d1),
                 ("D2 the plain leash around p^(a-1) holds to p = 5 and fails from 5.5 (kept miss)", d2)]:
    print(f"{name}: {'PASS' if ok else 'FAIL'}")
print(f"{sum([d1, d2])} of 2 pass")
