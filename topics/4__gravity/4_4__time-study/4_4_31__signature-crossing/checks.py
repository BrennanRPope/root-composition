"""Checks for 4.4.31: one chain composed across the elliptic-to-hyperbolic line (Delta = k^2 - 4d changes sign).

The state of a chain is the pair (re, im) = re + im*eps (page 0.1.9). One step with element a on dials (k, d)
multiplies it by 1 + a*eps in the number system eps^2 = k*eps - d:
    re' = re - d*a*im,   im' = im + a*re + k*a*im.
Here the dials may change from step to step, so one chain can cross from elliptic turns (Delta < 0) to hyperbolic turns (Delta > 0).
Exact checks use sympy (rational arithmetic); the continuum and Airy comparisons use mpmath.
"""
import json
from fractions import Fraction as Fr
import sympy as sp
import mpmath as mp

results, passed = [], 0


def check(tag, ok, note):
    global passed
    passed += bool(ok)
    results.append((tag, bool(ok), note))
    print(f"{tag}: {'pass' if ok else 'FAIL'}  {note}")


k, d, a, b, c = sp.symbols('k d a b c')
Delta = k**2 - 4*d
N = lambda kk, dd, x: 1 + kk*x + dd*x**2          # the generator 1 + kx + dx^2, the step's norm
T = lambda kk, dd, x: sp.Matrix([[1, -dd*x], [x, 1 + kk*x]])   # the step on the column (re, im)

# C1. The kind of a step is one global expression: trace^2 - 4 det = a^2 * Delta.
M = T(k, d, a)
check("C1", sp.expand(M.trace()**2 - 4*M.det() - a**2*Delta) == 0 and sp.expand(M.det() - N(k, d, a)) == 0,
      "one step: det = 1 + ka + da^2 and trace^2 - 4 det = a^2 (k^2 - 4d); the sign of Delta alone picks an elliptic, parabolic or hyperbolic turn")

# C2. Completing the square: 4d N(a) = (2da + k)^2 - Delta. On the elliptic side (Delta < 0, hence d > 0) N(a) > 0 for every a:
#     an elliptic step can never stop the chain. On the hyperbolic side N vanishes at exactly the two null slopes.
check("C2", sp.expand(4*d*N(k, d, a) - ((2*d*a + k)**2 - Delta)) == 0,
      "4d(1 + ka + da^2) = (2da + k)^2 - Delta: elliptic steps never hit a wall; hyperbolic steps only at the two null slopes")

# C3. The chain's size is the product of the steps' norms, whatever dials each step uses (dials may differ per step).
k1, d1, k2, d2, k3, d3 = sp.symbols('k1 d1 k2 d2 k3 d3')
P = T(k1, d1, a) * T(k2, d2, b) * T(k3, d3, c)
check("C3", sp.expand(P.det() - N(k1, d1, a)*N(k2, d2, b)*N(k3, d3, c)) == 0,
      "det of a 3-step chain with three different dials = product of the three norms: crossing Delta = 0 changes nothing here")

# C4. Same dial for both steps: the kind is kept (closure), Delta * (a o b)^2.
P2 = T(k, d, a) * T(k, d, b)
check("C4", sp.expand(P2.trace()**2 - 4*P2.det() - Delta*(a + b + k*a*b)**2) == 0,
      "two steps on one dial: trace^2 - 4 det = Delta (a o b)^2, the plane law's numerator")

# C5. Hyperbolic side, centred dial (k = 0, d <= 0, a >= 0): the step maps the closed positive quadrant into itself.
#     All four matrix entries are >= 0, so a state that has entered the cone between the null directions stays.
m_, s_ = sp.symbols('m s', nonnegative=True)      # d = -m <= 0, a = s >= 0
ok5 = all(sp.sympify(e).is_nonnegative for e in T(0, -m_, s_))
check("C5", ok5, "k = 0, d <= 0, a >= 0: entries 1, -da, a, 1 are all >= 0, so the positive quadrant is kept: no more winding")


def run_chain(steps, a_step, d_of, re0, im0, k_of=lambda t: 0):
    """Exact rational chain; returns the list of states and the step times."""
    re, im = Fr(re0), Fr(im0)
    out = [(re, im)]
    for n in range(steps):
        t = n * a_step
        kk, dd = k_of(t), d_of(t)
        re, im = re - dd*a_step*im, im + a_step*re + kk*a_step*im
        out.append((re, im))
    return out


def sign_changes(xs):
    s = [x for x in xs if x != 0]
    return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))


# C6. A chain that slides from elliptic to hyperbolic turns: d(t) = 1 - t/L, crossing at t = L. Exact rationals.
#     The state never blows up, it winds on the elliptic side, and past the crossing the slope changes sign at most once more.
a_step = Fr(1, 50)
worst_after = 0
finite = True
cases = []
for L in (2, 5, 10):
    for (r0, i0) in ((1, 0), (0, 1), (1, 1), (3, -2), (-1, 2)):
        steps = int(2*L / a_step)
        st = run_chain(steps, a_step, lambda t: 1 - t/L, r0, i0)
        cross = int(L / a_step)
        before = sign_changes([s[0] for s in st[:cross + 1]])
        after = sign_changes([s[0] for s in st[cross:]])
        worst_after = max(worst_after, after)
        finite &= all(s != (0, 0) for s in st)
        cases.append((L, (r0, i0), before, after))
check("C6", finite and worst_after <= 1,
      f"15 exact chains slid through Delta = 0: state never (0,0); windings before the crossing {sorted(set(c[2] for c in cases))}, "
      f"sign changes of the slope after it at most {worst_after}")

# C7. Continuum: with d(t) = -g t the pair obeys im'' = g t im, Airy's equation. The exact chain matches Ai/Bi as a -> 0.
mp.mp.dps = 30
g = mp.mpf(1)
def airy_fit_error(a_step, T0=-8, T1=1.5):
    # start on the elliptic side (d = -g t > 0 for t < 0) with Ai's own values, so the exact solution is Ai(g^(1/3) t)
    s = g**(mp.mpf(1)/3)
    im, re = mp.airyai(s*T0), s*mp.airyai(s*T0, derivative=1)
    t, worst = mp.mpf(T0), mp.mpf(0)
    h = mp.mpf(a_step)
    while t < T1:
        dd = -g*t
        re, im = re - dd*h*im, im + h*re          # exactly the chain's step (k = 0)
        t += h
        worst = max(worst, abs(im - mp.airyai(s*t)))
    return worst
e1, e2 = airy_fit_error(0.01), airy_fit_error(0.0025)
check("C7", e2 < e1/3,
      f"chain vs Ai across the crossing: max error {mp.nstr(e1, 3)} at a = 0.01, {mp.nstr(e2, 3)} at a = 0.0025 (first order: a quarter of the step, about a quarter of the error)")

# C8. What sits at the crossing: the turn-side phase zeta = (2/3) x^(3/2) is finite at the crossing, and the decaying
#     (hyperbolic-side) solution leaves the crossing an eighth of a full turn (pi/4) ahead: Ai(-x) ~ x^(-1/4) sin(zeta + pi/4)/sqrt(pi).
#     Known: the Airy connection formula (Jeffreys 1924, Kramers 1926; Maslov index 1/2 per turning point).
x = mp.mpf(400)
zeta = mp.mpf(2)/3 * x**mp.mpf(1.5)
lhs = mp.airyai(-x) * mp.sqrt(mp.pi) * x**mp.mpf(0.25)
rhs = mp.sin(zeta + mp.pi/4)
zeros = [mp.airyai(-mp.findroot(lambda y: mp.airyai(-y), (3*mp.pi/8*(4*n - 1))**(mp.mpf(2)/3))) for n in (1, 2, 3)]
zz = [mp.findroot(lambda y: mp.airyai(-y), (3*mp.pi/8*(4*n - 1))**(mp.mpf(2)/3)) for n in range(1, 21)]
zeta_n = [mp.mpf(2)/3*z**mp.mpf(1.5) for z in zz]
offsets = [zn/mp.pi - n for n, zn in zip(range(1, 21), zeta_n)]
check("C8", abs(lhs - rhs) < 1e-3 and abs(offsets[-1] + mp.mpf(0.25)) < 1e-3,
      f"connection formula holds to {mp.nstr(abs(lhs - rhs), 2)} at x = 400; n-th winding at phase (n - {mp.nstr(-offsets[-1], 4)})·pi -> (n - 1/4)·pi")

# C9. The chain's own offsets: start on the hyperbolic side with the decaying pair and run toward the elliptic side; count
#     the turn-side windings against the phase zeta/pi. The offset tends to -1/4 at first order, as forward Euler must.
def discrete_offset(a_step, X=30.0):
    # run backwards in t from t = +4 (hyperbolic side) with Ai's values, i.e. the decaying solution, to t = -X
    h = mp.mpf(a_step)
    t = mp.mpf(4)
    im, re = mp.airyai(t), mp.airyai(t, derivative=1)
    n_zero, last = 0, im
    zeros_t = []
    while t > -X:
        dd = -t
        # the chain's step run backwards (element -h), the undo direction of the same chain
        re, im_new = re + dd*h*im, im - h*re
        t -= h
        if (im_new > 0) != (last > 0):
            n_zero += 1
            zeros_t.append(t)
        im = last = im_new
    z = zeros_t[-1]
    return mp.mpf(2)/3 * (-z)**mp.mpf(1.5) / mp.pi - len(zeros_t)
o1, o2 = discrete_offset(0.01), discrete_offset(0.0025)
check("C9", abs(o2 + mp.mpf(0.25)) < abs(o1 + mp.mpf(0.25)) + 1e-9 and abs(o2 + mp.mpf(0.25)) < 0.02,
      f"chain's own step: n-th winding at phase (n {mp.nstr(o1, 4)})·pi at a = 0.01, (n {mp.nstr(o2, 4)})·pi at a = 0.0025; converging to -1/4 at first order (the chain is forward Euler for Airy)")

# C10. The simplest quantum-cosmology model has this crossing. de Sitter minisuperspace (units with the constant set to 1):
#      psi'' = (a^2 - H^2 a^4) psi. Read as a chain, d(a) = H^2 a^4 - a^2: the dial crosses Delta = 0 once, at a = 1/H
#      (a simple crossing: d'(1/H) = 2/H != 0), elliptic for a > 1/H (Lorentzian, oscillating) and hyperbolic for a < 1/H (Euclidean).
#      Known: Hartle-Hawking 1983, Vilenkin 1982-84; the Airy form near a = 1/H is textbook.
A, H = sp.symbols('A H', positive=True)
dA = H**2*A**4 - A**2
roots = sp.solve(sp.Eq(dA, 0), A)
check("C10", roots == [1/H] and sp.simplify(sp.diff(dA, A).subs(A, 1/H) - 2/H) == 0,
      "de Sitter minisuperspace: dial d(R) = H^2 R^4 - R^2 (R the scale factor) crosses zero for R > 0 only at R = 1/H, with slope 2/H (a simple turning point)")

print(f"\n{passed} of {len(results)} pass")
json.dump({"passed": passed, "total": len(results), "cases_C6": [[L, list(s), bf, af] for L, s, bf, af in cases],
           "C7_err": [float(e1), float(e2)], "C9_offset": [float(o1), float(o2)]},
          open("results.json", "w"), indent=1)
