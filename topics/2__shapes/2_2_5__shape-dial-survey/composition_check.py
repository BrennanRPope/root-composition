"""N3, composition count: does composing -x^p with itself a times explain the Lee-Yang cutoff a <= p?

Asked for by Brennan, Dec 8, 2026 (math channel): "Let's test it."

G_a(s) = int_0^1 (1 - x^p)^a cos(s x) dx.  On dial k = 1, (1 - x^p)^a = 1 + (-x^p composed with itself a times).

Checks (all with python-flint ball arithmetic unless said otherwise):
  Q1  one composition = one averaging: G_{a+1}(s) = (kappa-1) s^-kappa int_0^s r^(kappa-1) G_a(r) dr,
      kappa = (a+1)p + 1; on Taylor coefficients in u = s^2 it multiplies the n-th one by (a+1)p/(2n+kappa).
      And G_0 = sin(s)/s for every p.
  Q2  Polya-Schur: the step down (multiply by n + beta) is a multiplier sequence; the step up (divide by
      n + beta) is not, for any beta > 0.  So no composition step keeps real zeros on its own.
  Q3  the mechanism: each composition lowers the oscillating rim wave by one power of s, and leaves the
      one-signed centre term at s^-(p+1) (its size grows by (a+1)/a per step).  Measured slopes at p = 3, 2.5;
      no centre term at even p = 4.
  Q4  the cutoff is at a = p exactly, not at a whole number of compositions: first a where a zero in |s| < R
      leaves the line, for several p and R; it falls toward p as R grows.  Even p: none leave.
  Q5  the family's own counterexample: one composition takes a real-rooted G (p = 1.5, a = 1) to one with
      zeros off the line (a = 2).
  Q6  Cayley-Dickson: is a doubling step a composition step at some k?  Exact fractions.
  Q7  polish: off-line zeros refined by Newton on the series; G against scipy quadrature at 4 points.
"""
import json, math, time, itertools, random
from fractions import Fraction as Fr

import flint
from flint import arb, acb, acb_poly, ctx
import numpy as np
from scipy import integrate
from scipy.optimize import brentq

T0 = time.time()
ctx.prec = 1200
results = {}
lines = []


def out(s=""):
    print(s, flush=True)
    lines.append(s)


# ---------------------------------------------------------------- the family
def coeffs(p, a, N):
    """Taylor coefficients of G_a in u = s^2: c_n = (-1)^n m_{2n} / (2n)!, m_j = B((j+1)/p, a+1)/p."""
    p = arb(p); a = arb(a)
    c = []
    for n in range(N):
        x = arb(2 * n + 1) / p
        m = x.gamma() * (a + 1).gamma() / (x + a + 1).gamma() / p
        c.append((-1) ** n * m / arb(2 * n + 1).gamma())
    return c


def nterms(R):
    return int(1.6 * R) + 40


def G_real(c, s):
    u = arb(s) ** 2
    acc = arb(0)
    for cn in reversed(c):
        acc = acc * u + cn
    return acc


def zeros(p, a, R):
    """Zeros of G_a with Re s > 0 and |s| < R (roots of the truncated series in u, ball arithmetic)."""
    c = coeffs(p, a, nterms(R))
    out_ = []
    for u in acb_poly(c).roots():
        s = u.sqrt()
        z = complex(float(s.real.mid()), float(s.imag.mid()))
        if z.real < 0:
            z = -z
        if abs(z) < R:
            out_.append(z)
    return sorted(out_, key=abs)


def offline(z, tol=1e-8):
    return [w for w in z if abs(w.imag) > tol]


# ---------------------------------------------------------------- Q1
out("Q1  one composition = one averaging (exact Beta step, 300-digit balls)")
worst = 0.0
for p, a in [(1.5, 0), (1.5, 0.7), (3, 1), (3, 2.4), (5, 3), (2.5, 1.25)]:
    c0 = coeffs(p, a, 40); c1 = coeffs(p, a + 1, 40)
    kap = arb(a + 1) * arb(p) + 1
    for n in range(40):
        pred = c0[n] * (arb(a + 1) * arb(p)) / (2 * n + kap)
        gap = abs(float(((c1[n] - pred) / c1[n]).mid()))
        worst = max(worst, gap)
sinc_gap = 0.0
for p in (1.25, 1.5, 3, 7.5):
    c = coeffs(p, 0, 40)
    for n in range(40):
        exact = arb((-1) ** n) / arb(2 * n + 1).gamma() / (2 * n + 1)   # sin(s)/s
        sinc_gap = max(sinc_gap, abs(float(((c[n] - exact) / exact).mid())))
q1 = worst < 1e-300 and sinc_gap < 1e-300
out(f"    step ratio gap {worst:.1e}; G_0 = sin(s)/s at p = 1.25, 1.5, 3, 7.5: gap {sinc_gap:.1e}  -> {'PASS' if q1 else 'FAIL'}")
results["Q1"] = {"pass": q1, "step_gap": worst, "sinc_gap": sinc_gap}

# ---------------------------------------------------------------- Q2
out("Q2  Polya-Schur: step down is a multiplier sequence, step up is not")
# Step down: gamma_n = n + beta.  Phi(x) = sum (n+beta) x^n/n! = (x + beta) e^x : one real zero.  Exact coefficient check.
down_ok = True
for beta in (Fr(3, 4), Fr(2), Fr(13, 2)):
    for n in range(25):
        lhs = (n + beta) / math.factorial(n)
        rhs = (beta / math.factorial(n)) + (Fr(1, math.factorial(n - 1)) if n >= 1 else 0)
        down_ok &= (lhs == rhs)
# Step up: gamma_n = 1/(n + beta).  Phi_beta(x) = sum x^n / (n! (n+beta)) = int_0^1 t^(beta-1) e^(t x) dt > 0 on the reals,
# decays like Gamma(beta)|x|^-beta at -infinity, so it is not e^(cx+d): it has zeros, none real.
up_rows = []
for beta in (0.75, 1.0, 1.25, 2.0, 2.75, 4.0, 6.5, 10.0):
    N = 260
    c = [arb(1) / (arb(n + 1).gamma() * (n + arb(beta))) for n in range(N)]
    zs = []
    for x in acb_poly(c).roots():
        z = complex(float(x.real.mid()), float(x.imag.mid()))
        if abs(z) < 60:
            zs.append(z)
    real = [z for z in zs if abs(z.imag) < 1e-8]
    first = min(zs, key=abs)
    up_rows.append({"beta": beta, "zeros": len(zs), "real": len(real), "first": [first.real, first.imag]})
# The classical polynomial test: sum C(N,k) x^k gamma_k must be real-rooted for a multiplier sequence.
poly_rows = []
for beta in (1.0, 2.0, 5.5):
    Np = 12
    c = [arb(math.comb(Np, k)) / (k + arb(beta)) for k in range(Np + 1)]
    rts = [complex(float(x.real.mid()), float(x.imag.mid())) for x in acb_poly(c).roots()]
    poly_rows.append({"beta": beta, "nonreal": sum(abs(z.imag) > 1e-12 for z in rts)})
q2 = down_ok and all(r["real"] == 0 and r["zeros"] >= 2 for r in up_rows) and all(r["nonreal"] > 0 for r in poly_rows)
for r in up_rows:
    out(f"    beta = {r['beta']:5}: Phi_beta has {r['zeros']} zeros in |x| < 60, {r['real']} real; nearest {r['first'][0]:.3f} {r['first'][1]:+.3f}i")
out(f"    (1 + x)^12 with step-up weights has non-real roots: {[r['nonreal'] for r in poly_rows]} (beta = 1, 2, 5.5)")
out(f"    step down (x + beta) e^x identity exact: {down_ok}  -> {'PASS' if q2 else 'FAIL'}")
results["Q2"] = {"pass": q2, "up": up_rows, "poly": poly_rows, "down_exact": down_ok}

# ---------------------------------------------------------------- Q3
out("Q3  each composition lowers the wave by one power of s; the centre term stays at s^-(p+1)")
SIG = 6.0
H = 0.05


def smooth_parts(p, a, s_lo, s_hi, W=3 * math.pi):
    """The two parts of G_a on [s_lo, s_hi].  Centre term: Gaussian-smoothed mean (width 6, which kills the wave).
    Wave amplitude: local least-squares fit on [s0 - 3 pi, s0 + 3 pi] of a cubic plus (A + B t) cos s + (C + D t) sin s."""
    pad = 5 * SIG
    grid = np.arange(s_lo - pad, s_hi + pad + H / 2, H)
    c = coeffs(p, a, int(1.45 * (s_hi + pad)) + 60)
    g = np.array([float(G_real(c, s).mid()) for s in grid])
    t = np.arange(-pad, pad + H / 2, H)
    w = np.exp(-t ** 2 / (2 * SIG ** 2)); w /= w.sum()
    mean = np.convolve(g, w, mode="same")
    keep = (grid >= s_lo) & (grid <= s_hi)
    centres = np.arange(s_lo, s_hi + 1e-9, 2.0)
    amp = []
    for s0 in centres:
        m = (grid >= s0 - W) & (grid <= s0 + W)
        tt = (grid[m] - s0) / W; S = grid[m]
        X = np.column_stack([tt ** 0, tt, tt ** 2, tt ** 3, np.cos(S), tt * np.cos(S), np.sin(S), tt * np.sin(S)])
        sc = s0 ** (a + 1)
        co = np.linalg.lstsq(X, g[m] * sc, rcond=None)[0]
        amp.append(math.hypot(co[4], co[6]) / sc)
    mean_c = np.interp(centres, grid, mean)
    return grid[keep], g[keep], mean[keep], centres, mean_c, np.array(amp)


ctx.prec = 900
q3_rows = []
fig_q3 = {}
for p in (3.0, 2.5, 4.0):
    for a in (1, 2, 3, 4, 5):
        s, g, mean, sc, mean_c, amp = smooth_parts(p, a, 60.0, 300.0)
        fit = (sc >= 90) & (sc <= 280)
        ls = np.log(sc[fit])
        sl_amp = np.polyfit(ls, np.log(amp[fit]), 1)[0]
        memo_pred = a * math.gamma(p + 1) * math.sin(math.pi * p / 2)
        wave_pred = p ** a * math.gamma(a + 1)
        row = {"p": p, "a": a, "wave_slope": sl_amp, "wave_slope_pred": -(a + 1),
               "wave_const": float(np.median(amp[fit] * sc[fit] ** (a + 1))), "wave_const_pred": wave_pred}
        if abs(memo_pred) > 1e-9:
            row["mean_slope"] = float(np.polyfit(ls, np.log(np.abs(mean_c[fit])), 1)[0])
            row["mean_const"] = float(np.median(mean_c[fit] * sc[fit] ** (p + 1)))
        else:
            row["mean_over_amp_max"] = float(np.max(np.abs(mean_c[fit]) / amp[fit]))
        row["mean_const_pred"] = memo_pred
        q3_rows.append(row)
        step = 8
        fig_q3[f"{p}_{a}"] = {"s": s[::step].tolist(), "g": g[::step].tolist(), "mean": mean[::step].tolist(),
                               "centres": sc.tolist(), "amp": amp.tolist()}
ok = True
for r in q3_rows:
    good = abs(r["wave_slope"] - r["wave_slope_pred"]) < 0.08 and abs(r["wave_const"] / r["wave_const_pred"] - 1) < 0.06
    if "mean_slope" in r:
        good &= abs(r["mean_slope"] + (r["p"] + 1)) < 0.06 and abs(r["mean_const"] / r["mean_const_pred"] - 1) < 0.05
        out(f"    p = {r['p']}, a = {r['a']}: wave slope {r['wave_slope']:.3f} (pred {-(r['a'] + 1)}), "
            f"centre slope {r['mean_slope']:.3f} (pred {-(r['p'] + 1)}), centre size {r['mean_const']:.3f} (pred {r['mean_const_pred']:.3f})")
    else:
        good &= r["mean_over_amp_max"] < 1e-3
        out(f"    p = {r['p']}, a = {r['a']}: wave slope {r['wave_slope']:.3f} (pred {-(r['a'] + 1)}), "
            f"no centre term: |mean|/amplitude <= {r['mean_over_amp_max']:.1e}")
    ok &= good
out(f"    -> {'PASS' if ok else 'FAIL'}")
results["Q3"] = {"pass": ok, "rows": q3_rows}

# ---------------------------------------------------------------- Q4
ctx.prec = 1200
out("Q4  the cutoff sits at a = p, not at a whole number of compositions")


def first_break(p, R, lo, hi, tol=0.01):
    """Smallest a in [lo, hi] (to tol) where a zero in |s| < R is off the line; None if none at hi."""
    if not offline(zeros(p, hi, R)):
        return None
    while hi - lo > tol:
        mid = 0.5 * (lo + hi)
        if offline(zeros(p, mid, R)):
            hi = mid
        else:
            lo = mid
    return hi


def predicted_break(p, R):
    """Where the two-part picture says the break reaches radius R: the centre term a G(p+1)|sin(pi p/2)| R^-(p+1)
    equals the wave p^a G(a+1) R^-(a+1)."""
    f = lambda a: (a - p) * math.log(R) - (a * math.log(p) + math.lgamma(a + 1)
                                           - math.log(a * math.gamma(p + 1) * abs(math.sin(math.pi * p / 2))))
    return brentq(f, p + 1e-9, p + 8)


q4_rows = []
ok = True
for p in (1.25, 1.5, 1.75, 2.5, 3.0):
    below = offline(zeros(p, p - 0.02, 100))
    row = {"p": p, "below_offline": len(below), "breaks": {}, "predicted": {}}
    for R in (50, 100, 150):
        row["breaks"][R] = first_break(p, R, p - 0.02, p + 3.0)
        row["predicted"][R] = predicted_break(p, R)
    q4_rows.append(row)
    bs = [row["breaks"][R] for R in (50, 100, 150) if row["breaks"][R] is not None]
    mono = all(x >= y - 1e-9 for x, y in zip(bs, bs[1:]))
    close = all(abs(row["breaks"][R] - row["predicted"][R]) < 0.1 for R in (50, 100, 150) if row["breaks"][R] is not None)
    ok &= (len(below) == 0) and all(b > p for b in bs) and mono and close
    out(f"    p = {p}: at a = p - 0.02 off-line zeros in |s| < 100: {len(below)}; first break in |s| < 50, 100, 150: "
        + ", ".join("none by p+3" if row['breaks'][R] is None else f"a = {row['breaks'][R]:.2f}" for R in (50, 100, 150))
        + "; two-part picture predicts " + ", ".join(f"{row['predicted'][R]:.2f}" for R in (50, 100, 150)))
even_rows = []
for p, a in ((2.0, 4.5), (2.0, 7.0), (4.0, 7.0), (4.0, 9.5)):
    n_off = len(offline(zeros(p, a, 100)))
    even_rows.append({"p": p, "a": a, "offline": n_off})
    ok &= n_off == 0
out("    even p, far past a = p: " + ", ".join(f"p = {r['p']:.0f}, a = {r['a']}: {r['offline']} off" for r in even_rows))
out(f"    -> {'PASS' if ok else 'FAIL'}")
results["Q4"] = {"pass": ok, "rows": q4_rows, "even": even_rows}

# trajectories for the pictures
traj = {}
for p, alist, R in ((1.5, np.arange(1.0, 2.2001, 0.02), 45), (3.0, np.arange(2.0, 5.5001, 0.05), 70)):
    traj[str(p)] = [{"a": float(a), "z": [[w.real, w.imag] for w in zeros(p, float(a), R)]} for a in alist]
snap = {f"{a}": [[w.real, w.imag] for w in zeros(1.5, a, 60)] for a in (1.45, 1.6, 1.8, 2.0)}

# ---------------------------------------------------------------- Q5
out("Q5  one composition can take real zeros off the line (p = 1.5: a = 1 -> 2; p = 3: a = 3.5 -> 4.5)")
z1 = zeros(1.5, 1.0, 100); z2 = zeros(1.5, 2.0, 100)
z3 = zeros(3.0, 3.5, 100); z4 = zeros(3.0, 4.5, 100)
q5 = len(offline(z1)) == 0 and len(offline(z2)) > 0 and len(offline(z4)) > 0
out(f"    p = 1.5: off-line zeros {len(offline(z1))} of {len(z1)} -> {len(offline(z2))} of {len(z2)}; "
    f"p = 3: {len(offline(z3))} of {len(z3)} -> {len(offline(z4))} of {len(z4)}  -> {'PASS' if q5 else 'FAIL'}")
results["Q5"] = {"pass": q5, "p1.5": [len(offline(z1)), len(z1), len(offline(z2)), len(z2)],
                 "p3": [len(offline(z3)), len(z3), len(offline(z4)), len(z4)]}

# ---------------------------------------------------------------- Q6  Cayley-Dickson
out("Q6  Cayley-Dickson doubling against the operation (exact fractions)")


def conj(x):
    return x if len(x) == 1 else conj(x[: len(x) // 2]) + tuple(-v for v in x[len(x) // 2:])


def add(x, y):
    return tuple(u + v for u, v in zip(x, y))


def neg(x):
    return tuple(-v for v in x)


def mul(x, y, sign=-1):
    """Cayley-Dickson with the repo's convention (a,b)(c,d) = (ac + sign*conj(d) b, d a + b conj(c)); sign -1 is
    the usual doubling (complex, quaternions, octonions, sedenions), +1 the split doubling."""
    if len(x) == 1:
        return (x[0] * y[0],)
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    first = add(mul(a, c, -1), tuple(sign * v for v in mul(conj(d), b, -1)))
    second = add(mul(d, a, -1), mul(b, conj(c), -1))
    return first + second


def circ(x, y, k, sign=-1):
    return add(add(x, y), tuple(k * v for v in mul(x, y, sign)))


random.seed(7)


def rnd(n):
    return tuple(Fr(random.randint(-5, 5), random.randint(1, 3)) for _ in range(n))


def norm2(x):
    return sum(v * v for v in x)


props = {}
names = ["real", "complex", "quaternions", "octonions", "sedenions"]
for lvl, nm in enumerate(names):
    n = 2 ** lvl
    xs = [rnd(n) for _ in range(12)]
    comm = all(mul(x, y) == mul(y, x) for x, y in itertools.combinations(xs, 2))
    assoc = all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x, y, z in itertools.combinations(xs[:8], 3))
    alt = all(mul(mul(x, x), y) == mul(x, mul(x, y)) for x, y in itertools.permutations(xs[:8], 2))
    sizes = all(norm2(mul(x, y)) == norm2(x) * norm2(y) for x, y in itertools.combinations(xs, 2))
    # ordered (as a field can be): impossible once some unit squares to -1
    units = [tuple(Fr(int(i == j)) for j in range(n)) for i in range(1, n)]
    ordered = not any(mul(e, e) == tuple(Fr(-int(j == 0)) for j in range(n)) for e in units)
    props[nm] = {"ordered": ordered, "commute": comm, "group": assoc, "alternative": alt, "sizes_multiply": sizes}
# sedenion zero divisor (e1 + e10)(e5 + e14) = 0 in this convention (search a small one)
zd = None
basis16 = [tuple(Fr(int(i == j)) for j in range(16)) for i in range(16)]
for i, j, k_, l in itertools.product(range(1, 16), repeat=4):
    if i < j and k_ < l:
        x = add(basis16[i], basis16[j]); y = add(basis16[k_], neg(basis16[l]))
        if all(v == 0 for v in mul(x, y)):
            zd = (i, j, k_, l); break
props["sedenions"]["zero_divisor"] = zd
expected = {"real": (True, True, True, True, True), "complex": (False, True, True, True, True),
            "quaternions": (False, False, True, True, True), "octonions": (False, False, False, True, True),
            "sedenions": (False, False, False, False, False)}
ladder_ok = all(tuple(props[nm][k] for k in ("ordered", "commute", "group", "alternative", "sizes_multiply")) == expected[nm]
                for nm in names) and zd is not None
# (i) The operation's lift holds at every level and every k: 1 + k (x o y) = (1 + k x)(1 + k y).
one = lambda n: tuple(Fr(int(i == 0)) for i in range(n))
lift_ok = True
for lvl in range(5):
    n = 2 ** lvl
    for k in (Fr(1), Fr(-2), Fr(1, 3)):
        x, y = rnd(n), rnd(n)
        lhs = add(one(n), tuple(k * v for v in circ(x, y, k)))
        rhs = mul(add(one(n), tuple(k * v for v in x)), add(one(n), tuple(k * v for v in y)))
        lift_ok &= lhs == rhs
# (ii) Composing two copies of the lower level side by side (o_k in each slot) is the split doubling, never the
#      usual one: it always has a zero divisor, and the usual doubling of the reals (the complex numbers) has none.
side = []
for k in (Fr(1), Fr(2), Fr(-1, 2), Fr(5, 3)):
    # side by side, the slots don't talk: the product the lift reads is (x1 y1, x2 y2), and e1 e2 = 0
    e1, e2 = (Fr(1), Fr(0)), (Fr(0), Fr(1))
    prod = (e1[0] * e2[0], e1[1] * e2[1])
    # the same in o_k: w1 = (-1/k, 0) and w2 = (0, -1/k) are not the wall (-1/k, -1/k), yet compose onto it
    w1 = (-1 / k, Fr(0)); w2 = (Fr(0), -1 / k)
    comp = (w1[0] + w2[0] + k * w1[0] * w2[0], w1[1] + w2[1] + k * w1[1] * w2[1])
    side.append({"k": str(k), "zero_product": prod == (0, 0), "onto_wall": comp == (-1 / k, -1 / k)})
# split doubling of the reals is the same algebra: (a,b)(c,d) = (ac + db, da + bc), basis (1 +- l)/2 multiply slotwise
spl = []
for _ in range(10):
    x, y = rnd(2), rnd(2)
    xy = mul(x, y, +1)
    to_slots = lambda v: (v[0] + v[1], v[0] - v[1])
    spl.append(to_slots(xy) == (to_slots(x)[0] * to_slots(y)[0], to_slots(x)[1] * to_slots(y)[1]))
split_same = all(spl)
cx_no_zd = all(norm2(mul(x, y)) == norm2(x) * norm2(y) for x, y in [(rnd(2), rnd(2)) for _ in range(20)])
# (iii) The Lee-Yang composites are powers of one element: they commute and group at every level (power-associative),
#       so none of the doubling losses can act on them.  Check on random octonions and sedenions: x^a by o_k is the same
#       whichever way it is grouped.
pa_ok = True
for n in (8, 16):
    for _ in range(4):
        x = rnd(n); k = Fr(1)
        x2 = circ(x, x, k)
        pa_ok &= circ(x2, x, k) == circ(x, x2, k)
        x3 = circ(x2, x, k)
        pa_ok &= circ(x3, x, k) == circ(x2, x2, k)
q6 = ladder_ok and lift_ok and all(r["zero_product"] and r["onto_wall"] for r in side) and split_same and cx_no_zd and pa_ok
for nm in names:
    pr = props[nm]
    out(f"    {nm:12s} ordered {pr['ordered']!s:5}  commute {pr['commute']!s:5}  group {pr['group']!s:5}  "
        f"alternative {pr['alternative']!s:5}  sizes multiply {pr['sizes_multiply']!s:5}")
out(f"    sedenion zero divisor (e{zd[0]} + e{zd[1]})(e{zd[2]} - e{zd[3]}) = 0")
out(f"    lift 1 + k(x o y) = (1 + kx)(1 + ky) at every level, k = 1, -2, 1/3: {lift_ok}")
out(f"    side-by-side o_k (k = 1, 2, -1/2, 5/3) always has values that compose onto the wall: "
    f"{all(r['onto_wall'] for r in side)}; it is the split doubling: {split_same}; the usual doubling (complex) has none: {cx_no_zd}")
out(f"    powers of one element group and commute on octonions and sedenions: {pa_ok}  -> {'PASS' if q6 else 'FAIL'}")
results["Q6"] = {"pass": q6, "ladder": props, "lift": lift_ok, "side_by_side": side, "split_same": split_same,
                 "power_assoc": pa_ok}

# ---------------------------------------------------------------- Q7 polish
out("Q7  polish: Newton on the series for off-line zeros; G against scipy quadrature")
ctx.prec = 1200
pol = []
for p, a, R in ((1.5, 2.0, 60), (3.0, 4.5, 100)):
    c = coeffs(p, a, nterms(R) + 40)
    poly = acb_poly(c); dpoly = poly.derivative()
    for z in offline(zeros(p, a, R))[:3]:
        s = acb(z.real, z.imag)
        for _ in range(8):
            u = s * s
            f = poly(u); fp = dpoly(u) * 2 * s
            s = s - f / fp
        moved = abs(complex(float(s.real.mid()), float(s.imag.mid())) - z)
        res = abs(complex(float(poly(s * s).real.mid()), float(poly(s * s).imag.mid())))
        pol.append({"p": p, "a": a, "moved": moved, "residual": res})
quad_gap = 0.0
for p, a, s in ((1.5, 1.6, 7.3), (3.0, 2.2, 12.1), (2.5, 4.0, 20.0), (5.0, 3.0, 33.3)):
    v, _ = integrate.quad(lambda x: (1 - x ** p) ** a, 0, 1, weight="cos", wvar=s, epsabs=1e-14, limit=400)
    ser = float(G_real(coeffs(p, a, 140), s).mid())
    quad_gap = max(quad_gap, abs(v - ser))
q7 = all(r["moved"] < 1e-8 for r in pol) and quad_gap < 1e-12
out(f"    Newton moves at most {max(r['moved'] for r in pol):.1e}; series vs quadrature gap {quad_gap:.1e}  -> {'PASS' if q7 else 'FAIL'}")
results["Q7"] = {"pass": q7, "newton": pol, "quad_gap": quad_gap}

npass = sum(results[k]["pass"] for k in results)
out(f"{npass} of {len(results)} pass ({time.time() - T0:.0f} s)")
with open("composition_check.json", "w") as f:
    json.dump({"results": results, "traj": traj, "snap": snap, "q3": fig_q3}, f,
              default=lambda o: o.item() if hasattr(o, "item") else str(o))
with open("composition_check_output.txt", "w") as f:
    f.write("\n".join(lines) + "\n")
