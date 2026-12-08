#!/usr/bin/env python3
"""Checks for 0.4.4.5, gain and lose: one knob that builds and breaks number shapes.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_4_4_5__GainLose.lean, plus what Lean does not carry
(searches over many knobs, the tick band, the averaging fade). Exact fractions everywhere. Evidence, not proof.
"""
import random, itertools
from fractions import Fraction as F

random.seed(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

def rq(lo=-6, hi=6):
    d = random.randint(1, 4)
    return F(random.randint(lo * d, hi * d), d)

def is_sq(x):
    """x a nonnegative Fraction that is a square of a fraction?"""
    if x < 0: return False
    def isq(n):
        r = int(round(n ** 0.5))
        for c in (r - 1, r, r + 1):
            if c >= 0 and c * c == n: return True
        return False
    return isq(x.numerator) and isq(x.denominator)

def fsqrt(x):
    return F(int(round(x.numerator ** 0.5)), int(round(x.denominator ** 0.5)))

def roots(p, q):
    """Fraction roots of r^2 = p r + q."""
    D = p * p + 4 * q
    if not is_sq(D): return []
    s = fsqrt(D)
    return sorted({(p + s) / 2, (p - s) / 2})

# ---------- A. one new unit, u^2 = p u + q
def umul(p, q, a, b):
    return (a[0]*b[0] + q*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + p*a[1]*b[1])
def circ(p, q, k, a, b):
    m = umul(p, q, a, b); return (a[0] + b[0] + k*m[0], a[1] + b[1] + k*m[1])
def down(r, a): return a[0] + a[1]*r

print("A. One new unit: a dimension can be read away exactly at a root of the unit's own equation")
named = {"complex (u^2 = -1)": (F(0), F(-1)), "root-2 field (u^2 = 2)": (F(0), F(2)),
         "dual (u^2 = 0)": (F(0), F(0)), "split (u^2 = 1)": (F(0), F(1))}
want = {"complex (u^2 = -1)": [], "root-2 field (u^2 = 2)": [], "dual (u^2 = 0)": [F(0)],
        "split (u^2 = 1)": [F(-1), F(1)]}
for nm, (p, q) in named.items():
    check(f"{nm}: decay channels {[str(r) for r in roots(p, q)]}", roots(p, q) == want[nm])
ok = True
for _ in range(300):
    p, q, k = rq(), rq(), rq()
    a, b = (rq(), rq()), (rq(), rq())
    for r in roots(p, q):
        ok &= down(r, umul(p, q, a, b)) == down(r, a) * down(r, b)
        ok &= down(r, circ(p, q, k, a, b)) == down(r, a) + down(r, b) + k * down(r, a) * down(r, b)
check("each channel keeps products and the operation (300 random knobs and pairs)", ok)
ok = True
for _ in range(300):
    p, q, r = rq(), rq(), rq()
    if r * r == p * r + q: continue
    a, b = (F(0), F(1)), (F(0), F(1))
    ok &= down(r, umul(p, q, a, b)) != down(r, a) * down(r, b)
check("and a non-root never keeps products (300 random knobs: u times u already fails)", ok)
cnt = {0: 0, 1: 0, 2: 0}
for p in range(-6, 7):
    for q in range(-6, 7):
        D = F(p * p + 4 * q)
        n = len(roots(F(p), F(q)))
        cnt[n] += 1
        assert n == (0 if not is_sq(D) else (1 if D == 0 else 2))
check(f"whole knobs |p|,|q| <= 6: channels 0 / 1 / 2 exactly as p^2 + 4q is a non-square / zero / nonzero square "
      f"({cnt[0]} / {cnt[1]} / {cnt[2]} of 169)", True)

# ---------- B. a doubling step with dial s on the complex numbers
def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def cconj(a): return (a[0], -a[1])
def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def csc(s, a): return (s * a[0], s * a[1])
def dmul(s, x, y):
    return (cadd(cmul(x[0], y[0]), csc(s, cmul(cconj(y[1]), x[1]))),
            cadd(cmul(y[1], x[0]), cmul(x[1], cconj(y[0]))))
def dnorm(s, x): return x[0][0]**2 + x[0][1]**2 - s * (x[1][0]**2 + x[1][1]**2)
def rd(): return ((rq(), rq()), (rq(), rq()))

print("\nB. A doubling step: the dial s on the new half's square")
for s in (F(-1), F(0), F(1), F(2), F(-1, 3)):
    ok = all(dmul(s, x, y)[0] == cmul(x[0], y[0]) for x, y in [(rd(), rd()) for _ in range(200)])
    check(f"s = {s}: forgetting the new half keeps products: {ok}", ok == (s == 0))
ok = True
for _ in range(200):
    x, y = rd(), rd()
    g = ((F(0), F(0)), (rq(), rq()))
    ok &= dmul(F(0), g, g) == ((0, 0), (0, 0)) and dmul(F(0), x, g)[0] == (0, 0) and dmul(F(0), g, x)[0] == (0, 0)
check("s = 0: the new half squares to nothing and swallows products (a ghost ideal)", ok)
ok = all(dnorm(s, dmul(s, x, y)) == dnorm(s, x) * dnorm(s, y)
         for s in (F(-2), F(-1), F(0), F(1), F(3, 2)) for x, y in [(rd(), rd()) for _ in range(100)])
check("sizes multiply at every s (500 random pairs over five dials)", ok)
ok = True
for _ in range(200):
    x = rd(); n = dnorm(F(-1), x)
    if n == 0: continue
    ok &= all(abs(c) <= 1 for c in [x[0][0]**2 / n, x[0][1]**2 / n, x[1][0]**2 / n, x[1][1]**2 / n])
check("s < 0: on the unit shell no part can grow past 1 (a 3-sphere)", ok)
check("s = 0: the unit shell holds the whole line (1, t l) for t up to 10^6 (a cylinder)",
      all(dnorm(F(0), ((F(1), F(0)), (F(t), F(0)))) == 1 for t in (0, 1, 10, 10**3, 10**6)))
pts = [((F(t * t + 1, 2 * t), F(0)), (F(t * t - 1, 2 * t), F(0))) for t in (1, 2, 5, 50, 10**4)]
check("s = 1: (a, b) = ((t^2 + 1)/2t, (t^2 - 1)/2t) is on the unit shell for every t (a hyperboloid, unbounded)",
      all(dnorm(F(1), x) == 1 for x in pts))
z = ((F(1), F(0)), (F(1), F(0)))
check("s = 1: a nonzero value of size 0 (1 + l) is a zero divisor: (1 + l)(1 - l) = 0",
      dnorm(F(1), z) == 0 and dmul(F(1), z, ((F(1), F(0)), (F(-1), F(0)))) == ((0, 0), (0, 0)))
ok = True
for s in (F(-1), F(1), F(2)):
    for _ in range(60):
        r = (rq(), rq())
        read = lambda x: cadd(x[0], cmul(x[1], r))
        x, y = rd(), rd()
        ok &= read(dmul(s, x, y)) != cmul(read(x), read(y)) or r == (0, 0)
check("s != 0: no reading a + b l -> a + b r keeps products (180 random r); the split side has no channel past "
      "the first step either", ok)

# ---------- G. lowering the strength along one direction
print("\nG. Lowering the strength along the new direction only")
ok = True
for _ in range(200):
    e, p, q = rq(), rq(), rq(); a, b = (rq(), rq()), (rq(), rq())
    L = umul(p, q, (a[0], e*a[1]), (b[0], e*b[1])); M = umul(e*p, e*e*q, a, b)
    ok &= L == (M[0], e*M[1])
check("multiplying the new part by e carries the knob (e p, e^2 q) to (p, q), products to products", ok)
ok = True
for _ in range(100):
    e, s = rq(), rq(); x, y = rd(), rd()
    sc = lambda v: (v[0], (e*v[1][0], e*v[1][1]))
    ok &= dmul(s, sc(x), sc(y)) == sc(dmul(e*e*s, x, y))
check("and the dial e^2 s to s at a doubling step", ok)
check("so turning e to 0 sends every new unit to the ghost: complex, root-2, split all reach u^2 = 0",
      all((e*p, e*e*q) == (0, 0) for e in (F(0),) for (p, q) in named.values()))
check("lowering k on everything keeps the shell a whole sphere (radius 1/|k|, the monopole bound), but lowering it "
      "along one direction is the dial going to 0: the shell |a|^2 + e^2 |b|^2 = 1 stretches into the cylinder",
      all(dnorm(-e*e, ((F(0), F(0)), (1/e, F(0)))) == 1 for e in (F(1), F(1, 10), F(1, 1000))))

# ---------- F. the tick: lam^2 = t lam - 1, t = 2 - w
print("\nF. The tick: a frame's turn, with t = 2 - w and w the pull")
ok = all(umul(t, F(-1), (F(-1), F(1)), (F(-1), F(1))) == (0, t - 2) for t in [rq() for _ in range(50)])
check("(lam - 1)^2 = (t - 2) lam: the step is a ghost exactly at t = 2, no pull", ok)
whole = [t for t in range(-60, 61) if roots(F(t), F(-1))]
check(f"whole t in -60..60 with a fraction channel: {whole} (no pull, and the wall mode)", whole == [-2, 2])
band = [F(n, 12) for n in range(-24, 25)]
inband = [t for t in band if roots(t, F(-1))]
check(f"inside the band |t| <= 2 (pull 0 to 4, where the tick turns) channels only at the edges: "
      f"{[str(t) for t in inband]}", inband == [F(-2), F(2)])
ok = True
for _ in range(300):
    r = rq()
    if r == 0: continue
    t = r + 1 / r
    ok &= sorted(roots(t, F(-1))) == sorted({r, 1 / r}) and abs(t) >= 2
check("outside the band a channel exists exactly at t = r + 1/r: the turn splits into growth r^n and decay r^-n "
      "(300 random r)", ok)
check("strength 2 at the wall (t = -6) is the root-2 field: no fraction channel, it blows up without decaying",
      roots(F(-6), F(-1)) == [])

# ---------- C. two cells
print("\nC. Two cells (axiom 7's joint)")
def pmul(x, y):
    a, b, c, d = x; e, f, g, h = y
    return (a*e - b*f - c*g + d*h, a*f + b*e - c*h - d*g, a*g + c*e - b*h - d*f, a*h + d*e + b*g + c*f)
sync = lambda x: (x[0] - x[3], x[1] + x[2])
anti = lambda x: (x[0] + x[3], x[1] - x[2])
ok = True
for _ in range(300):
    x = tuple(rq() for _ in range(4)); y = tuple(rq() for _ in range(4))
    ok &= sync(pmul(x, y)) == cmul(sync(x), sync(y)) and anti(pmul(x, y)) == cmul(anti(x), anti(y))
check("a complex pair has two readings onto one cell: j -> i (sync) and j -> -i (anti-sync); both keep products", ok)
sols = [(a, b) for a in range(-9, 10) for b in range(-9, 10) if cmul((F(a), F(b)), (F(a), F(b))) == (-1, 0)]
check(f"and only those: r with r^2 = -1 in a cell are {sols}", sols == [(0, -1), (0, 1)])
def qmul(x, y):
    a, b, c, d = x; e, f, g, h = y
    return (a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g, a*g - b*h + c*e + d*f, a*h + b*g - c*f + d*e)
qi, qj = (0, 1, 0, 0), (0, 0, 1, 0)
found = [r for r in itertools.product(range(-3, 4), repeat=4)
         if qmul(r, qi) == qmul(qi, r) and qmul(r, qj) == qmul(qj, r) and qmul(r, r) == (-1, 0, 0, 0)]
check("a quaternion pair has no reading onto one cell (nothing commutes with i and j and squares to -1)", found == [])

# ---------- D. picking a direction
print("\nD. Picking a direction")
def centralizer_dim(n):
    # solve qmul(x, n) = qmul(n, x) for x: a 4x4 linear system over fractions
    rows = []
    for out in range(4):
        rows.append([qmul(tuple(F(int(i == j)) for j in range(4)), n)[out] -
                     qmul(n, tuple(F(int(i == j)) for j in range(4)))[out] for i in range(4)])
    m = [r[:] for r in rows]; rank = 0
    for c in range(4):
        piv = next((i for i in range(rank, 4) if m[i][c] != 0), None)
        if piv is None: continue
        m[rank], m[piv] = m[piv], m[rank]
        for i in range(4):
            if i != rank and m[i][c] != 0:
                f = m[i][c] / m[rank][c]; m[i] = [u - f * v for u, v in zip(m[i], m[rank])]
        rank += 1
    return 4 - rank
dims = {centralizer_dim((F(0), rq(), rq(), rq())) for _ in range(40)}
check(f"for 40 random directions n, the quaternions that commute with n form a plane span(1, n): dims {dims}",
      dims == {2})

# ---------- E. averages
print("\nE. Averages: what the aggregate keeps")
ok = True
for _ in range(200):
    k = rq(); z = (rq(), rq()); w = (rq(), rq())
    ccirc = lambda a, b: cadd(cadd(a, b), csc(k, cmul(a, b)))
    tot = (F(0), F(0))
    for a in (z, cconj(z)):
        for b in (w, cconj(w)):
            tot = cadd(tot, ccirc(a, b))
    ok &= tot == (4 * (z[0] + w[0] + k * z[0] * w[0]), 0)
check("independent mirror choices: the average of x o y is (plain x) o (plain y); the turning part averages away", ok)
ok = True
for _ in range(200):
    k = rq(); z = (rq(), rq()); w = (rq(), rq())
    ccirc = lambda a, b: cadd(cadd(a, b), csc(k, cmul(a, b)))
    tot = cadd(ccirc(z, w), ccirc(cconj(z), cconj(w)))
    ok &= tot == (2 * (z[0] + w[0] + k * z[0] * w[0]) - 2 * k * z[1] * w[1], 0)
check("correlated choices keep -2k y y': the hidden parts meet even though each averages to zero", ok)
# half-life from independent unit grains
c, s_ = F(3, 5), F(4, 5)   # a unit grain cos + i sin with exact fractions
ok = True; ind = []; cor = []
for n in range(1, 7):
    tot = (F(0), F(0)); m = 0
    for choice in itertools.product((0, 1), repeat=n):
        prod = (F(1), F(0))
        for ch in choice: prod = cmul(prod, (c, s_) if ch == 0 else (c, -s_))
        tot = cadd(tot, prod); m += 1
    ind.append(tot[0] / m); ok &= tot == (m * c**n, 0)
    p = (F(1), F(0))
    for _ in range(n): p = cmul(p, (c, s_))
    cor.append(p[0])
check(f"n independent unit grains (each a pure turn, size 1): the average is (3/5)^n, a half-life with no loss in any "
      f"grain: {[str(v) for v in ind[:4]]} ...", ok)
check(f"the same grains all turning together keep size: the plain part oscillates (cos n theta), it never fades: "
      f"{[str(v) for v in cor[:4]]} ...", all(abs(v) <= 1 for v in cor) and len(set(cor)) == len(cor))
ok = True
for _ in range(100):
    q = tuple(rq() for _ in range(4))
    cj = lambda x: (x[0], -x[1], -x[2], -x[3])
    tot = [F(0)] * 4
    for g in ((1, 0, 0, 0), qi, qj, (0, 0, 0, 1)):
        v = qmul(qmul(g, q), cj(g)); tot = [a + b for a, b in zip(tot, v)]
    ok &= tot == [4 * q[0], 0, 0, 0]
check("quaternions averaged over turns by 1, i, j, k keep only 4 x their plain part", ok)

print(f"\n{sum(results)} of {len(results)} pass")
