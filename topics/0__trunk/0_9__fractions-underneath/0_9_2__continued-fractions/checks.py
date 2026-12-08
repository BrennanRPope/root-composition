#!/usr/bin/env python3
"""Checks for 0.9.2, continued fractions: exact numbers you can compare and stream.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_9_2__ContinuedFractions.lean, plus what Lean does not
carry: Euclid's expansion, Gosper's streaming algorithm run end to end, which composites repeat (Lagrange), the stall
when a result is a fraction, e's pattern, and how long the notation gets. Exact fractions and exact square roots
throughout; long decimals (Python's decimal, 400 digits) only as an outside reference. Evidence, not proof.
"""
import random, json, statistics
from fractions import Fraction as F
from math import isqrt, floor
from decimal import Decimal, getcontext

getcontext().prec = 400
random.seed(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

def op(k, a, b): return a + b + k * a * b

# ---------- A. writing: Euclid's quotients
def cf(x):
    """continued fraction of a fraction, canonical (last term >= 2 unless it is the only one)"""
    x = F(x); out = []
    p, q = x.numerator, x.denominator
    while q:
        t = p // q; out.append(t); p, q = q, p - t * q
    return out
def val(ts):
    x = F(ts[-1])
    for t in reversed(ts[:-1]): x = t + 1 / x
    return x
def convergents(ts):
    p0, q0, p1, q1 = 1, 0, ts[0], 1
    yield F(p1, q1)
    for t in ts[1:]:
        p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
        yield F(p1, q1)
def rq(n=400):
    return F(random.randint(-n, n), random.randint(1, n))

print("A. Writing a fraction")
xs = [rq() for _ in range(2000)]
check("every fraction has a finite expansion that gives it back (2000 random)", all(val(cf(x)) == x for x in xs))
check("canonical: later terms >= 1, last term >= 2 unless alone (2000 random)",
      all(all(t >= 1 for t in cf(x)[1:]) and (len(cf(x)) == 1 or cf(x)[-1] >= 2) for x in xs))
check("the convergent recurrence p_n = a_n p_(n-1) + p_(n-2) ends at the fraction (2000 random)",
      all(list(convergents(cf(x)))[-1] == x for x in xs))
check("30/13 = [2; 3, 4], 355/113 = [3; 7, 16]", cf(F(30, 13)) == [2, 3, 4] and cf(F(355, 113)) == [3, 7, 16])

print("\nB. Comparing term by term")
INF = float('inf')
def cmp_terms(s, t):
    """-1, 0, 1 by the term rule: first differing position n decides, flipped when n is odd; a missing term is +inf"""
    n = 0
    while True:
        a = s[n] if n < len(s) else INF; b = t[n] if n < len(t) else INF
        if a == INF and b == INF: return 0
        if a != b:
            c = -1 if a < b else 1
            return c if n % 2 == 0 else -c
        n += 1
ok = True; first_diffs = []
for _ in range(20000):
    x, y = rq(60), rq(60)
    c = (x > y) - (x < y)
    ok &= cmp_terms(cf(x), cf(y)) == c
check("term rule (even position: bigger term bigger number; odd: smaller; missing term counts as infinite) "
      "agrees with the fractions' order (20000 random pairs)", ok)
zig = list(convergents(cf(F(665857, 470832))))  # a convergent of sqrt 2, deep enough to show the zigzag
sq2 = Decimal(2).sqrt()
check("convergents of sqrt 2 alternate below/above it (first 12)",
      all((Decimal(z.numerator) / Decimal(z.denominator) < sq2) == (i % 2 == 0) for i, z in enumerate(zig[:12])))

print("\nC. The shift is free on dial 1; every dial reads as dial 1")
ok = all(val([cf(x)[0] + 1] + cf(x)[1:]) == 1 + x for x in xs)
check("the slope 1 + a on dial 1 is the expansion of a with its first term raised by one (2000 random)", ok)
ok = all(k * op(k, a, b) == op(1, k * a, k * b) for k, a, b in ((rq(9), rq(), rq()) for _ in range(2000)))
check("k(a o_k b) = (ka) o_1 (kb): read each element as ka and every dial is dial 1 (2000 random)", ok)

# ---------- exact quadratic numbers r + s sqrt w and their expansions
class Q2:
    def __init__(s, r, t, w): s.r, s.t, s.w = F(r), F(t), w
    def floor(s):
        # floor of r + t sqrt w, exactly: compare with integers by squaring
        n = floor(float(s.r + s.t * F(isqrt(s.w * 10**12)) / 10**6)) - 2
        while s.ge(n + 1): n += 1
        return n
    def ge(s, n):  # r + t sqrt w >= n ?
        d = s.r - n  # d + t sqrt w >= 0
        if s.t == 0: return d >= 0
        if s.t > 0: return d >= 0 or s.t * s.t * s.w >= d * d
        return d >= 0 and d * d >= s.t * s.t * s.w
    def sub(s, n): return Q2(s.r - n, s.t, s.w)
    def inv(s):
        den = s.r * s.r - s.t * s.t * s.w
        return Q2(s.r / den, -s.t / den, s.w)
    def is_int(s): return s.t == 0 and s.r.denominator == 1
def cf_q2(x, n):
    out = []
    for _ in range(n):
        if x.t == 0:
            return out + cf(x.r)
        a = x.floor(); out.append(a); x = x.sub(a).inv()
    return out
def cf_dec(x, n):
    out = []
    for _ in range(n):
        a = int(x.to_integral_value(rounding="ROUND_FLOOR")); out.append(a)
        x = x - a
        if x == 0: break
        x = 1 / x
    return out
def period(ts, skip=1):
    """smallest p with ts[i] == ts[i+p] for every i >= skip in the list, or None"""
    for p in range(1, len(ts) // 3):
        if all(ts[i] == ts[i + p] for i in range(skip, len(ts) - p)): return p
    return None

print("\nD. Roots repeat (Lagrange); e has a pattern; pi has none known")
roots = {w: cf_q2(Q2(0, 1, w), 60) for w in (2, 3, 5, 6, 7, 13, 19, 61)}
check("sqrt 2 = [1; 2, 2, 2, ...], sqrt 3 = [1; 1, 2, 1, 2, ...]",
      roots[2][:6] == [1, 2, 2, 2, 2, 2] and roots[3][:7] == [1, 1, 2, 1, 2, 1, 2])
check("sqrt w repeats with a period ending in 2*floor(sqrt w), for w = 2, 3, 5, 6, 7, 13, 19, 61",
      all(period(ts) and ts[period(ts)] == 2 * ts[0] for w, ts in roots.items()))
pell1 = list(convergents(roots[61][:11]))[-1]; pell = list(convergents(roots[61][:22]))[-1]
check("sqrt 61: exact terms match the 400-digit decimal (60 terms), period 11, and the convergent before the "
      "first period's end solves x^2 - 61 y^2 = -1 (29718), the second's Pell's +1 with x = 1766319049 (odd period)",
      roots[61] == cf_dec(Decimal(61).sqrt(), 60) and period(roots[61]) == 11 and pell.numerator == 1766319049
      and pell.numerator ** 2 - 61 * pell.denominator ** 2 == 1
      and pell1.numerator == 29718 and pell1.numerator ** 2 - 61 * pell1.denominator ** 2 == -1)
E = sum(Decimal(1) / Decimal(__import__('math').factorial(n)) for n in range(200))
ecf = cf_dec(E, 40)
euler = [2] + [x for j in range(1, 14) for x in (1, 2 * j, 1)]
check("e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...] (Euler's pattern, first 40 terms)", ecf == euler[:40])
# pi by Machin, 400 digits
def arctan_inv(n):
    x = Decimal(1) / n; s = x; n2 = n * n; k = 1; term = x
    while True:
        term = term / n2; k += 2; d = term / k
        if d == 0: break
        s += -d if (k // 2) % 2 else d
    return s
PI = 16 * arctan_inv(5) - 4 * arctan_inv(239)
pcf = cf_dec(PI, 30)
check("pi = [3; 7, 15, 1, 292, 1, 1, 1, 2, ...] and its first 30 terms show no repeat", pcf[:9] == [3, 7, 15, 1, 292, 1, 1, 1, 2] and period(pcf) is None)

# ---------- E. Gosper's two-variable stream
class Stream:
    def __init__(s, gen): s.g = gen; s.done = False
    def next(s):
        if s.done: return None
        t = next(s.g, None)
        if t is None: s.done = True
        return t
def q2_terms(x):
    while True:
        if x.t == 0:
            yield from cf(x.r); return
        a = x.floor(); yield a; x = x.sub(a).inv()
def list_terms(ts): yield from ts
def gosper(k, X, Y, n_out=40, max_in=4000, log=None):
    """terms of x o_k y from the terms of x and y: tensor z = (a xy + b x + c y + d)/(e xy + f x + g y + h)"""
    a, b, c, d, e, f, g, h = k, 1, 1, 0, 0, 0, 0, 1   # the operation: (k xy + x + y) / 1
    out = []; used = 0; xin = yin = 0
    def take_x():
        nonlocal a, b, c, d, e, f, g, h, xin
        t = X.next(); xin += 1
        if t is None: a, b, c, d, e, f, g, h = 0, 0, a, b, 0, 0, e, f        # x = infinity
        else: a, b, c, d, e, f, g, h = a*t + c, b*t + d, a, b, e*t + g, f*t + h, e, f
    def take_y():
        nonlocal a, b, c, d, e, f, g, h, yin
        t = Y.next(); yin += 1
        if t is None: a, b, c, d, e, f, g, h = 0, a, 0, c, 0, e, 0, g
        else: a, b, c, d, e, f, g, h = a*t + b, a, c*t + d, c, e*t + f, e, g*t + h, g
    take_x(); take_y()                       # first terms may be negative: read them before emitting
    while len(out) < n_out and used < max_in:
        if X.done and Y.done and e == f == g == 0:   # both inputs ended: the rest is the fraction d/h... read off
            if h == 0: break
            for t in cf(F(d, h)): out.append(t)
            break
        # the corners still in play: x and y range over (0, infinity) once their first terms are read;
        # an ended input has no range left, so its far corners drop out
        corners = [(a, e), (b, f), (c, g), (d, h)]
        if X.done: corners = [(c, g), (d, h)]
        if Y.done: corners = [(b, f), (d, h)]
        dens = [q for _, q in corners]
        if all(v != 0 for v in dens) and (all(v > 0 for v in dens) or all(v < 0 for v in dens)):
            qs = {p // q for p, q in corners}
            if len(qs) == 1:
                u = qs.pop(); out.append(u)
                if log is not None: log.append(('out', xin, yin, u))
                a, b, c, d, e, f, g, h = e, f, g, h, a - u*e, b - u*f, c - u*g, d - u*h
                continue
        # read from the side whose corners disagree more
        def span(p, q): return abs(F(p, q)) if q else F(10**9)
        dx = abs((span(a, e) if e else F(10**9)) - (span(c, g) if g else F(10**9))) + abs((span(b, f) if f else F(10**9)) - (span(d, h) if h else F(10**9)))
        dy = abs((span(a, e) if e else F(10**9)) - (span(b, f) if f else F(10**9))) + abs((span(c, g) if g else F(10**9)) - (span(d, h) if h else F(10**9)))
        if (dx >= dy and not X.done) or Y.done: take_x()
        else: take_y()
        used += 1
        if log is not None: log.append(('in', xin, yin, None))
    return out, used

print("\nE. Composing as a stream (Gosper's algorithm on the tensor (k, 1, 1, 0 | 0, 0, 0, 1))")
ok = True
for _ in range(300):
    k, x, y = random.choice([1, 2, -1, 3]), rq(50), rq(50)
    z, _ = gosper(k, Stream(list_terms(cf(x))), Stream(list_terms(cf(y))), n_out=200)
    ok &= val(z) == op(k, x, y)
check("on fractions the stream gives exactly a o_k b's expansion (300 random, dials 1, 2, 3, -1)", ok)
def dec_q2(v): return Decimal(v.r.numerator) / v.r.denominator + Decimal(v.t.numerator) / v.t.denominator * Decimal(v.w).sqrt()
cases = {
    'sqrt2 o1 sqrt2': (1, Q2(0, 1, 2), Q2(0, 1, 2)),
    '1/3 o1 sqrt2': (1, Q2(F(1, 3), 0, 2), Q2(0, 1, 2)),
    '(1+sqrt3) o2 (2-sqrt3)': (2, Q2(1, 1, 3), Q2(2, -1, 3)),
    'sqrt2 o1 sqrt3': (1, Q2(0, 1, 2), Q2(0, 1, 3)),
    '(-1+sqrt2) o1 (-1+sqrt3)': (1, Q2(-1, 1, 2), Q2(-1, 1, 3)),
}
streams = {}
ok = True
for name, (k, x, y) in cases.items():
    z, used = gosper(k, Stream(q2_terms(x)), Stream(q2_terms(y)), n_out=60)
    ref = cf_dec(op(k, dec_q2(x), dec_q2(y)), 60)
    streams[name] = z
    ok &= z == ref[:len(z)] and len(z) == 60
check("on square roots the stream matches 400-digit decimals for 60 output terms (5 composites)", ok)

print("\nF. Which composites repeat: the pull classes of 0.4.4.5.1")
check("same class: sqrt 2 o1 sqrt 2 = 2 + 2 sqrt 2 = [4; 1, 4, 1, 4, ...] repeats",
      streams['sqrt2 o1 sqrt2'][:7] == [4, 1, 4, 1, 4, 1, 4] and period(streams['sqrt2 o1 sqrt2']) == 2)
check("a fraction composed with a root stays in the root's class and repeats (1/3 o1 sqrt 2)",
      period(streams['1/3 o1 sqrt2']) is not None)
check("same class, dial 2: (1 + sqrt 3) o2 (2 - sqrt 3) repeats", period(streams['(1+sqrt3) o2 (2-sqrt3)'], 3) is not None)
long = cf_dec(op(1, Decimal(2).sqrt(), Decimal(3).sqrt()), 300)
check("different classes, general slopes: sqrt 2 o1 sqrt 3 = sqrt2 + sqrt3 + sqrt6 shows no repeat in 300 terms "
      "(degree 4: numerical evidence only)", period(long, 1) is None and period(long, 50) is None)
check("different classes, pure-root slopes: (-1 + sqrt 2) o1 (-1 + sqrt 3) = -1 + sqrt 6 = [1; 2, 4, 2, 4, ...]; "
      "the slopes sqrt2 sqrt3 multiply to sqrt6, class 2 times class 3 = class 6",
      streams['(-1+sqrt2) o1 (-1+sqrt3)'][:7] == [1, 2, 4, 2, 4, 2, 4])
# exact test of the coefficient formula on Q(sqrt2, sqrt3)
def comp4(k, x, y):
    p, q = x; r, s = y
    return (p + r + k*p*r, q*(1 + k*r), s*(1 + k*p), k*q*s)
ok = True
for _ in range(500):
    k, p, q, r, s = rq(5), rq(), rq(), rq(), rq()
    A, B, C, D = comp4(k, (p, q), (r, s))
    D_ = lambda v: Decimal(v.numerator) / v.denominator
    lhs = op(D_(k), Decimal(p.numerator)/p.denominator + Decimal(q.numerator)/q.denominator*Decimal(2).sqrt(),
             Decimal(r.numerator)/r.denominator + Decimal(s.numerator)/s.denominator*Decimal(3).sqrt())
    rhs = sum(Decimal(v.numerator)/v.denominator * Decimal(m).sqrt() for v, m in ((A, 1), (B, 2), (C, 3), (D, 6)))
    ok &= abs(lhs - rhs) < Decimal(10) ** -300
check("(p + q sqrt2) o_k (r + s sqrt3) = (p + r + kpr) + q(1 + kr) sqrt2 + s(1 + kp) sqrt3 + kqs sqrt6 (500 random)", ok)

print("\nG. The stall: a fraction made from two roots")
z, used = gosper(1, Stream(q2_terms(Q2(-1, 1, 2))), Stream(q2_terms(Q2(-1, 1, 2))), n_out=5, max_in=3000)
check("(-1 + sqrt 2) o1 (-1 + sqrt 2) = 1 exactly (slopes sqrt2 sqrt2 = 2), and the stream never confirms a term "
      "after reading 3000 input terms", (-1) + (-1) + (-1) * (-1) + 1 * 1 * 1 * 2 == 1 and 1 * (1 - 1) + 1 * (1 - 1) == 0
      and z == [] and used == 3000)

print("\nH. How long it gets")
def flen(x): return len(str(x.numerator)) + (0 if x.denominator == 1 else 1 + len(str(x.denominator)))
def clen(ts): return len(str(ts[0])) + (0 if len(ts) == 1 else 2 + sum(len(str(t)) for t in ts[1:]) + 2 * (len(ts) - 2)) + 2
from math import gcd
pool = [F(p, q) for p in range(1, 1001) for q in range(1, 1001) if gcd(p, q) == 1]   # the same pool as 0.9.1
fl = statistics.mean(flen(x) for x in pool); cl = statistics.mean(clen(cf(x)) for x in pool)
terms = statistics.mean(len(cf(x)) for x in pool)
print(f"   fractions p/q in lowest terms, p, q <= 1000 ({len(pool)}), written [a0; a1, a2]: fraction {fl:.1f} chars, continued fraction {cl:.1f} chars, {terms:.1f} terms")
check("a miss, kept: for fractions the bracket form is longer than the fraction, more than twice (0.9.1's prime "
      "exponents: 13.5 against 6.8)", cl > 2 * fl)
# Lochs: about 0.97 terms per decimal digit for typical numbers; sqrt w and e beat it, pi near it
r = random.Random(7)
typ = [cf_dec(Decimal(r.randrange(10**300)) / Decimal(10**300), 400) for _ in range(20)]
# how many terms pin 100 decimal digits: count terms until the convergent denominator exceeds 10^50
def terms_for_digits(ts, digits=100):
    p0, q0, p1, q1 = 1, 0, ts[0], 1
    for i, t in enumerate(ts[1:], 1):
        p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
        if q1 * q1 > 10 ** digits: return i
    return None
per = statistics.mean(terms_for_digits(ts) for ts in typ) / 100
print(f"   typical numbers: {per:.2f} terms per decimal digit (Lochs' constant 0.97)")
check("typical numbers need about one term per decimal digit (0.9 to 1.05; Lochs 1964)", 0.9 < per < 1.05)
gk = sum(t == 1 for ts in typ for t in ts[1:]) / sum(len(ts) - 1 for ts in typ)
print(f"   share of terms equal to 1: {gk:.3f} (Gauss-Kuzmin 0.415)")
check("about 41.5% of a typical number's terms are 1 (Gauss-Kuzmin)", abs(gk - 0.415) < 0.02)

json.dump({"fraction_chars": round(fl, 2), "cf_chars": round(cl, 2), "cf_terms": round(terms, 2),
           "terms_per_digit": round(per, 3), "share_of_ones": round(gk, 3),
           "streams": streams}, open("results.json", "w"), indent=1)
print(f"\n{sum(results)} of {len(results)} pass")
