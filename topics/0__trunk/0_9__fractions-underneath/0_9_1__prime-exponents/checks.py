#!/usr/bin/env python3
"""Checks for 0.9.1, prime exponents: the fraction core with one axis per prime.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_9_1__PrimeExponents.lean, plus what Lean does not carry:
the converse of the square rule (unique factorisation), the independence of the turn axes, the class-number edge,
and how long the notation gets. Exact fractions throughout. Evidence, not proof.
"""
import random, itertools, statistics, json
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint, primerange

random.seed(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

# ---------- arrows
def arrow(x):
    """sign and sparse exponent dict of a nonzero fraction"""
    x = F(x); assert x != 0
    e = dict(factorint(abs(x.numerator)))
    for p, k in factorint(x.denominator).items(): e[p] = e.get(p, 0) - k
    e.pop(1, None)
    return (1 if x > 0 else -1), {p: k for p, k in e.items() if k}
def named(sign, e):
    x = F(sign)
    for p, k in e.items(): x *= F(p) ** k
    return x
def addv(e, f):
    g = dict(e)
    for p, k in f.items(): g[p] = g.get(p, 0) + k
    return {p: k for p, k in g.items() if k}
def rq(n=60):
    while True:
        x = F(random.randint(-n, n), random.randint(1, n))
        if x: return x

print("A. Arrows")
ok = all(named(*arrow(x)) == x for x in (rq(500) for _ in range(400)))
check("every nonzero fraction is named by exactly its sign and arrow (400 random, round trip)", ok)
ok = True
for _ in range(400):
    x, y = rq(), rq(); sx, ex = arrow(x); sy, ey = arrow(y)
    ok &= arrow(x * y) == (sx * sy, addv(ex, ey))
check("multiplying fractions adds arrows and multiplies signs (400 random pairs)", ok)

print("\nB. The operation is adding arrows on slopes")
def op(k, a, b): return a + b + k * a * b
ok = True; tried = 0
for _ in range(400):
    k, a, b = rq(9), rq(), rq()
    ma, mb = 1 + k * a, 1 + k * b
    if ma == 0 or mb == 0: continue
    tried += 1
    sa, ea = arrow(ma); sb, eb = arrow(mb)
    ok &= arrow(1 + k * op(k, a, b)) == (sa * sb, addv(ea, eb))
check(f"a ∘ₖ b's slope has the sum of the two slope arrows ({tried} random k, a, b)", ok)
ok = True
for _ in range(200):
    k, a = rq(9), rq()
    m = 1 + k * a
    if m == 0: continue
    s, e = arrow(m); inv = (named(s, {p: -v for p, v in e.items()}) - 1) / k
    ok &= op(k, a, inv) == 0
check("the reversed arrow (same sign) names the element that undoes a", ok)
k = F(3, 7); a = F(2, 5); acc = F(0)
for n in range(1, 9):
    acc = op(k, acc, a)
s1, e1 = arrow(1 + k * a); s8, e8 = arrow(1 + k * acc)
check(f"composing a with itself 8 times multiplies its arrow by 8: slope {1 + k*a} has {e1}, "
      f"8-fold has {e8}", e8 == {p: 8 * v for p, v in e1.items()} and s8 == s1 ** 8)

print("\nC. The cost: the shift by one")
check("n and n + 1 share no prime for every n up to 100000", all(gcd(n, n + 1) == 1 for n in range(1, 100001)))
ok = True; kept = 0; N = 0
for _ in range(400):
    a = rq(300)
    if a == -1: continue
    sa, ea = arrow(a); sb, eb = arrow(1 + a)
    num_a = {p for p, v in ea.items() if v > 0}; num_b = {p for p, v in eb.items() if v > 0}
    den_a = {p: v for p, v in ea.items() if v < 0}; den_b = {p: v for p, v in eb.items() if v < 0}
    ok &= not (num_a & num_b) and den_a == den_b
check("1 + a keeps a's denominator axes exactly and shares no numerator axis with a (400 random a)", ok)

print("\nD. Pulls: the square rule is a parity rule")
def is_sq(x):
    return x > 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator
ok = True; agree = 0
for _ in range(1000):
    w, w2 = abs(rq(40)), abs(rq(40))
    s, e = arrow(w / w2)
    even = all(v % 2 == 0 for v in e.values())
    ok &= (even == is_sq(w / w2)); agree += 1
check(f"w/w′ is a square exactly when the arrow of w minus the arrow of w′ is all even ({agree} random pairs, both "
      "directions; the converse is unique factorisation, not in Lean)", ok)
def kernel(w):
    s, e = arrow(w); return tuple(sorted(p for p, v in e.items() if v % 2))
classes = {}
for w in range(1, 31): classes.setdefault(kernel(F(w)), []).append(w)
check(f"pulls 1..30 fall into {len(classes)} classes by parity; pulls 1 and 4 share one, 1 and 2 don't "
      f"(class of 1: {classes[()]})", kernel(F(1)) == kernel(F(4)) and kernel(F(1)) != kernel(F(2)))

print("\nE. Boosts: Doppler factors")
def boostOf(r): return ((r + 1 / r) / 2, (r - 1 / r) / 2)
def bmul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0])
ok = True
for _ in range(300):
    r, s = rq(), rq()
    g, h = boostOf(r)
    ok &= g * g - h * h == 1 and bmul(boostOf(r), boostOf(s)) == boostOf(r * s) and boostOf(g + h) == (g, h)
check("every fraction boost is its Doppler factor's, and boosts compose by multiplying Doppler factors (300)", ok)
r = F(3, 2); g, h = boostOf(r)
check(f"Doppler factor 3·2⁻¹ gives speed h/g = {h/g} = (r² − 1)/(r² + 1)",
      h / g == (r * r - 1) / (r * r + 1))

print("\nF. Turns: z/z̄ over the Gaussian primes")
def tmul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def turnOf(a, b):
    n = F(a * a + b * b); return (F(a * a - b * b) / n, F(2 * a * b) / n)
def gauss_prime(p):  # a + bi with a > b > 0, a² + b² = p, for p = 1 mod 4
    for b in range(1, isqrt(p) + 1):
        a2 = p - b * b; a = isqrt(a2)
        if a * a == a2 and a > b: return a, b
P = [p for p in primerange(3, 401) if p % 4 == 1]
axes = {p: turnOf(*gauss_prime(p)) for p in P}
def ts(t): return f"({t[0]}, {t[1]})"
check(f"axes for primes 1 mod 4: 5 ↦ {ts(axes[5])}, 13 ↦ {ts(axes[13])}; 1 + i ↦ {ts(turnOf(1, 1))} (quarter turn)",
      axes[5] == (F(3, 5), F(4, 5)) and axes[13] == (F(5, 13), F(12, 13)) and turnOf(1, 1) == (0, 1))
# every turn with denominator ≤ D is a quarter turn times a product of axis powers
D = 400
def tpow(x, n):
    y = (F(1), F(0)); base = x if n >= 0 else (x[0], -x[1])
    for _ in range(abs(n)): y = tmul(y, base)
    return y
turns = set()
for c in range(1, D + 1):
    for a in range(0, c + 1):
        b2 = c * c - a * a; b = isqrt(b2)
        if b * b == b2:
            for sa, sb in itertools.product((1, -1), repeat=2):
                turns.add((F(sa * a, c), F(sb * b, c)))
def decompose(t):
    den = t[0].denominator
    fac = factorint(den)
    if any(p % 4 != 1 for p in fac): return None
    for signs in itertools.product(*[(v, -v) for v in fac.values()]):
        y = (F(1), F(0))
        for p, n in zip(fac, signs): y = tmul(y, tpow(axes[p], n))
        for q in range(4):
            if tmul(y, tpow((F(0), F(1)), q)) == t: return (q, dict(zip(fac, signs)))
    return None
decs = {t: decompose(t) for t in turns}
check(f"all {len(turns)} fraction turns with denominator ≤ {D} are a quarter turn times powers of the axes",
      all(d is not None for d in decs.values()))
check("and the arrow is unique: distinct (quarter turn, arrow) give distinct turns",
      len({(d[0], tuple(sorted(d[1].items()))) for d in decs.values()}) == len(turns))
check("no turn has a denominator with a prime 3 mod 4 or the prime 2 (D ≤ 400)",
      all(all(p % 4 == 1 for p in factorint(t[0].denominator)) for t in turns))
check("the third turn (−1/2, s) is not among them (needs √3)", not any(t[0] == F(-1, 2) for t in turns))

print("\nF′. Where arrows on elements stop: pull 5")
norms = {x * x + 5 * y * y for x in range(-10, 11) for y in range(-10, 11)}
check("in ℚ(√−5), 6 = 2·3 = (1 + √−5)(1 − √−5) and no element has norm 2 or 3, so 2 and 3 have no element "
      "factors: unique factorisation fails (class number 2; known)",
      2 not in norms and 3 not in norms and (1 + 5) == 6)

print("\nG. Drift: sizes multiply, ghost ratios add")
def dmul(x, y): return (x[0]*y[0], x[0]*y[1] + x[1]*y[0])
ok = True
for _ in range(300):
    x, y = (rq(), rq()), (rq(), rq())
    z = dmul(x, y)
    ok &= z[0] == x[0] * y[0] and z[1] / z[0] == x[1] / x[0] + y[1] / y[0]
check("dual values: the size multiplies (its arrow adds), the ghost ratio b/a adds as a plain fraction (300)", ok)

print("\nH. How long the notation gets")
SUP = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")
def sparse(x):
    s, e = arrow(x)
    if not e: return "1" if s > 0 else "−1"
    body = "·".join(f"{p}" + ("" if v == 1 else str(v).translate(SUP)) for p, v in sorted(e.items()))
    return ("−" if s < 0 else "") + body
def frac(x): return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
def dense_len(x):
    s, e = arrow(x); top = max(e) if e else 2
    return len(str([e.get(p, 0) for p in primerange(2, top + 1)]))
stats = {}
for N in (10, 100, 1000):
    xs = [F(p, q) for p in range(1, N + 1) for q in range(1, N + 1) if gcd(p, q) == 1]
    if len(xs) > 40000: xs = random.sample(xs, 40000)
    ls = [len(sparse(x)) for x in xs]; lf = [len(frac(x)) for x in xs]; ld = [dense_len(x) for x in xs]
    sh = sum(a < b for a, b in zip(ls, lf)); eq = sum(a == b for a, b in zip(ls, lf))
    stats[N] = dict(n=len(xs), sparse=statistics.mean(ls), frac=statistics.mean(lf), dense=statistics.mean(ld),
                    shorter=sh / len(xs), same=eq / len(xs), longer=1 - (sh + eq) / len(xs))
    print(f"   p, q ≤ {N}: mean length sparse {stats[N]['sparse']:.2f}, fraction {stats[N]['frac']:.2f}, "
          f"dense list {stats[N]['dense']:.1f}; sparse shorter {sh/len(xs):.0%}, same {eq/len(xs):.0%}")
ex = {x: sparse(x) for x in (F(8, 5), F(360, 7), F(1024, 243), F(97, 89), F(6, 35))}
print("   examples: " + ", ".join(f"{frac(x)} = {s}" for x, s in ex.items()))
ratio = stats[1000]['sparse'] / stats[1000]['frac']
check(f"a miss, kept: the sparse form is about twice as long as the fraction ({stats[1000]['sparse']:.1f} vs "
      f"{stats[1000]['frac']:.1f} characters at p, q ≤ 1000, ratio {ratio:.2f}), not about the same as first guessed; "
      f"the dense list is far longer still", 1.6 < ratio < 2.4 and stats[1000]['dense'] > 10 * stats[1000]['frac'])
smooth = [F(2**a * 3**b * 5**c) for a in range(11) for b in range(7) for c in range(5)]
wins = [x for x in smooth if len(sparse(x)) < len(frac(x))]
powers = [F(2**a) for a in range(1, 41)]
pw = sum(len(sparse(x)) < len(frac(x)) for x in powers)
check(f"sparse wins only on high powers: {len(wins)} of {len(smooth)} numbers 2ᵃ3ᵇ5ᶜ (e.g. "
      f"{', '.join(frac(x) + ' = ' + sparse(x) for x in wins[:2])}), and {pw} of 40 powers of 2 from 2¹ up",
      0 < len(wins) < len(smooth) // 2 and pw >= 30)
json.dump({str(k): v for k, v in stats.items()}, open("lengths.json", "w"), indent=1)

print(f"\n{sum(results)} of {len(results)} pass")
