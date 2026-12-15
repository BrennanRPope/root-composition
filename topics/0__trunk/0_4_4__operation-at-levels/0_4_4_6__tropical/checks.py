"""Checks for 0.4.4.6, the operation in tropical numbers.

Exact arithmetic only (Python Fractions and integers): no floating point, no real numbers.
A p-adic valuation v_p(x) is the power of p in x (numerator minus denominator), and v_p(0) = INF.
Tropical numbers here are min-plus: tropical + is min, tropical x is +, tropical zero is INF.
Run through tools/run_checks.py.
"""
import random
from fractions import Fraction as F

INF = None  # the tropical zero, +infinity


def tadd(x, y):  # tropical addition = min
    if x is INF:
        return y
    if y is INF:
        return x
    return min(x, y)


def tmul(x, y):  # tropical multiplication = +
    if x is INF or y is INF:
        return INF
    return x + y


def tle(x, y):  # the usual order on Z with +infinity on top
    if y is INF:
        return True
    if x is INF:
        return False
    return x <= y


def tcirc(K, A, B):  # the operation read in tropical numbers: A + B + K*A*B, tropically
    return tadd(tadd(A, B), tmul(K, tmul(A, B)))


def vp(x, p):
    x = F(x)
    if x == 0:
        return INF
    n, d, v = x.numerator, x.denominator, 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def circ(k, a, b):
    return a + b + k * a * b


random.seed(20261215)


def rnd(p):
    # rationals with visible p-power, sometimes 0
    if random.random() < 0.05:
        return F(0)
    e = random.randint(-4, 4)
    u = F(random.choice([1, -1]) * random.randint(1, 40), random.randint(1, 40))
    return u * F(p) ** e


results = []


def check(name, ok, note=""):
    results.append((name, ok))
    print(f"{'PASS' if ok else 'FAIL'}  {name}  {note}")


N = 4000
PRIMES = [2, 3, 5]

# T1 the valuation bound, T2 equality off the tropical line, T3 slopes exact
t1 = t2 = t3 = True
eq_cases = tie_cases = strict_on_line = 0
for p in PRIMES:
    for _ in range(N):
        k, a, b = rnd(p), rnd(p), rnd(p)
        A, B, K = vp(a, p), vp(b, p), vp(k, p)
        lhs = vp(circ(k, a, b), p)
        T = tcirc(K, A, B)
        t1 &= tle(T, lhs)
        terms = [A, B, tmul(K, tmul(A, B))]
        attained = sum(1 for t in terms if t == T)
        if attained == 1:
            eq_cases += 1
            t2 &= (lhs == T)
        else:
            tie_cases += 1
            if lhs != T:
                strict_on_line += 1
        t3 &= vp(1 + k * circ(k, a, b), p) == tmul(vp(1 + k * a, p), vp(1 + k * b, p))
check("T1 v(a o_k b) >= tropical (v a) o_(v k) (v b), p = 2, 3, 5", t1, f"{3*N} samples")
check("T2 equality whenever the tropical minimum is attained once", t2, f"{eq_cases} such samples")
check("T2b on the tropical line (a tie) the bound can be strict", strict_on_line > 0,
      f"{strict_on_line} of {tie_cases} ties strict")
check("T3 slopes exact: v(1 + k(a o b)) = v(1 + k a) + v(1 + k b)", t3)

# T4 the tropical operation keeps the operation's rules: either order, grouping, identity INF
G = list(range(-5, 6)) + [INF]
t4c = all(tcirc(K, A, B) == tcirc(K, B, A) for K in G for A in G for B in G)
t4a = all(tcirc(K, tcirc(K, A, B), C) == tcirc(K, A, tcirc(K, B, C)) for K in G for A in G for B in G for C in G)
t4i = all(tcirc(K, A, INF) == A for K in G for A in G)
check("T4a tropical composition: either order", t4c)
check("T4b tropical composition: grouping", t4a)
check("T4c tropical composition: INF (the tropical zero) does nothing", t4i)


def tslope(K, A):  # the slope 1 + k a read tropically: min(0, K + A)
    return tadd(0, tmul(K, A))


t5 = all(tslope(K, tcirc(K, A, B)) == tmul(tslope(K, A), tslope(K, B)) for K in G for A in G for B in G)
check("T5 tropical slopes multiply: S(A o B) = S(A) + S(B), S(A) = min(0, K + A)", t5)

# T6 no wall: a tropical slope is never the tropical zero; and -K is not absorbing
t6 = all(tslope(K, A) is not INF for K in G for A in G)
check("T6a no tropical slope is INF (no flat line, so no wall)", t6)
check("T6b the would-be wall -K does not absorb: T_0(3, 0) = 0 but T_0(-2, 0) = -2",
      tcirc(0, 3, 0) == 0 and tcirc(0, -2, 0) == -2)

# T7 above the crease (K + A >= 0) composing is tropical addition (min)
t7 = all(tcirc(K, A, B) == tadd(A, B) for K in range(-5, 6) for A in range(-5, 6) for B in G if K + A >= 0)
check("T7 where K + A >= 0, A o_K B = min(A, B)", t7)
t7b = all(tcirc(K, A, A) == A for K in range(-5, 6) for A in range(-5, 6) if K + A >= 0)
check("T7b there it is idempotent: A o A = A", t7b)

# T8 the wall's valuation is minus the dial's
t8 = True
for p in PRIMES:
    for _ in range(N):
        k = rnd(p)
        if k == 0:
            continue
        t8 &= vp(F(-1) / k, p) == -vp(k, p)
check("T8 v(-1/k) = -v(k): the tropical line's vertex (-v k, -v k) is the wall's valuation", t8)

# T9 the three regions meet at (-K, -K): which term wins
K = 0
win = {}
for A in range(-6, 7):
    for B in range(-6, 7):
        terms = {"A": A, "B": B, "K+A+B": K + A + B}
        m = min(terms.values())
        w = [n for n, t in terms.items() if t == m]
        win[(A, B)] = w
t9 = (win[(2, 5)] == ["A"] and win[(5, 2)] == ["B"] and win[(-3, -4)] == ["K+A+B"]
      and sorted(win[(0, 0)]) == ["A", "B", "K+A+B"])
check("T9 at K = 0 the three winning regions meet only at the vertex (0, 0)", t9)

print(f"\n{sum(ok for _, ok in results)}/{len(results)} pass")
