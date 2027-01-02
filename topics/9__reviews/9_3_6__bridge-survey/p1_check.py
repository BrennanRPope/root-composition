"""P1 on this page: the corner sum at k = -1 of three solitons' weights is always above 0.

Expands T1 T2 T3 T123 - T12 T13 T23 in whole-number polynomials and compares it with the seven terms on the page,
then tries real Cauchy matrices in exact fractions. Standard library only, under a second.
"""
import random
from collections import Counter
from fractions import Fraction
from itertools import product

NAMES = "pqrxyz"
ONE = Counter({(0,) * 6: 1})
p, q, r, x, y, z = (Counter({tuple(int(i == j) for j in range(6)): 1}) for i in range(6))


def add(*terms):
    total = Counter()
    for term in terms:
        for powers, count in term.items():
            total[powers] += count
    return Counter({k: v for k, v in total.items() if v})


def neg(term):
    return Counter({k: -v for k, v in term.items()})


def mul(*terms):
    result = ONE
    for term in terms:
        new = Counter()
        for (k, v), (m, w) in product(result.items(), term.items()):
            new[tuple(i + j for i, j in zip(k, m))] += v * w
        result = Counter({k: v for k, v in new.items() if v})
    return result


a, b, c = (add(ONE, neg(t)) for t in (p, q, r))
t12, t13, t23 = (add(ONE, u, v, mul(f, u, v)) for u, v, f in ((x, y, a), (x, z, b), (y, z, c)))
t123 = add(ONE, x, y, z, mul(a, x, y), mul(b, x, z), mul(c, y, z), mul(a, b, c, x, y, z))
difference = add(mul(add(ONE, x), add(ONE, y), add(ONE, z), t123), neg(mul(t12, t13, t23)))
union = lambda u, v: add(u, v, neg(mul(u, v)))
table = add(
    mul(x, y, z, add(mul(p, q), mul(p, r), mul(q, r), neg(mul(p, q, r)))),
    mul(x, x, y, z, r, union(p, q)), mul(x, y, y, z, q, union(p, r)), mul(x, y, z, z, p, union(q, r)),
    mul(x, x, y, y, z, q, r, a), mul(x, x, y, z, z, p, r, b), mul(x, y, y, z, z, p, q, c))
same = add(difference, neg(table)) == Counter()
results = []


def report(claim, holds):
    results.append(holds)
    print("PASS" if holds else "FAIL", claim)


report("the top less the bottom is exactly the page's table, seven terms in x, y, z", same and len({k[3:] for k in difference}) == 7)


def det(m):
    return sum((-1) ** j * m[0][j] * det([row[:j] + row[j + 1:] for row in m[1:]]) for j in range(len(m))) if m else Fraction(1)


rng, tried, above, scaled = random.Random(1), 0, True, True
while tried < 3000:
    k = [Fraction(n, rng.randint(1, 99)) for n in rng.sample(range(100, 999), 3)]
    if len(set(k)) < 3:
        continue
    tried += 1
    w = [Fraction(rng.randint(1, 999), rng.randint(1, 999)) for _ in range(3)]
    m = [[w[j] * 2 * k[j] / (k[i] + k[j]) for j in range(3)] for i in range(3)]
    s = lambda *on: det([[int(i == j) + m[i][j] for j in on] for i in on])
    above &= s(0) * s(1) * s(2) * s(0, 1, 2) > s(0, 1) * s(0, 2) * s(1, 2)
    # the symmetric form has c_i c_j / (k_i + k_j)^2 where this one has m_ij m_ji, and the same diagonal
    scaled &= all(m[i][j] * m[j][i] == w[i] * 2 * k[i] * w[j] * 2 * k[j] / (k[i] + k[j]) ** 2 for i in range(3) for j in range(3))
    scaled &= m[0][1] * m[1][2] * m[2][0] == m[1][0] * m[2][1] * m[0][2]
report(f"{tried:,} random Cauchy matrices, in exact fractions: the ratio in the log is above 1 each time", above)
report("their corner determinants are those of a symmetric matrix, sqrt(c_i c_j)/(k_i + k_j)", scaled)

fa, fb, fc = Fraction(19, 100), Fraction(258, 100), Fraction(152, 100)  # pairs 12, 13, 23
u, v, t = Fraction(776, 100), Fraction(5), Fraction(492, 100)
pairs = (1 + u + v + fa * u * v) * (1 + u + t + fb * u * t) * (1 + v + t + fc * v * t)
triple = 1 + u + v + t + fa * u * v + fb * u * t + fc * v * t + fa * fb * fc * u * v * t
ratio = (1 + u) * (1 + v) * (1 + t) * triple / pairs
report(f"pairs of both kinds can go below 0: the ratio is {ratio}, about {float(ratio):.3f}", ratio < 1)

print(f"{sum(results)} of {len(results)} pass")
assert all(results)
