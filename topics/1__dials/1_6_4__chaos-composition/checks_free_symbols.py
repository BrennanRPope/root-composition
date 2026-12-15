"""Free-symbol check of the weighted-average proof (README §6, "Why the count is exact", Dec 15 2026).

Each branch is f_i(x) = s_i*x + (1 - s_i)*c_k, with the slopes s_i and the centres c_k left as free symbols
(no numbers, so no accidental collisions). A composite's translation is a sum of signed terms
c_k * (product of slopes); it is stored exactly as a set of (centre, exponent vector, coefficient).
We count distinct composites of each length and compare with the Cartier-Foata count, the t^n
coefficient of 1/mu(t), mu(t) = 1 + sum over centre classes of ((1 - t)^m - 1).
Integers only: no floats, no real numbers.
"""
import itertools


def composite_translation(word, classes):
    """Translation of f_{w1} o f_{w2} o ... o f_{wn}, as a frozenset of (centre, exponents, coefficient)."""
    stretch = [0] * len(classes)          # exponent vector of the stretch built up so far
    terms = {}
    for i in word:                       # term: stretch * (1 - s_i) * c_k
        k = classes[i]
        before = tuple(stretch)
        stretch[i] += 1
        after = tuple(stretch)
        terms[(k, before)] = terms.get((k, before), 0) + 1
        terms[(k, after)] = terms.get((k, after), 0) - 1
    return frozenset((key, c) for key, c in terms.items() if c != 0)


def distinct_composites(classes, n):
    return len({composite_translation(w, classes) for w in itertools.product(range(len(classes)), repeat=n)})


def binom(m, j):
    out = 1
    for r in range(j):
        out = out * (m - r) // (r + 1)
    return out


def cartier_foata_counts(sizes, N):
    """t^n coefficients of 1/mu(t), mu = 1 + sum_k ((1 - t)^m_k - 1), by integer series division."""
    mu = [0] * (N + 1)
    mu[0] = 1
    for m in sizes:
        for j in range(1, min(m, N) + 1):
            mu[j] += (-1) ** j * binom(m, j)
    inv = [0] * (N + 1)
    inv[0] = 1
    for n in range(1, N + 1):
        inv[n] = -sum(mu[j] * inv[n - j] for j in range(1, n + 1))
    return inv[1:]


PATTERNS = [
    ("2 maps, one centre", [0, 0], 7),
    ("2 maps, two centres", [0, 1], 7),
    ("3 maps, two share", [0, 0, 1], 7),
    ("3 maps, three centres", [0, 1, 2], 6),
    ("4 maps, two pairs", [0, 0, 1, 1], 6),
    ("4 maps, a pair and two singles", [0, 0, 1, 2], 6),
    ("4 maps, three share", [0, 0, 0, 1], 6),
]

passed = 0
for name, classes, N in PATTERNS:
    sizes = [classes.count(k) for k in sorted(set(classes))]
    got = [distinct_composites(classes, n) for n in range(1, N + 1)]
    want = cartier_foata_counts(sizes, N)
    ok = got == want
    passed += ok
    print(f"{'PASS' if ok else 'FAIL'}  {name}: free-symbol composites {got}, Cartier-Foata {want}")
print(f"{passed} of {len(PATTERNS)} pass")
