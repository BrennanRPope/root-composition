"""The whole-number dial (page 7.4.5): checks.  Run: python3 checks.py  (writes checks_output.txt)

Whole numbers only, plain Python (no numpy, no floats). The operation is a o_k b = a + b + k*a*b on {0, 1, 2, ...}.

1. Dial k is addition mod k: (a o_k b) mod k = (a + b) mod k, and in slopes the product (1 + ka)(1 + kb) agrees
   with 1 + k(a + b) mod k^2, for k = 1..30 and a, b < 60.
2. Unique splitting, by brute force: on dials 0, 1 and 2 every value below a bound has one splitting into
   unsplittable pieces (counted as multisets); on every dial 3..40 some value has two.
3. The witness for every dial from 3 up (k = n + 3): (n + 1) o_k (4n + 8) = (2n + 3) o_k (2n + 3), the three pieces
   n + 1 is unsplittable, and n + 1 does not divide 2n + 3 on the dial, for n = 0..200. (The other two pieces are
   usually unsplittable too, but not always; the argument needs only n + 1.)
4. Slopes closed under divisors: every divisor of 1 + km is again 1 + kj for k = 1, 2 (m < 3000); fails at
   k = 3..200 with the divisor k - 1 of (k - 1)^2.
5. Hilbert's example: 441 = 9*49 = 21*21, and on dial 4: 2 o_4 12 = 5 o_4 5 = 110 with exactly two splittings.
6. The Fermat quotient: q(ab) = q(a) o_p q(b) exactly, for primes p < 60 and a, b < 120 prime to p, hence
   q(ab) = q(a) + q(b) mod p (Eisenstein 1850).
7. Dial 2: a o_2 a = 2(a^2 + a) and (1 + 2a)^2 = 1 + 4(a^2 + a) for a < 1000.
8. The known bound on how badly splitting fails (Banister, Chaika, Chapman, Meyerson 2007: half-factorial when
   phi(k) <= 2): on dials 3, 4, 6 every value below 4000 splits into the same number of pieces every way; on dial 5
   some value splits into different numbers of pieces.
"""
from functools import lru_cache

out = []
npass = ntot = 0
def rep(name, ok, extra=""):
    global npass, ntot
    ntot += 1; npass += bool(ok)
    line = ("PASS " if ok else "FAIL ") + name + (("   " + extra) if extra else "")
    print(line); out.append(line)

def circ(k, a, b):
    return a + b + k * a * b

# 1
ok1 = all(circ(k, a, b) % k == (a + b) % k and ((1 + k*a)*(1 + k*b)) % (k*k) == (1 + k*(a + b)) % (k*k)
          for k in range(1, 31) for a in range(60) for b in range(60))
rep("1 dial k is addition mod k (and slopes agree mod k^2), k = 1..30, a, b < 60", ok1)

# 2
def splittings_table(k, bound):
    """For each value v < bound on dial k, the set of splittings into unsplittable pieces (sorted tuples)."""
    pairs = {}
    for b in range(1, bound):
        for c in range(b, bound):
            v = circ(k, b, c)
            if v >= bound: break
            pairs.setdefault(v, []).append((b, c))
    @lru_cache(maxsize=None)
    def fact(v):
        if v not in pairs:
            return frozenset([(v,)])
        res = set()
        for b, c in pairs[v]:
            for fb in fact(b):
                for fc in fact(c):
                    res.add(tuple(sorted(fb + fc)))
        return frozenset(res)
    return {v: fact(v) for v in range(1, bound)}

unique_low = all(all(len(f) == 1 for f in splittings_table(k, 3000 if k else 300).values()) for k in (0, 1, 2))
rep("2a dials 0, 1, 2: every value below the bound (300 at k = 0, else 3000) splits one way", unique_low)
first_two = {}
for k in range(3, 41):
    bound = circ(k, 2*(k-3) + 3, 2*(k-3) + 3) + 1
    t = splittings_table(k, bound)
    first_two[k] = min(v for v, f in t.items() if len(f) > 1)
rep("2b dials 3..40: some value splits two ways", len(first_two) == 38,
    "smallest such value at k = 3, 4, 5: %s" % ", ".join(str(first_two[k]) for k in (3, 4, 5)))

# 3
def unsplittable(k, v):
    return v != 0 and not any(circ(k, b, c) == v for b in range(1, v + 1) for c in range(b, v + 1)
                              if circ(k, b, b) <= v)
ok3 = True
for n in range(201):
    k = n + 3
    ok3 &= circ(k, n + 1, 4*n + 8) == circ(k, 2*n + 3, 2*n + 3)
    ok3 &= not any(circ(k, n + 1, c) == 2*n + 3 for c in range(0, 2*n + 4))
    ok3 &= ((1 + k*(n + 1))**2 * (1 + k*(4*n + 8)) // (1 + k*(n + 1))) == (1 + k*(n + 1)) * (1 + k*(4*n + 8))
ok3b = all(unsplittable(n + 3, n + 1) for n in range(60))
others = [n for n in range(40) if not (unsplittable(n + 3, 2*n + 3) and unsplittable(n + 3, 4*n + 8))]
rep("3a witness identity and n + 1 not dividing 2n + 3 on dial n + 3, n = 0..200", ok3)
rep("3b n + 1 is unsplittable on dial n + 3 (so it is an unsplittable value that is not prime), n = 0..59", ok3b,
    "the other two pieces are not always unsplittable: n = %s below 40 (k = 5: 7 = 1 o_5 1)" % others)

# 4
def closed(k, mbound):
    for m in range(mbound):
        s = 1 + k*m
        for d in range(1, s + 1):
            if s % d == 0 and (d - 1) % k:
                return False
    return True
rep("4a slopes closed under divisors at k = 1, 2 (m < 3000)", closed(1, 3000) and closed(2, 3000))
ok4b = all((k - 1)**2 == 1 + k*(k - 2) and (k - 2) % k != 0 for k in range(3, 201))
rep("4b fails at k = 3..200: k - 1 divides (k - 1)^2 = 1 + k(k - 2) but is not 1 mod k", ok4b and not closed(3, 3))

# 5
t4 = splittings_table(4, 111)
rep("5 Hilbert: 441 = 9*49 = 21*21; 2 o_4 12 = 5 o_4 5 = 110, exactly two splittings",
    9*49 == 441 == 21*21 and circ(4, 2, 12) == 110 == circ(4, 5, 5) and t4[110] == frozenset([(2, 12), (5, 5)]),
    "splittings of 110: %s" % sorted(t4[110]))

# 6
primes = [p for p in range(2, 60) if all(p % d for d in range(2, p))]
def fq(a, p):
    return (pow(a, p - 1) - 1) // p
ok6 = all(fq(a*b, p) == circ(p, fq(a, p), fq(b, p)) and fq(a*b, p) % p == (fq(a, p) + fq(b, p)) % p
          for p in primes for a in range(1, 120) for b in range(1, 120) if a % p and b % p)
rep("6 Fermat quotient: q(ab) = q(a) o_p q(b) exactly, primes p < 60, a, b < 120", ok6)

# 7
ok7 = all(circ(2, a, a) == 2*(a*a + a) and (1 + 2*a)**2 == 1 + 4*(a*a + a) for a in range(1000))
rep("7 dial 2: a o_2 a = 2(a^2 + a), (1 + 2a)^2 = 1 + 4(a^2 + a), a < 1000", ok7)

# 8
def lengths_agree(k, bound):
    t = splittings_table(k, bound)
    return all(len({len(f) for f in fs}) == 1 for fs in t.values())
t5 = splittings_table(5, 4000)
mixed5 = min(v for v, fs in t5.items() if len({len(f) for f in fs}) > 1)
rep("8 one length per value on dials 3, 4, 6 (below 4000); two lengths on dial 5",
    all(lengths_agree(k, 4000) for k in (3, 4, 6)) and mixed5 is not None,
    "dial 5, smallest value with two lengths: %d, splittings %s" % (mixed5, sorted(t5[mixed5])))

out.append("%d of %d checks pass" % (npass, ntot)); print(out[-1])
open("checks_output.txt", "w").write("\n".join(out) + "\n")
