"""Congruence monoids on the dial (page 7.4.6): checks.  Run: python3 checks.py  (writes checks_output.txt)

Whole numbers and exact fractions only (fractions.Fraction), plain Python. M(a, b) is {1} with a, a + b, a + 2b, ...
under multiplying, for a residue 1 <= a <= b with a*a = a mod b.

1. Every congruence monoid is the origin-moved rule: (a + bx)(a + by) = a + b(c + ax + ay + bxy) with a*a = a + bc,
   every b <= 40, every residue a, x, y < 40.
2. Moving the origin to e = (1 - a)/b turns that rule into dial b exactly, and e is its identity (exact fractions).
3. The origin is a whole number exactly when a = 1 (every b <= 200, every residue).
4. Multiples raise the dial: (mx) o_k (my) = m (x o_km y), k, m, x, y < 25; multiples of k on dial k are dial k^2.
5. The relabelling invariant on small values: dials 0, 1, 2 split uniquely and dials 3..12 don't (below 3000), so
   no low dial is a relabelling of a high one (the Lean proves this for every pair).
6. How badly splitting fails is set by the units mod k (known: Halter-Koch 1991; Geroldinger and Halter-Koch 2006):
   for k = 3..20 we compute the Davenport constant D of the unit group mod k by brute force, build the textbook
   element prod(p_i q_i) from a longest minimal zero-sum sequence (p_i a prime in class g_i, q_i one in class
   1/g_i), and confirm by listing every splitting that it splits into 2 pieces and into D pieces: elasticity at
   least D/2 on every such dial, the known value.
(The one-length dials 3, 4 and 6 are page 7.4.5's check 8; not repeated here.)
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd

out = []
npass = ntot = 0
def rep(name, ok, extra=""):
    global npass, ntot
    ntot += 1; npass += bool(ok)
    line = ("PASS " if ok else "FAIL ") + name + (("   " + extra) if extra else "")
    print(line); out.append(line)

circ = lambda k, a, b: a + b + k*a*b
residues = lambda b: [a for a in range(1, b + 1) if (a*a - a) % b == 0]

# 1
ok = True
for b in range(1, 41):
    for a in residues(b):
        c = (a*a - a)//b
        for x in range(40):
            for y in range(40):
                ok &= (a + b*x)*(a + b*y) == a + b*(c + a*x + a*y + b*x*y)
rep("1 origin-moved rule: (a+bx)(a+by) = a + b(c + ax + ay + bxy), b <= 40", ok)

# 2
ok = True
for b in range(1, 41):
    for a in residues(b):
        c = (a*a - a)//b; e = Fraction(1 - a, b)
        star = lambda x, y: c + a*x + a*y + b*x*y
        for x in range(-10, 15):
            ok &= star(x, e) == x
            for y in range(-10, 15):
                ok &= star(x, y) - e == circ(b, x - e, y - e)
rep("2 moving the origin to e = (1 - a)/b gives dial b exactly; e is the identity", ok)

# 3
ok = all(((1 - a) % b == 0) == (a == 1) for b in range(2, 201) for a in residues(b))
ex = [(b, a, str(Fraction(1 - a, b))) for b in (6, 10, 12) for a in residues(b)]
rep("3 the origin is a whole number exactly at a = 1 (b <= 200)", ok, "origins: " + "; ".join("M(%d,%d): %s" % (a, b, e) for b, a, e in ex))

# 4
ok = all(circ(k, m*x, m*y) == m*circ(k*m, x, y) for k in range(25) for m in range(25) for x in range(25) for y in range(25))
rep("4 multiples raise the dial: (mx) o_k (my) = m (x o_km y)", ok)

# 5 unique splitting (multisets of atoms) below a bound
def splittings_counts(k, N):
    atoms = []
    fac = [[] for _ in range(N)]  # list of sorted tuples
    fac[0] = [()]
    for v in range(1, N):
        res = set()
        for b in atoms:
            if b > v: break
            # v = b o c  =>  c = (v - b)/(1 + k b)
            if (v - b) % (1 + k*b) == 0:
                c = (v - b)//(1 + k*b)
                if c == 0: continue
                for f in fac[c]:
                    res.add(tuple(sorted(f + (b,))))
        if not res:
            atoms.append(v); res = {(v,)}
        fac[v] = sorted(res)
    return fac
low_ok = all(all(len(f) == 1 for f in splittings_counts(k, 3000)[1:]) for k in (0, 1, 2))
high_ok = all(any(len(f) > 1 for f in splittings_counts(k, 3000)[1:]) for k in range(3, 13))
rep("5 dials 0-2 split uniquely below 3000, dials 3-12 don't: no low dial relabels a high one", low_ok and high_ok)

# 6 Davenport constant of the units mod k, and the textbook element that splits into 2 and into D pieces
def units(k): return [g for g in range(1, k) if gcd(g, k) == 1]
def davenport(k):
    """D = 1 + the longest sequence of units mod k with no nonempty subproduct equal to 1, by depth-first search;
    returns D and a minimal product-one sequence of that length (the longest such, completed by one inverse)."""
    G = [g for g in units(k) if g != 1 % k]
    best = []
    def dfs(start, seq, subs):
        nonlocal best
        if len(seq) > len(best): best = list(seq)
        for i in range(start, len(G)):
            g = G[i]
            new = subs | {g} | {s*g % k for s in subs}
            if 1 % k in new: continue
            seq.append(g); dfs(i, seq, new); seq.pop()
    dfs(0, [], frozenset())
    prod = 1
    for g in best: prod = prod*g % k
    return len(best) + 1, best + [pow(prod, -1, k)]
def class_lengths(k, seq):
    """Every number of pieces in a splitting of a product of primes with these classes mod k (transfer: only the
    classes matter). Pieces are minimal product-one subsequences; memoised on the count vector."""
    from functools import lru_cache
    from itertools import product as cart
    els = sorted(set(seq)); idx = {g: i for i, g in enumerate(els)}
    start = [0]*len(els)
    for g in seq: start[idx[g]] += 1
    def prod_of(v):
        p = 1
        for g, c in zip(els, v): p = p*pow(g, c, k) % k
        return p
    def is_atom(v):
        if sum(v) == 0 or prod_of(v) != 1 % k: return False
        for w in cart(*[range(c + 1) for c in v]):
            if 0 < sum(w) < sum(v) and prod_of(w) == 1 % k: return False
        return True
    @lru_cache(None)
    def ls(v):
        if sum(v) == 0: return frozenset([0])
        first = next(i for i, c in enumerate(v) if c)
        res = set()
        for w in cart(*[range(c + 1) for c in v]):
            if w[first] and is_atom(w):
                for l in ls(tuple(a - b for a, b in zip(v, w))): res.add(l + 1)
        return frozenset(res)
    return sorted(ls(tuple(start)))
def prime_lengths(k, primes):
    """The same count straight from whole numbers: every splitting of prod(primes) into elements of 1 + kN that
    split no further (subsets of the primes whose product is 1 mod k and has no smaller such subset)."""
    from functools import lru_cache
    n = len(primes); full = (1 << n) - 1
    good = set()
    for m in range(1, full + 1):
        p = 1
        for i in range(n):
            if m >> i & 1: p = p*primes[i] % k
        if p == 1 % k: good.add(m)
    def proper_good_sub(m):
        s = (m - 1) & m
        while s:
            if s in good: return True
            s = (s - 1) & m
        return False
    atom = {m for m in good if not proper_good_sub(m)}
    @lru_cache(None)
    def ls(m):
        if m == 0: return frozenset([0])
        low = m & -m; res = set(); s = m
        while s:
            if s & low and s in atom:
                for l in ls(m ^ s): res.add(l + 1)
            s = (s - 1) & m
        return frozenset(res)
    return sorted(ls(full))
def prime_in_class(k, g, used):
    n = 2
    while True:
        if n % k == g and n not in used and all(n % d for d in range(2, int(n**0.5) + 1)): return n
        n += 1
rows = []; ok = True; crossed = []
for k in range(3, 21):
    D, S = davenport(k)
    seq = S + [pow(g, -1, k) for g in S]
    L = class_lengths(k, seq)
    ok &= min(L) == 2 and max(L) == D
    if 2*D <= 12:
        used = set(); P = []
        for g in seq:
            p = prime_in_class(k, g, used); used.add(p); P.append(p)
        ok &= prime_lengths(k, P) == L; crossed.append(k)
    rows.append("k=%d D=%d lengths %s" % (k, D, L))
rep("6 the textbook element splits into 2 and into D(units mod k) pieces, so elasticity >= D/2, k = 3..20",
    ok, "whole-number cross-check at k = %s | " % crossed + " | ".join(rows))

out.append("%d of %d checks pass" % (npass, ntot))
print(out[-1])
open(__file__.replace("checks.py", "checks_output.txt"), "w").write("\n".join(out) + "\n")
