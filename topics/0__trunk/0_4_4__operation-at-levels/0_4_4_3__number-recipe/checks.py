#!/usr/bin/env python3
"""Checks for 0.4.4.3, the number recipe: how a number system is built and where the operation stops it.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_4_4_3__NumberRecipe.lean (A to D), plus checks
of the cited classifications the landscape map uses (Bott periodicity of Clifford algebras by the trace-form
signature; the doubling tower's first failure of grouping). Exact integer and fraction arithmetic
(fractions.Fraction); no floats in any verdict. Evidence, not proof: the Lean file holds the proofs.
"""
import itertools
import random
from fractions import Fraction as F

results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

random.seed(20261208)

# ---------- A. Any table: associator of the operation = k^2 x associator of the table ----------
def tmul(T, a, b):
    n = len(a)
    return [sum(a[i] * b[j] * T[i][j][l] for i in range(n) for j in range(n)) for l in range(n)]
def add(*vs):
    return [sum(c) for c in zip(*vs)]
def scale(k, v):
    return [k * c for c in v]
def circ(T, k, a, b):
    return add(a, b, scale(k, tmul(T, a, b)))

ok_id, ok_comm, n_tables = True, True, 0
for trial in range(40):
    n = 3
    T = [[[random.randint(-2, 2) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    k = F(random.randint(-3, 3) or 1, random.randint(1, 3))
    for _ in range(5):
        a, b, c = ([F(random.randint(-3, 3)) for _ in range(n)] for _ in range(3))
        lhs = add(circ(T, k, circ(T, k, a, b), c), scale(-1, circ(T, k, a, circ(T, k, b, c))))
        tab = add(tmul(T, tmul(T, a, b), c), scale(-1, tmul(T, a, tmul(T, b, c))))
        ok_id &= lhs == scale(k * k, tab)
        comm = add(circ(T, k, a, b), scale(-1, circ(T, k, b, a)))
        ok_comm &= comm == scale(k, add(tmul(T, a, b), scale(-1, tmul(T, b, a))))
    n_tables += 1
check("operation's grouping defect = k^2 x table's grouping defect (%d random 3-unit tables, fraction dials)" % n_tables, ok_id)
check("operation's order defect = k x table's order defect (same tables)", ok_comm)
ok0 = all(circ(T, F(2), [F(0)] * 3, v) == v for v in ([F(1), F(-2), F(3)], [F(0), F(5), F(-1)]))
check("0 is the operation's do-nothing value on a table with no unit (last random table)", ok0)
a, b = [F(1), F(2), F(-1)], [F(3), F(0), F(2)]
k = F(3, 2)
check("the table is read back from the operation: ab = (a o b - a - b)/k",
      tmul(T, a, b) == scale(1 / k, add(circ(T, k, a, b), scale(-1, a), scale(-1, b))))

# ---------- B. One unit over fractions: zero divisors iff Delta is a square ----------
def pmul(p, q, a, b):
    return (a[0]*b[0] + q*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + p*a[1]*b[1])
def is_square(D):
    if D < 0: return False
    r = int(D ** 0.5)
    while r * r > D: r -= 1
    while (r + 1) * (r + 1) <= D: r += 1
    return r * r == D
def has_zero_divisors(p, q, R=6):
    pts = [(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if (x, y) != (0, 0)]
    return any(pmul(p, q, a, b) == (0, 0) for a in pts for b in pts)
agree, fourth = True, []
for p in range(-3, 4):
    for q in range(-3, 4):
        D = p * p + 4 * q
        agree &= has_zero_divisors(p, q) == is_square(D)
        if D > 0 and not is_square(D): fourth.append((p, q, D))
check("zero divisors found exactly when Delta = p^2 + 4q is a square (49 planes, p, q in -3..3; integer Delta)", agree)
check("the fourth case occurs: Delta > 0 but not a square, a field (%d planes, e.g. %s)" % (len(fourth), fourth[:3]), len(fourth) > 0)
t = 3  # witness pair from wall_iff when Delta = t^2: u^2 = 2u + ... take p = 1, q = 2, Delta = 9
check("wall_iff witness: (t + p - 2u)(t - p + 2u) = 0 for p = 1, q = 2, t = 3",
      pmul(1, 2, (t + 1, -2), (t - 1, 2)) == (0, 0))
pell = [(1, 0)]
for _ in range(8):
    x, y = pell[-1]; pell.append((3 * x + 4 * y, 2 * x + 3 * y))
check("Pell step keeps x^2 - 2y^2 = 1 (9 terms: %s ...)" % pell[:4], all(x * x - 2 * y * y == 1 for x, y in pell))
check("slope^2 misses 2 by exactly 1/y^2 on every Pell value, so it tends to the cone and never reaches it",
      all(F(x, y) ** 2 - 2 == F(1, y * y) for x, y in pell[1:]))

# ---------- C. Many units: the grade-flip step groups at every size ----------
class Cl:
    """The recursive step of the Lean file: a value is a pair (x, y) = x + y e, or a Fraction at the bottom."""
    def __init__(self, squares):
        self.s = list(squares)
    def zero(self, lvl): return F(0) if lvl == 0 else (self.zero(lvl - 1), self.zero(lvl - 1))
    def one(self, lvl): return F(1) if lvl == 0 else (self.one(lvl - 1), self.zero(lvl - 1))
    def add(self, a, b, lvl):
        return a + b if lvl == 0 else (self.add(a[0], b[0], lvl - 1), self.add(a[1], b[1], lvl - 1))
    def neg(self, a, lvl): return -a if lvl == 0 else (self.neg(a[0], lvl - 1), self.neg(a[1], lvl - 1))
    def sm(self, r, a, lvl): return r * a if lvl == 0 else (self.sm(r, a[0], lvl - 1), self.sm(r, a[1], lvl - 1))
    def fl(self, a, lvl): return a if lvl == 0 else (self.fl(a[0], lvl - 1), self.neg(self.fl(a[1], lvl - 1), lvl - 1))
    def mul(self, a, b, lvl):
        if lvl == 0: return a * b
        s = self.s[len(self.s) - lvl]  # outermost unit first in the list, as in the Lean `cl (s :: ss)`
        (x, y), (x2, y2) = a, b
        m = lambda u, v: self.mul(u, v, lvl - 1)
        return (self.add(m(x, x2), self.sm(s, m(y, self.fl(y2, lvl - 1)), lvl - 1), lvl - 1),
                self.add(m(x, y2), m(y, self.fl(x2, lvl - 1)), lvl - 1))
    def basis(self, lvl):
        if lvl == 0: return [F(1)]
        sub = self.basis(lvl - 1); z = self.zero(lvl - 1)
        return [(b, z) for b in sub] + [(z, b) for b in sub]

ok_assoc, n_sig = True, 0
for n in range(1, 4):
    for sq in itertools.product([F(-1), F(0), F(1), F(2)], repeat=n):
        A = Cl(sq); B = A.basis(n)
        ok_assoc &= all(A.mul(A.mul(a, b, n), c, n) == A.mul(a, A.mul(b, c, n), n) for a in B for b in B for c in B)
        n_sig += 1
check("grade-flip step groups on every basis triple, all %d signatures with 1 to 3 units, squares in {-1,0,1,2}" % n_sig, ok_assoc)

def flatten(a, lvl): return [a] if lvl == 0 else flatten(a[0], lvl - 1) + flatten(a[1], lvl - 1)
A = Cl([F(-1), F(-1)])
i_, j_ = ((F(0), F(1)), (F(0), F(0))), ((F(0), F(0)), (F(1), F(0)))
k_ = A.mul(i_, j_, 2)
check("cl [-1, -1] is the quaternions: i^2 = j^2 = k^2 = ijk = -1",
      all(flatten(A.mul(u, u, 2), 2) == [-1, 0, 0, 0] for u in (i_, j_, k_)) and flatten(A.mul(k_, k_, 2), 2) == [-1, 0, 0, 0]
      and flatten(A.mul(A.mul(i_, j_, 2), k_, 2), 2) == [-1, 0, 0, 0])
G = Cl([F(0), F(0)]); B = G.basis(2)
check("cl [0, 0] is the Grassmann numbers on two generators: each unit squares to 0, they anticommute, product nonzero",
      flatten(G.mul(B[1], B[1], 2), 2) == [0] * 4 and flatten(G.mul(B[2], B[2], 2), 2) == [0] * 4
      and flatten(G.add(G.mul(B[1], B[2], 2), G.mul(B[2], B[1], 2), 2), 2) == [0] * 4 and any(flatten(G.mul(B[1], B[2], 2), 2)))

# operation groups on every one of them (C, cl_circ_groups): spot check with dial 5/3 on Cl(1,1,-1)
A = Cl([F(1), F(1), F(-1)]); B = A.basis(3); k = F(5, 3)
def ccirc(a, b): return A.add(A.add(a, b, 3), A.sm(k, A.mul(a, b, 3), 3), 3)
check("the operation at dial 5/3 groups on every basis triple of Cl(2,1)",
      all(ccirc(ccirc(a, b), c) == ccirc(a, ccirc(b, c)) for a in B for b in B for c in B))

# Bott periodicity (cited; checked here by the trace-form signature): Cl(p,q), p units square +1, q square -1
def blade_sq_sign(A, n):
    B = A.basis(n)
    return [flatten(A.mul(b, b, n), n)[0] for b in B]
def predicted(p, q):
    d = 2 ** (p + q); r = (p - q) % 8
    import math
    if r in (0, 2): return ('R', math.isqrt(d))
    if r == 1: return ('2R', 2 * math.isqrt(d // 2))
    if r in (3, 7): return ('C', 0)
    if r in (4, 6): return ('H', -math.isqrt(d))
    if r == 5: return ('2H', -2 * math.isqrt(d // 2))
ok_bott, table = True, {}
for p in range(0, 6):
    for q in range(0, 6 - p):
        if p + q == 0: continue
        A = Cl([F(1)] * p + [F(-1)] * q)
        sig = sum(blade_sq_sign(A, p + q))
        kind, want = predicted(p, q)
        table[(p, q)] = (kind, sig)
        ok_bott &= sig == want
check("Bott table: trace-form signature of Cl(p,q) matches the cited type (R, C, H or a double) for all p + q <= 5 (%d algebras)" % len(table), ok_bott)

# The other twist (conjugation, Cayley-Dickson) for contrast: first failure of grouping at 8 units
def cd_conj(a, lvl): return a if lvl == 0 else (cd_conj(a[0], lvl - 1), Cl([]).neg(a[1], lvl - 1))
def cd_neg(a, lvl): return -a if lvl == 0 else (cd_neg(a[0], lvl - 1), cd_neg(a[1], lvl - 1))
def cd_add(a, b, lvl): return a + b if lvl == 0 else (cd_add(a[0], b[0], lvl - 1), cd_add(a[1], b[1], lvl - 1))
def cd_mul(a, b, lvl):
    if lvl == 0: return a * b
    (x, y), (x2, y2) = a, b
    # (a, b)(c, d) = (ac - d* b, da + b c*), every square -1
    return (cd_add(cd_mul(x, x2, lvl - 1), cd_neg(cd_mul(cd_conj(y2, lvl - 1), y, lvl - 1), lvl - 1), lvl - 1),
            cd_add(cd_mul(y2, x, lvl - 1), cd_mul(y, cd_conj(x2, lvl - 1), lvl - 1), lvl - 1))
grouped = []
for lvl in range(1, 5):
    B = Cl([F(-1)] * lvl).basis(lvl)
    grouped.append(all(cd_mul(cd_mul(a, b, lvl), c, lvl) == cd_mul(a, cd_mul(b, c, lvl), lvl) for a in B for b in B for c in B))
check("conjugation twist (doubling) groups at 2 and 4 units and fails at 8 and 16: %s" % grouped, grouped == [True, True, False, False])
flip_grouped = []
for lvl in range(1, 5):
    A = Cl([F(-1)] * lvl); B = A.basis(lvl)
    flip_grouped.append(all(A.mul(A.mul(a, b, lvl), c, lvl) == A.mul(a, A.mul(b, c, lvl), lvl) for a in B for b in B for c in B))
check("grade-flip twist groups at 2, 4, 8 and 16 units: %s" % flip_grouped, all(flip_grouped))

# ---------- D. Completion ----------
def geo(x, n):
    g = 0
    for _ in range(n): g = 1 - x * g
    return g
ok = all((1 + x) * geo(x, n) == 1 - (-x) ** n for x in range(-5, 6) for n in range(0, 9))
check("(1 + x)(1 - x + ... ) = 1 - (-x)^n (x in -5..5, n up to 8)", ok)
def val(n, p):
    if n == 0: return 99
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
ok, rows = True, []
for p in (2, 3, 5):
    for a in (1, 2, 4, 7):
        for m in range(1, 7):
            b = -a * geo(p * a, m)
            rem = a + b + p * a * b
            ok &= rem == (-(p * a)) ** m * a and val(rem, p) >= m
check("at dial p the truncated undo leaves a o b divisible by p^m (p in 2,3,5; a in 1,2,4,7; m up to 6)", ok)
p, a = 3, 1
ords = [abs(a + (-a * geo(p * a, m)) + p * a * (-a * geo(p * a, m))) for m in range(1, 7)]
check("ordinary size of that remainder grows (%s): the undo is a p-adic limit, not an ordinary one" % ords[:4],
      all(ords[i] < ords[i + 1] for i in range(len(ords) - 1)))
check("ordinary distance: the wall -1/k is a fraction that absorbs every value (k = 3/2, several b)",
      all(F(-2, 3) + bb + F(3, 2) * F(-2, 3) * bb == F(-2, 3) for bb in (F(0), F(5), F(-7, 4))))

print("%d of %d checks pass" % (sum(results), len(results)))
