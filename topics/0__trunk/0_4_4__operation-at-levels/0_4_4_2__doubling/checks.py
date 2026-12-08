#!/usr/bin/env python3
"""Checks for 0.4.4.2, doubling: the octonions and sedenions from the operation.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_4_4_2__Doubling.lean, plus the pieces Lean does not
carry (the two-at-a-time loss identity at every step, the 3x3 octonion Jordan algebra, the sedenion Jordan
product). Exact fractions throughout; no floats in any verdict. Evidence, not proof: the Lean file holds the proofs.
"""
import random
from fractions import Fraction as F

random.seed(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

# A level-n value is a scalar (n = 0) or a pair of level n-1 values. Repo convention, as in the Lean file:
# (a, b)(c, d) = (ac - conj(d) b, d a + b conj(c)),  conj(a, b) = (conj a, -b).
def add(x, y): return x + y if not isinstance(x, tuple) else (add(x[0], y[0]), add(x[1], y[1]))
def neg(x): return -x if not isinstance(x, tuple) else (neg(x[0]), neg(x[1]))
def sub(x, y): return add(x, neg(y))
def sm(k, x): return k * x if not isinstance(x, tuple) else (sm(k, x[0]), sm(k, x[1]))
def conj(x): return x if not isinstance(x, tuple) else (conj(x[0]), neg(x[1]))
def mul(x, y):
    if not isinstance(x, tuple): return x * y
    a, b = x; c, d = y
    return (sub(mul(a, c), mul(conj(d), b)), add(mul(d, a), mul(b, conj(c))))
def zero(n): return 0 if n == 0 else (zero(n-1), zero(n-1))
def one(n): return 1 if n == 0 else (one(n-1), zero(n-1))
def flat(x): return [x] if not isinstance(x, tuple) else flat(x[0]) + flat(x[1])
def unflat(v):
    if len(v) == 1: return v[0]
    h = len(v) // 2; return (unflat(v[:h]), unflat(v[h:]))
def e(n, i): v = [0] * 2**n; v[i] = 1; return unflat(v)
def rnd(n): return unflat([F(random.randint(-9, 9), random.randint(1, 5)) for _ in range(2**n)])
def size(x): return sum(t * t for t in flat(x))
def circ(k, x, y): return add(add(x, y), sm(k, mul(x, y)))
def jp(x, y): return sm(F(1, 2), add(mul(x, y), mul(y, x)))
NAMES = {1: "complex", 2: "quaternions", 3: "octonions", 4: "sedenions"}
expect = {  # commute, group, two-at-a-time, flexible, sizes multiply
    1: (True, True, True, True, True), 2: (False, True, True, True, True),
    3: (False, False, True, True, True), 4: (False, False, False, True, False)}

# ---------- B. The ladder: what each level keeps ----------
for n in range(1, 5):
    S = [[rnd(n) for _ in range(3)] for _ in range(40)]
    got = (all(mul(x, y) == mul(y, x) for x, y, z in S),
           all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x, y, z in S),
           all(mul(mul(x, x), y) == mul(x, mul(x, y)) and mul(mul(y, x), x) == mul(y, mul(x, x)) for x, y, z in S),
           all(mul(mul(x, y), x) == mul(x, mul(y, x)) for x, y, z in S),
           all(size(mul(x, y)) == size(x) * size(y) for x, y, z in S))
    check(f"{NAMES[n]}: commute/group/two-at-a-time/flexible/sizes = {got}", got == expect[n])

# ---------- A. The step: what the new unit l = (0, 1) does, at every level ----------
for n in range(1, 4):
    ok = True
    for _ in range(20):
        a, b = rnd(n), rnd(n); l = (zero(n), one(n))
        ok &= mul((a, zero(n)), l) == (zero(n), a) and mul(l, (a, zero(n))) == (zero(n), conj(a))
        ok &= mul(mul((a, zero(n)), (b, zero(n))), l) == (zero(n), mul(a, b))
        ok &= mul((a, zero(n)), mul((b, zero(n)), l)) == (zero(n), mul(b, a))
    check(f"step from {NAMES[n]}: (a,0)l = (0,a), l(a,0) = (0,conj a); grouping with l gives ab one way, ba the other", ok)

# The third loss: with x = (a,0), y = (0,b), z = (c,0), a and c imaginary, the two-at-a-time gaps add to (0, [b,c,a]).
def assoc(x, y, z): return sub(mul(mul(x, y), z), mul(x, mul(y, z)))
def imag(n): x = rnd(n); return sub(x, sm(flat(x)[0], one(n)))
for n in (2, 3):
    ok = True
    for _ in range(20):
        a, b, c = imag(n), rnd(n), imag(n); Z = zero(n)
        x, y, z = (a, Z), (Z, b), (c, Z)
        ok &= add(assoc(x, y, z), assoc(y, x, z)) == (Z, assoc(b, c, a))
    check(f"step from {NAMES[n]}: two-at-a-time gaps of the double add to (0, the level's grouping gap)", ok)

# ---------- Witnesses in the Lean layout ----------
q = lambda i: e(2, i); o = lambda i: e(3, i)
check("quaternions: ij = k, ji = -k", flat(mul(q(1), q(2))) == [0, 0, 0, 1] and flat(mul(q(2), q(1))) == [0, 0, 0, -1])
check("octonions: (e1 e2) e4 = e7 but e1 (e2 e4) = -e7",
      flat(mul(mul(o(1), o(2)), o(4))) == [0]*7 + [1] and flat(mul(o(1), mul(o(2), o(4)))) == [0]*7 + [-1])
sx, sy, sz = (o(1), o(2)), (o(4), zero(3)), (o(4), neg(o(7)))
check("sedenions: (x x) y != x (x y) for x = e1 + e10, y = e4", mul(mul(sx, sx), sy) != mul(sx, mul(sx, sy)))
check("sedenions: (e1 + e10)(e4 - e15) = 0", flat(mul(sx, sz)) == [0]*16)

# ---------- C. The operation on every level ----------
for n in range(1, 5):
    ok = True
    for _ in range(20):
        k = F(random.randint(-5, 5), random.randint(1, 4)); x, y, z = rnd(n), rnd(n), rnd(n)
        ok &= add(one(n), sm(k, circ(k, x, y))) == mul(add(one(n), sm(k, x)), add(one(n), sm(k, y)))
        ok &= sub(circ(k, circ(k, x, y), z), circ(k, x, circ(k, y, z))) == sm(k * k, assoc(x, y, z))
    check(f"{NAMES[n]}: lift 1 + k(x o y) = (1 + kx)(1 + ky), and the operation's gap = k^2 x the product's", ok)

# ---------- E. Jordan ----------
for n in range(1, 5):
    ok = True
    for _ in range(20):
        k = F(random.randint(-5, 5), random.randint(1, 4)); x, y = rnd(n), rnd(n)
        sym = sm(F(1, 2), add(circ(k, x, y), circ(k, y, x)))
        ok &= add(one(n), sm(k, sym)) == jp(add(one(n), sm(k, x)), add(one(n), sm(k, y)))
        ok &= jp(jp(x, y), jp(x, x)) == jp(x, jp(y, jp(x, x)))
    check(f"{NAMES[n]}: the symmetric operation is the Jordan product through the lift, and the Jordan identity holds", ok)

def herm(n, N):
    M = [[None]*N for _ in range(N)]
    for i in range(N):
        M[i][i] = sm(F(random.randint(-5, 5), random.randint(1, 3)), one(n))
        for j in range(i+1, N):
            c = rnd(n); M[i][j] = c; M[j][i] = conj(c)
    return M
def mm(n, A, B):
    N = len(A); out = [[zero(n)]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            s = zero(n)
            for l in range(N): s = add(s, mul(A[i][l], B[l][j]))
            out[i][j] = s
    return out
def J(n, A, B): return [[sm(F(1, 2), add(a, b)) for a, b in zip(r, s)] for r, s in zip(mm(n, A, B), mm(n, B, A))]
def jordan_ok(n, N, tries=6):
    for _ in range(tries):
        X, Y = herm(n, N), herm(n, N); XX = J(n, X, X)
        if J(n, J(n, X, Y), XX) != J(n, X, J(n, Y, XX)): return False
    return True
table = {(n, N): jordan_ok(n, N) for n in (2, 3, 4) for N in (2, 3, 4)}
want = {(2, 2): True, (2, 3): True, (2, 4): True, (3, 2): True, (3, 3): True, (3, 4): False,
        (4, 2): True, (4, 3): False, (4, 4): False}
for (n, N), v in sorted(table.items()):
    check(f"Hermitian {N}x{N} {NAMES[n]} matrices: Jordan identity {'holds' if v else 'fails'}", v == want[(n, N)])
check("quaternions: the Jordan product does not group, (i.i).j = -j but i.(i.j) = 0",
      jp(jp(q(1), q(1)), q(2)) != jp(q(1), jp(q(1), q(2))))

# ---------- Sedenion zero divisors and the wall ----------
ok = True
for _ in range(30):
    X, v = rnd(4), rnd(4)
    ok &= sum(a * b for a, b in zip(flat(v), flat(mul(X, v)))) == flat(X)[0] * size(v)
check("sedenions: <v, Xv> = (real part of X)|v|^2, so a zero divisor has real part 0", ok)
w = sm(-1, one(4))
xs, ys = sub(sx, one(4)), sub(sz, one(4))
check("sedenions, k = 1: two values off the wall -1 compose onto it, both at the wall's real level -1",
      circ(1, xs, ys) == w and xs != w and ys != w and flat(xs)[0] == -1 and flat(ys)[0] == -1)

print(f"\n{sum(results)} of {len(results)} pass")
