"""Checks for page 0.1.8.1 (the sign-symmetric composition). Exact fractions, except the log line.

Run through the repo's runner: python3 tools/run_checks.py <this file>
"""
import math
from fractions import Fraction as F
from itertools import product

passed = 0


def check(name, ok):
    global passed
    print(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        raise SystemExit(1)
    passed += 1


def circ(k, a, b):
    return a + b + k * a * b


def neg(x):
    return max(-x, F(0))


def pos(x):
    return max(x, F(0))


def to_dial(k, x):
    return x / (1 + k * neg(x))


def of_dial(k, u):
    return u / (1 - k * neg(u))


def comp(k, x, y):
    return of_dial(k, circ(k, to_dial(k, x), to_dial(k, y)))


wide = [F(n, d) for n in range(-7, 8) for d in (1, 2, 3)]
wide = sorted(set(wide))
unit = sorted({F(n, d) for d in (2, 3, 5) for n in range(-d + 1, d)})
cases = [(F(0), wide), (F(1), wide), (F(1, 2), wide), (F(3), wide), (F(-1), unit)]   # dial, numbers inside its walls

# 1. The relabelling (Lean: ofDial_toDial, toDial_ofDial, toDial_signSymmetricComp)
check("there and back, and the slope is always above 0",
      all(of_dial(k, to_dial(k, x)) == x and 1 + k * to_dial(k, x) > 0 for k, xs in cases for x in xs))
check("the relabelling carries the composition to the operation",
      all(to_dial(k, comp(k, x, y)) == circ(k, to_dial(k, x), to_dial(k, y)) for k, xs in cases for x, y in product(xs, xs)))
# 2. Grouping, mirror, undo (Lean: signSymmetricComp_assoc, _neg_neg, _neg_self)
check("it groups", all(comp(k, comp(k, x, y), z) == comp(k, x, comp(k, y, z))
                       for k, xs in cases for x, y, z in product(xs[::3], xs[::3], xs[::3])))
check("turning both signs turns the answer's sign, and x with -x gives 0",
      all(comp(k, -x, -y) == -comp(k, x, y) and comp(k, x, -x) == 0 for k, xs in cases for x, y in product(xs, xs)))
# 3. One formula (Lean: signSymmetricComp_eq_net)


def net(k, x, y):
    p, n = circ(k, pos(x), pos(y)), circ(k, neg(x), neg(y))
    return (p - n) / (1 + k * min(p, n))


check("one formula for all signs: (P - N)/(1 + k min(P, N))",
      all(net(k, x, y) == comp(k, x, y) for k, xs in cases for x, y in product(xs, xs)))
check("two losses compose on the opposite dial",
      all(comp(k, x, y) == circ(-k, x, y) for k, xs in cases for x, y in product(xs, xs) if x <= 0 and y <= 0))
check("examples: -2 with -3 is -11, 3 with -2 is 1/3, 4 with -4 is 0; today 3 with -2 is -5",
      (comp(1, F(-2), F(-3)), comp(1, F(3), F(-2)), comp(1, F(4), F(-4)), circ(1, 3, -2)) == (-11, F(1, 3), 0, -5))
# 4. The two rulers
check("gain or loss is the change over the smaller end; the dial's number is the change over the start",
      all((after - before) / min(before, after) == of_dial(1, after / before - 1)
          for before, after in product([F(n) for n in range(1, 13)], repeat=2)))
check("on dial -1 the number is the change over the larger end",
      all((after - before) / max(before, after) == of_dial(-1, 1 - before / after)
          for before, after in product([F(n) for n in range(1, 13)], repeat=2)))


# 5. Dial -1 is the certainty-factor rule (EMYCIN, van Melle 1980)
def certainty(x, y):
    if x >= 0 and y >= 0:
        return x + y - x * y
    if x < 0 and y < 0:
        return x + y + x * y
    return (x + y) / (1 - min(abs(x), abs(y)))


check("on dial -1, for -1 < x, y < 1, it is the certainty-factor rule",
      all(comp(F(-1), x, y) == certainty(x, y) for x, y in product(unit, unit)))


# 6. Other ways to use the size, and what each one loses
def sweep_by_size(x, y):
    """x + y plus the average of |x|y and x|y|."""
    return x + y + (abs(x) * y + x * abs(y)) / 2


check("sweeping by |x| and |y| in one polynomial-like formula mirrors but doesn't group: 1, 1, -1",
      all(sweep_by_size(-x, -y) == -sweep_by_size(x, y) for x, y in product(wide, wide))
      and (sweep_by_size(sweep_by_size(1, 1), -1), sweep_by_size(1, sweep_by_size(1, -1))) == (2, 1))


def first_sign_wins(x, y):
    """The size composes, the first nonzero sign is kept."""
    if x == 0:
        return y
    s = circ(1, abs(x), abs(y))
    return s if x > 0 else -s


check("'the first sign wins' groups, mirrors and extends gains, but depends on order: the either-order condition is needed",
      all(first_sign_wins(first_sign_wins(x, y), z) == first_sign_wins(x, first_sign_wins(y, z))
          for x, y, z in product(wide[::2], repeat=3))
      and all(first_sign_wins(-x, -y) == -first_sign_wins(x, y) for x, y in product(wide, wide))
      and all(first_sign_wins(x, y) == circ(1, x, y) for x, y in product(wide, wide) if x >= 0 and y >= 0)
      and first_sign_wins(1, -1) == 3 and first_sign_wins(-1, 1) == -3)

# 7. The log view (floats)
sl = lambda x: math.copysign(math.log(1 + abs(x)), x)
check("sign(x) log(1 + |x|) turns the composition into adding (floats, 1e-12)",
      all(abs(sl(float(comp(1, x, y))) - sl(float(x)) - sl(float(y))) < 1e-12 for x, y in product(wide, wide)))

# 8. Keeping the unit d: series in d, lowest power first
N = 6


def mul(p, q):
    return [sum(p[i] * q[n - i] for i in range(n + 1)) for n in range(N)]


def inverse(p):
    q = [F(1) / p[0]]
    for n in range(1, N):
        q.append(-sum(p[i] * q[n - i] for i in range(1, n + 1)) / p[0])
    return q


ser = lambda *c: [F(x) for x in c] + [F(0)] * (N - len(c))
check("with d: undoing 2d from 3d is d - 2d^2 + 4d^3 - 8d^4 + ..., without end",
      mul(ser(0, 1), inverse(ser(1, 2))) == [0, 1, -2, 4, -8, 16])
gain, loss = ser(1, 1, 1), ser(1, 2)                                          # d + d^2 against 2d
at = lambda p, d: sum(c * d ** i for i, c in enumerate(p))
check("with d: d + d^2 against 2d is a loss at d = 1/2 and a gain at d = 2, so it has no sign of its own",
      at(gain, F(1, 2)) < at(loss, F(1, 2)) and at(gain, F(2)) > at(loss, F(2)))


def then(*steps):
    """Compose steps kept as two books, (gains' slope, losses' slope): each book multiplies up on its own."""
    g, l = ser(1), ser(1)
    for sg, sl_ in steps:
        g, l = mul(g, sg), mul(l, sl_)
    return g, l


up3, down2, up2 = (ser(1, 3), ser(1)), (ser(1), ser(1, 2)), (ser(1, 2), ser(1))
g, l = then(up3, down2, up2)
check("with d, kept as two books: 3d, -2d, 2d has whole-number books that differ from 3d's and stand for the same change",
      all(c.denominator == 1 for c in g + l) and (g, l) != up3 and mul(g, up3[1]) == mul(up3[0], l))

print(f"\n{passed} checks pass.")
