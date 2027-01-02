"""Checks for page 0.1.9 (the aggregate): exact fractions, misses kept.

Run: python3 tools/run_checks.py topics/0__trunk/0_1_9__aggregate/checks.py  (saved output: checks_output.txt)

The operation on both dials is a o b = (a + b + k ab)/(1 - d ab). The aggregate of a list carries the pair
(re, im) = product of (1 + x eps) in the number system eps^2 = k eps - d and divides once at the end. Each check
says what it tests about where a dial lives (its grain). Evidence only; the proofs are in
lean-library/FusedAlgebra/Foundations/Lean_0_1_9__Aggregate.lean.
"""
from fractions import Fraction as F
from itertools import permutations, product
import random

random.seed(19)
results = []


def check(name, ok, note=""):
    results.append(ok)
    print(("PASS " if ok else "FAIL ") + f"{len(results):2d}. " + name + ((" : " + note) if note else ""))


def plane(k, d, a, b):
    """The pair operation, with its division done at once (None at the pole)."""
    den = 1 - d * a * b
    return None if den == 0 else (a + b + k * a * b) / den


def mul(k, d, x, y):
    """(x0 + x1 eps)(y0 + y1 eps) with eps^2 = k eps - d."""
    return (x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + k * x[1] * y[1])


def state(k, d, xs):
    s = (F(1), F(0))
    for x in xs:
        s = mul(k, d, s, (F(1), F(x)))
    return s


def finalize(s):
    return None if s[0] == 0 else s[1] / s[0]


def fold_left(k, d, xs):
    acc = F(0)
    for x in xs:
        acc = plane(k, d, acc, F(x))
        if acc is None:
            return None
    return acc


def rand_frac():
    return F(random.randint(-9, 9), random.randint(1, 5))


# 1. The state, finalized once, equals the pairwise fold in every order and every grouping (where no step hits a pole).
ok = True
tried = 0
for _ in range(300):
    k, d = rand_frac(), rand_frac()
    xs = [rand_frac() for _ in range(4)]
    target = finalize(state(k, d, xs))
    for perm in permutations(xs):
        v = fold_left(k, d, perm)
        if v is not None and target is not None:
            tried += 1
            ok &= (v == target)
    # a different grouping: (x0 o x1) o (x2 o x3)
    l, r = plane(k, d, F(xs[0]), F(xs[1])), plane(k, d, F(xs[2]), F(xs[3]))
    if l is not None and r is not None:
        v = plane(k, d, l, r)
        if v is not None and target is not None:
            tried += 1
            ok &= (v == target)
check("state then one division = pairwise fold, any order or grouping", ok, f"{tried} cases")

# 2. Split anywhere: state(l ++ l') = state(l) * state(l'), the map-reduce combine.
ok = all(state(k, d, xs[:i] + xs[i:]) == mul(k, d, state(k, d, xs[:i]), state(k, d, xs[i:]))
         for k, d in [(F(1), F(2)), (F(-3, 2), F(1, 3))] for xs in [[rand_frac() for _ in range(6)]] for i in range(7))
check("the state splits anywhere (combine step)", ok)

# 3. d = 0: re stays 1 at every step, im is the dial-k chain. Distributive aggregate (the running value is the answer).
ok = True
for _ in range(50):
    k = rand_frac()
    xs = [rand_frac() for _ in range(5)]
    for i in range(6):
        s = state(k, F(0), xs[:i])
        ok &= s[0] == 1
        ok &= s[1] == fold_left(k, F(0), xs[:i])
check("d = 0: re stays 1, im is the k-chain (no division)", ok)

# 4. d != 0: re does not stay 1, so the state needs both numbers (an algebraic aggregate).
s = state(F(0), F(1), [1, 2])
check("d != 0: re leaves 1 (the state needs two numbers)", s[0] != 1, f"state of [1, 2] on (k, d) = (0, 1) is {s}")

# 5. Grain of k: per law, size absorbed into the elements. fold_{k,d}(x) = fold_{1, d/k^2}(k x)/k.
ok = True
for _ in range(100):
    k, d = rand_frac(), rand_frac()
    if k == 0:
        continue
    xs = [rand_frac() for _ in range(4)]
    a, b = finalize(state(k, d, xs)), finalize(state(F(1), d / k ** 2, [k * x for x in xs]))
    if a is not None and b is not None:
        ok &= (a * k == b)
check("k is per law: its size moves into the elements (x -> k x), only d/k^2 is left", ok)

# 6. The norm of the state is the product of the elements' generators 1 + k x + d x^2.
ok = True
for _ in range(100):
    k, d = rand_frac(), rand_frac()
    xs = [rand_frac() for _ in range(5)]
    s = state(k, d, xs)
    n = s[0] ** 2 + k * s[0] * s[1] + d * s[1] ** 2
    p = F(1)
    for x in xs:
        p *= 1 + k * x + d * x * x
    ok &= (n == p)
check("norm of the state = product of generators", ok)

# 7. A pole mid-fold, a finite answer at the end: on (k, d) = (0, 1) (the tangent rule), 1 o 1 has no value
#    (45 + 45 degrees), yet 1 o 1 o (-1) = 1. The pairwise fold in that order fails; the state does not.
xs = [1, 1, -1]
check("pairwise fold hits the pole in this order (miss kept)", fold_left(F(0), F(1), xs) is None)
check("the state still finalizes to 1", finalize(state(F(0), F(1), xs)) == 1, f"state {state(F(0), F(1), xs)}")

# 8. Grain of t: one value per element. Odds t/(1-t) of independent events join by o_1, and the aggregate of a list
#    of odds is the odds of all of them (a column aggregated, not a setting).
ts = [F(1, 3), F(1, 4), F(2, 5)]
odds = [t / (1 - t) for t in ts]
none = F(1)
for t in ts:
    none *= (1 - t)
check("t per element: odds aggregate by o_1 to the odds of 'at least one'",
      finalize(state(F(1), F(0), odds)) == (1 - none) / none)

# 9. Grain of r and D: r per piece, D per group. Two pieces of ratio 1/2 (Cantor-like halves): sum r^D = 1 at D = 1;
#    three pieces of 1/3 the same; pieces 1/2, 1/4 need D with (1/2)^D + (1/4)^D = 1: D = log2(golden ratio), not a
#    fraction (miss kept: the group's D can leave the rationals).
check("r per piece, D per group: 2 x 1/2 gives D = 1", 2 * F(1, 2) == 1)
u = (F(1, 2)) ** 1 + (F(1, 4)) ** 1
check("pieces 1/2, 1/4: D = 1 is not it (the group's D is log2 of the golden ratio)", u != 1, f"sum at D = 1 is {u}")

# 10. Grain of p (and s, p = 2^s): per law. The l_p pair law a (+)_p b = (a^p + b^p)^(1/p) aggregates by carrying
#     the sum of p-th powers and taking one root at the end; the root can leave the rationals (miss kept: here reals
#     would enter).
check("p per law: l_2 of 3, 4 is 5 (sum of squares 25, one root)", 3 ** 2 + 4 ** 2 == 5 ** 2)
check("p per law: l_2 of 1, 1 has state 2, and no fraction squares to 2",
      all(F(a, b) ** 2 != 2 for a in range(1, 60) for b in range(1, 60)))

# 11. Grain of q: per swapped pair. If yx = q xy, the product of a word in x and y differs from x^m y^n by q^(number of
#     inversions); summing over arrangements gives the Gaussian binomial. Checked as polynomials in q for m, n <= 4.
def gauss(m, n):
    # coefficients of [m+n choose m]_q by the recursion [a+b choose a] = [a+b-1 choose a-1] + q^a [a+b-1 choose a]
    from functools import lru_cache

    @lru_cache(None)
    def g(a, b):
        if a == 0 or b == 0:
            return (1,)
        x, y = g(a - 1, b), g(a, b - 1)
        y = (0,) * a + y
        n = max(len(x), len(y))
        return tuple((x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0) for i in range(n))
    return g(m, n)


ok = True
for m, n in product(range(1, 5), range(1, 5)):
    counts = {}
    for word in set(permutations("x" * m + "y" * n)):
        inv = sum(1 for i in range(len(word)) for j in range(i + 1, len(word)) if word[i] == "y" and word[j] == "x")
        counts[inv] = counts.get(inv, 0) + 1
    poly = tuple(counts.get(i, 0) for i in range(max(counts) + 1))
    ok &= (poly == gauss(m, n))
check("q per swapped pair: q^inversions summed over arrangements = Gaussian binomial", ok)

# 12. The picture for s and p (Dec 18, 2026): a similar condition in a WHERE and in a HAVING clause of SQL.
#     One definition, the height-s lift x -> x^(2^s) of +, used at two grains: along one axis it combines a
#     row's segments (s, like WHERE, before grouping); across the axes it aggregates the coordinates of a group (p = 2^s,
#     like HAVING, after grouping). Compared through the carried state (sum of p-th powers), so no root is taken.
def two_grain_state(s_row, s_group, axes):
    """State of a two-level aggregate: segments joined along each axis at height s_row, axes joined at s_group."""
    pr, pg = 2 ** s_row, 2 ** s_group
    if pg % pr:
        raise ValueError("this check compares states only when the group height is at least the row height")
    total = F(0)
    for segs in axes:
        row_state = sum(F(x) ** pr for x in segs)          # the axis value, raised to pr
        total += row_state ** (pg // pr)
    return total


def flat_state(s, axes):
    p = 2 ** s
    return sum(F(x) ** p for segs in axes for x in segs)


ok_same, ok_diff = True, False
for _ in range(200):
    axes = [[random.randint(1, 9) for _ in range(random.randint(1, 3))] for _ in range(3)]
    for s in range(3):
        ok_same &= two_grain_state(s, s, axes) == flat_state(s, axes)
    if two_grain_state(0, 1, axes) != flat_state(1, axes):
        ok_diff = True
check("same height at both grains: the two-level aggregate is one flat aggregate (the rollup collapses)", ok_same)
check("different heights (s = 0 along, p = 2 across): no single height does it, both numbers needed (rank 2)", ok_diff,
      "e.g. sqrt((1 + 2)^2 + 3^2) != sqrt(1^2 + 2^2 + 3^2)")

# 14-18. Decomposition (Dec 18, 2026): with a structural log, not a perfect log, the structure stays, but how far a
#        value can be decomposed is very limited. Three records of a
#        composed value: the value alone, the tree it was built by, and the bag of its parts.
def chain(k, xs):
    acc = 0
    for x in xs:
        acc = acc + x + k * acc * x
    return acc


splits = [(a, b) for a in range(0, 111) for b in range(a, 111) if chain(4, [a, b]) == 110]
check("the value alone: 110 on dial 4 splits into two whole parts in more than one way", len(splits) > 1, f"{splits}")

# The bag: take any sub-bag out, the rest's total is fixed, on whole numbers where only 0 has an undo.
from collections import Counter
ok = True
count = 0
for bag in product(range(0, 6), repeat=4):
    for mask in range(16):
        sub = [bag[i] for i in range(4) if mask >> i & 1]
        rest = [bag[i] for i in range(4) if not mask >> i & 1]
        # the same sub-bag taken from a reordering of the bag leaves a rest with the same total
        rest2 = list((Counter(bag[::-1]) - Counter(sub)).elements())
        ok &= chain(3, rest) == chain(3, rest2)
        ok &= chain(3, bag) == chain(3, [chain(3, sub), chain(3, rest)])
        count += 1
check("the bag: any sub-bag comes out with one rest, on whole numbers (dial 3), no undo needed", ok, f"{count} removals")

# The tree: a value built as ((a o b) o c) o d records only the splits along its tree. Count which sub-bags of four
# parts a tree lets you take out (subtrees, or a prefix and the rest) against all of them.
tree_removable = {frozenset([0]), frozenset([0, 1]), frozenset([0, 1, 2]), frozenset([3]), frozenset([2, 3]),
                  frozenset([1, 2, 3]), frozenset([1]), frozenset([2])}
all_proper = {frozenset(i for i in range(4) if m >> i & 1) for m in range(1, 15)}
check("the tree (structural log) reaches fewer splits than the bag (miss kept for the tree)",
      len(tree_removable & all_proper) < len(all_proper), f"tree: at most {len(tree_removable)} of {len(all_proper)}")

# At the wall: on fractions with k = 2, the part -1/2 has slope 0 and no undo. The total forgets the other parts, but
# the bag does not: remove -1/2 from the bag and the rest is still known.
bag = [F(-1, 2), F(3), F(1, 5)]
total = chain(F(2), bag)
check("at the wall the total forgets the rest (it is the wall value whatever the rest is)",
      total == chain(F(2), [F(-1, 2), F(7)]) == F(-1, 2), f"total {total}")
check("but the bag still gives the rest after removing the wall part", chain(F(2), bag[1:]) == chain(F(2), [F(3), F(1, 5)]))

# Two dials: removing a sub-bag from the carried state is dividing states, and refolding the rest gives the same.
k, d = F(1), F(2)
bag = [F(1, 2), F(-1, 3), F(2), F(1, 7)]
sub, rest = [bag[0], bag[2]], [bag[1], bag[3]]
check("two dials: the state of the bag is the state of the part times the state of the rest",
      state(k, d, bag) == mul(k, d, state(k, d, sub), state(k, d, rest)))

# 19-24. The record's grain follows the dials (Dec 18, 2026): at certain dial values, order and
#        grouping are choices. The operation a o b = a + b + k ab on numbers built by doubling (Cayley-Dickson):
#        fractions and complex pairs commute and group (bag), quaternions group but do not commute (list), octonions
#        do not group (tree).
def cd_mul(x, y):
    """Cayley-Dickson product of tuples of length 1, 2, 4, 8: (a, b)(c, e) = (ac - e* b, e a + b c*)."""
    n = len(x)
    if n == 1:
        return (x[0] * y[0],)
    h = n // 2
    a, b, c, e = x[:h], x[h:], y[:h], y[h:]
    conj = lambda z: (z[0],) + tuple(-t for t in z[1:])
    sub = lambda u, v: tuple(p - q for p, q in zip(u, v))
    add_ = lambda u, v: tuple(p + q for p, q in zip(u, v))
    return sub(cd_mul(a, c), cd_mul(conj(e), b)) + add_(cd_mul(e, a), cd_mul(b, conj(c)))


def cd_circ(k, x, y):
    xy = cd_mul(x, y)
    return tuple(p + q + k * r for p, q, r in zip(x, y, xy))


def rand_cd(n):
    return tuple(rand_frac() for _ in range(n))


def chain_cd(k, xs):
    acc = tuple(F(0) for _ in xs[0])
    for x in xs:
        acc = cd_circ(k, acc, x)
    return acc


def rung(n, trials=40):
    k = F(1)
    commutes = groups = True
    for _ in range(trials):
        a, b, c = rand_cd(n), rand_cd(n), rand_cd(n)
        commutes &= cd_circ(k, a, b) == cd_circ(k, b, a)
        groups &= cd_circ(k, cd_circ(k, a, b), c) == cd_circ(k, a, cd_circ(k, b, c))
    return commutes, groups


for n, name, want in [(2, "complex pairs", (True, True)), (4, "quaternions", (False, True)), (8, "octonions", (False, False))]:
    got = rung(n)
    record = "bag" if got == (True, True) else "list" if got == (False, True) else "tree"
    check(f"{name}: the operation commutes {got[0]}, groups {got[1]}, so the record is a {record}", got == want)

# What each record lets you take out, checked on quaternions (a list): removing an end with its undo is deterministic,
# from the left or the right, but an element in the middle can't be read off the total and that element alone.
def cd_inv_circ(k, a):
    """The undo of a: the b with a o b = 0, i.e. b = -(a)(1 + k a)^(-1) (quaternions are a division algebra)."""
    one = tuple([F(1)] + [F(0)] * (len(a) - 1))
    m = tuple(p + k * q for p, q in zip(one, a))          # 1 + k a
    nrm = sum(t * t for t in m)
    minv = tuple(t / nrm for t in (m[0],) + tuple(-u for u in m[1:]))
    return tuple(-t for t in cd_mul(a, minv))


k = F(1)
xs = [rand_cd(4) for _ in range(4)]
total = chain_cd(k, xs)
left = cd_circ(k, cd_inv_circ(k, xs[0]), total)              # undo the first element on the left
right = cd_circ(k, total, cd_inv_circ(k, xs[-1]))            # undo the last element on the right
check("list: the first part comes off on the left and the last on the right, each with one undo",
      left == chain_cd(k, xs[1:]) and right == chain_cd(k, xs[:-1]))
mid_wrong = cd_circ(k, total, cd_inv_circ(k, xs[1]))
check("list: a middle part does not come off the total by an undo alone (miss: it needs its neighbours)",
      mid_wrong != chain_cd(k, [xs[0], xs[2], xs[3]]))
ys = [rand_cd(8) for _ in range(3)]
check("tree: on octonions the two groupings of three parts differ, so the tree itself is the record",
      cd_circ(k, cd_circ(k, ys[0], ys[1]), ys[2]) != cd_circ(k, ys[0], cd_circ(k, ys[1], ys[2])))

# 29-30. An event out of the middle with one entry added behind (Jan 2, 2027; Lean: InvertibleUnder.tail_replaced_by_one_link_behind).
entry = cd_circ(k, cd_inv_circ(k, chain_cd(k, xs[1:])), chain_cd(k, xs[2:]))      # back past it, then on without it
check("list: one entry behind, built from the event and what came after it, takes a middle part out",
      cd_circ(k, total, entry) == chain_cd(k, [xs[0], xs[2], xs[3]]))
zs = [rand_cd(2) for _ in range(4)]
entry = cd_circ(k, cd_inv_circ(k, chain_cd(k, zs[1:])), chain_cd(k, zs[2:]))
check("bag: where order doesn't matter, that entry is the event's own undo, whatever came after",
      entry == cd_inv_circ(k, zs[1]) and cd_circ(k, chain_cd(k, zs), entry) == chain_cd(k, [zs[0], zs[2], zs[3]]))

print(f"{sum(results)}/{len(results)} checks pass")
