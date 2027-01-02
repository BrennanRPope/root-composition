"""Checks for 5.1.1.1 that don't rest on the Lean proof: whole numbers, fractions and small grids. A few seconds.
Run through tools/run_checks.py. The result of each line is either worked out by another road or can fail."""
import itertools, json, math, pathlib, random
from fractions import Fraction as F
import numpy as np

random.seed(1); rng = np.random.default_rng(1); out = []; results = {}


def say(name, ok, text):
    out.append(f"{'PASS' if ok else 'FAIL'} {name}: {text}"); print(out[-1], flush=True); results[name] = bool(ok)


def step(x, i, n, k=1):
    y = list(x); y[i] = y[i] + k if n is None else (y[i] + k) % n
    return tuple(y)


def squares(x, i, d, n):
    """The ways round the link (x, i), each as signed links: the one side, then the other, for each direction across."""
    for j in range(d):
        if j != i:
            b = step(x, j, n, -1)
            yield (j, 1), [((x, j), 1), ((step(x, j, n), i), 1), ((step(x, i, n), j), -1)]
            yield (j, -1), [((b, j), -1), ((b, i), 1), ((step(b, i, n), j), 1)]


def null_dim(rows, width):
    """Dimension of what solves rows . w = 0, by elimination modulo a large prime."""
    p = 2_147_483_629; rows = [[v % p for v in r] for r in rows]; rank = 0
    for c in range(width):
        hit = next((r for r in range(rank, len(rows)) if rows[r][c]), None)
        if hit is None: continue
        rows[rank], rows[hit] = rows[hit], rows[rank]; inv = pow(rows[rank][c], -1, p); rows[rank] = [v * inv % p for v in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][c]:
                f = rows[r][c]; rows[r] = [(a - f * b) % p for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return width - rank


def numbers_left(d, n):
    """How many numbers a straight pull on one link has, after neighbors only, own zero, and no special direction."""
    x, i = (0,) * d, 0; near = {(x, i): 0}
    for _, way in squares(x, i, d, n):
        for l, _ in way: near.setdefault(l, len(near))
    w = len(near); points = sorted({p for (a, j) in near for p in (a, step(a, j, n))})
    own = [[0] * w for _ in points]
    for (a, j), k in near.items(): own[points.index(step(a, j, n))][k] += 1; own[points.index(a)][k] -= 1
    def same(move):                       # the weights don't notice a symmetry that keeps the link
        rows = []
        for (a, j), k in near.items():
            l, sign = move(a, j); r = [0] * w; r[k] += 1; r[near[l]] -= sign; rows.append(r)
        return rows
    wrap = (lambda v: v) if n is None else (lambda v: v % n)
    alike = []
    for j in range(1, d):
        def mirror(a, k, j=j):
            b = list(a); b[j] = wrap(-b[j])
            return ((step(tuple(b), j, n, -1), k), -1) if k == j else ((tuple(b), k), 1)
        alike += same(mirror)
        for m in range(j + 1, d):
            def swap(a, k, j=j, m=m):
                b = list(a); b[j], b[m] = b[m], b[j]; return (tuple(b), {j: m, m: j}.get(k, k)), 1
            alike += same(swap)
    return w, null_dim(own, w), null_dim(own + alike, w)


# N. Counting by elimination, with no use of the theorem: what is left to choose in a straight pull.
table = {(d, n): numbers_left(d, n) for d, n in [(1, None), (2, None), (3, None), (4, None), (2, 3), (3, 3), (3, 4), (3, 5), (4, 3)]}
say("N1", all(v == (1 + 6 * (d - 1), 2 * (d - 1), 1 if d > 1 else 0) for (d, n), v in table.items()),
    "numbers in a straight pull: near links, then own zero, then no special direction. " + "; ".join(f"{d} directions{'' if n is None else f', {n} round'}: {a}, {b}, {c}" for (d, n), (a, b, c) in table.items()))
two = {d: numbers_left(d, 2) for d in (2, 3)}
say("N2", all(v[1] > d - 1 for d, v in two.items()) and [v[2] for v in two.values()] == [1, 1],
    "two points round: the far links on both sides are one link, and a loop of two links goes round the grid. " + "; ".join(f"{d} directions: {a}, {b}, {c}" for d, (a, b, c) in two.items())
    + ". One number is left here too, but the theorem's proof doesn't cover it")


def grid(d, n, value): return {(x, i): value() for x in itertools.product(range(n), repeat=d) for i in range(d)}
def pull(A, l, d, n, bend=lambda v: v): return sum(bend(sum(s * A[m] for m, s in way) - A[l]) for _, way in squares(*l, d, n))
def tick(b, A, d, n, s, bend=lambda v: v): return {l: 2 * A[l] - b[l] + s * pull(A, l, d, n, bend) for l in A}
def count(m, d, n): return {x: sum(m[x, i] - m[step(x, i, n, -1), i] for i in range(d)) for x in itertools.product(range(n), repeat=d)}
def square(A, x, i, j, n): return A[x, i] + A[step(x, i, n), j] - A[step(x, j, n), i] - A[x, j]
def kept(now, before, d, n, s): return 2 * sum((now[l] - before[l]) ** 2 for l in now) + s * sum(square(now, x, i, j, n) * square(before, x, i, j, n) for x in itertools.product(range(n), repeat=d) for i in range(d) for j in range(d))
def whole(): return F(random.randint(-9, 9))

# C. The count and the squares, over several ticks, in exact fractions; a bent pull as the one that should fail where it should.
ok_count = ok_kept = bent_count = True; bent_kept = False
for d, n, s in [(2, 3, F(2, 5)), (3, 3, F(1, 3)), (3, 2, F(1, 7)), (2, 1, F(1, 2))]:
    b, a = grid(d, n, whole), grid(d, n, whole); c0, k0 = count({l: a[l] - b[l] for l in a}, d, n), kept(a, b, d, n, s); bb, ba = b, a
    for _ in range(4):
        b, a = a, tick(b, a, d, n, s)
        ok_count &= count({l: a[l] - b[l] for l in a}, d, n) == c0; ok_kept &= kept(a, b, d, n, s) == k0
    for _ in range(2):
        bb, ba = ba, tick(bb, ba, d, n, s, lambda v: v ** 3)
        bent_count &= count({l: ba[l] - bb[l] for l in ba}, d, n) == c0; bent_kept |= kept(ba, bb, d, n, s) != k0
say("C1", ok_count and bent_count, "the count at every point is the same after every tick, on grids one, two and three points round, and with each leftover cubed as well")
say("C2", ok_kept and bent_kept, "the squares are kept after every tick, and with each leftover cubed they aren't")

# W. Each square's leftover ticks as a clock: toward the same square one step over.
ok = True
for d, n, s in [(2, 4, F(1, 3)), (3, 3, F(2, 7))]:
    b, a = grid(d, n, whole), grid(d, n, whole); c = tick(b, a, d, n, s)
    for x in itertools.product(range(n), repeat=d):
        for i in range(d):
            for j in range(d):
                f = square(a, x, i, j, n)
                ok &= square(c, x, i, j, n) == 2 * f - square(b, x, i, j, n) + s * sum(square(a, step(x, k, n, e), i, j, n) - f for k in range(d) for e in (1, -1))
say("W1", ok, "what is left over round every square goes on as it went, and is pulled toward the same square one step over, each way in each direction")

# M. Ripples, from the pull itself: lay a wave of one wave number on the links of the endless grid, and read what the pull makes of it.
class Wave:
    def __init__(self, k, i): self.k, self.i = k, i
    def __getitem__(self, l): return np.exp(1j * np.dot(self.k, l[0])) if l[1] == self.i else 0j


def pulled_back(k):
    """How hard each way of shaking is pulled back, for strength 1: minus the eigenvalues of the pull on waves of wave number k."""
    d = len(k); m = np.array([[pull(Wave(k, i), ((0,) * d, j), d, None) for i in range(d)] for j in range(d)]); assert abs(m - m.conj().T).max() < 1e-12
    return np.linalg.eigvalsh(-m)


ways = {d: [int((pulled_back(rng.uniform(.2, 1, d)) > 1e-9).sum()) for _ in range(5)] for d in (2, 3, 4)}
speed = max(abs(2 * math.asin(math.sqrt(.25 * pulled_back(q * np.array(u) / np.linalg.norm(u))[-1]) / 2) / q - .5) for q in (1e-3,) for u in ((1, 0, 0), (1, 1, 0), (1, 2, 3)))
say("M1", all(set(v) == {d - 1} for d, v in ways.items()) and speed < 1e-6, f"a ripple shakes in {ways[2][0]}, {ways[3][0]}, {ways[4][0]} ways in 2, 3, 4 directions, and the last way isn't pulled back. With strength a quarter, long ripples go at a half, its root, whichever way they run, within {speed:.0e}")
top = {(d, n): max(pulled_back(2 * math.pi * np.array(m) / n)[-1] for m in itertools.product(range(n), repeat=d)) for d in (2, 3) for n in (3, 4)}
say("M2", all(abs(v - d * {3: 3, 4: 4}[n]) < 1e-9 for (d, n), v in top.items()), "a ripple runs away once strength times its pull back is over 4. The sharpest is pulled back by 4 for each direction on a grid four round, as on an endless one, so the strength is at most a half in two directions and a third in three. Three round there is none so sharp, and it is 3 for each direction")

# K. The five demands, one rule at a time, on a sheet five points round. Each rule is written for any link, and each demand is tried on random readings.
d, n = 2, 5; P = list(itertools.product(range(n), repeat=d)); LINKS = [(x, i) for x in P for i in range(d)]; ZERO = (0, 0)
gap = lambda z, l: z[step(l[0], l[1], n)] - z[l[0]]
turn = lambda x: tuple(reversed(x)); minus = lambda x, a: tuple(-v % n if j == a else v for j, v in enumerate(x))
MOVES = [lambda l: ((step(step(l[0], 0, n, 2), 1, n), l[1]), 1), lambda l: ((turn(l[0]), 1 - l[1]), 1)] + [lambda l, a=a: ((step(minus(l[0], a), a, n, -1), a), -1) if l[1] == a else ((minus(l[0], a), l[1]), 1) for a in range(d)]


def demands(rule, m=None, tries=12):
    """Which of the five a rule (before, readings, link) breaks."""
    same = (lambda a, b: (a - b) % m == 0) if m else (lambda a, b: a == b); new = lambda: random.randint(-4, 4); broken = set()
    for _ in range(tries):
        A = {l: new() for l in LINKS}; b = new(); z = {x: new() for x in P}; l = random.choice(LINKS); u = rule(b, A, l); g = gap(z, l)
        if not same(rule(b + g, {k: A[k] + gap(z, k) for k in A}, l), u + g): broken.add("own zero")
        if not same(rule(b - g, A, l), u + g): broken.add("own motion")
        near = {l} | {k for _, way in squares(*l, d, n) for k, _ in way}
        if not same(rule(b, {k: A[k] if k in near else new() for k in A}, l), u): broken.add("near links")
        for move in MOVES:
            there, sign = move(l)
            B = {}
            for k in A: q, e = move(k); B[q] = e * A[k]
            if not same(rule(sign * b, B, there), sign * u): broken.add("no special direction")
        T = {(p, q): new() for p in [None] + LINKS for q in [None] + LINKS}; use = lambda w: rule(w[None], w, l); every = [None] + LINKS
        if not same(use({q: use({p: T[p, q] for p in every}) for q in every}), use({p: use({q: T[p, q] for q in every}) for p in every})): broken.add("a hidden order")
    return broken


lefts = lambda A, l: [sum(s * A[k] for k, s in way) - A[l] for _, way in squares(*l, d, n)]
go = lambda b, A, l: 2 * A[l] - b
def long_loops(A, l):                     # round two squares in a row, along the link
    x, i = l; j = 1 - i; y = step(x, i, n); r = 0
    for e in (1, -1):
        u = lambda p: A[p, j] if e == 1 else -A[step(p, j, n, -1), j]
        r += u(x) + A[step(x, j, n, e), i] + A[step(y, j, n, e), i] - u(step(y, i, n)) - A[y, i] - A[l]
        w = step(x, i, n, -1); r += u(w) + A[step(w, j, n, e), i] + A[step(x, j, n, e), i] - u(y) - A[w, i] - A[l]
    return r
ALONE = [("the tick, strength 2", lambda b, A, l: go(b, A, l) + 2 * sum(lefts(A, l)), set()),
         ("toward the links beside it, as clocks do", lambda b, A, l: go(b, A, l) + sum(A[step(l[0], 1 - l[1], n, e), l[1]] - A[l] for e in (1, -1)), {"own zero"}),
         ("forgets how it went", lambda b, A, l: A[l] + sum(lefts(A, l)), {"own motion"}),
         ("each leftover cubed", lambda b, A, l: go(b, A, l) + sum(v ** 3 for v in lefts(A, l)), {"a hidden order"}),
         ("longer loops too", lambda b, A, l: go(b, A, l) + long_loops(A, l), {"near links"}),
         ("one side only", lambda b, A, l: go(b, A, l) + lefts(A, l)[0], {"no special direction"}),
         ("a rest of 1", lambda b, A, l: go(b, A, l) + sum(lefts(A, l)) + 1, {"no special direction"})]
found = {name: demands(rule) for name, rule, _ in ALONE}
say("K1", all(found[name] == breaks for name, _, breaks in ALONE), "no one of the five is spare. What each rule breaks: " + "; ".join(f"{name}: {', '.join(sorted(v)) or 'nothing'}" for name, v in found.items()))
rest = demands(lambda b, A, l: go(b, A, l) + sum(lefts(A, l)) + 2, 4); bent = demands(lambda b, A, l: go(b, A, l) + 2 * lefts(A, l)[0] * lefts(A, l)[1], 4)
say("K2", not rest and not bent, "with four steps to the round, a rest of 2 breaks none of the five, and neither does twice the product of the two leftovers")
odd = [demands(lambda b, A, l, c=c: go(b, A, l) + sum(lefts(A, l)) + c, 3) for c in (1, 2)] + [demands(lambda b, A, l, c=c: go(b, A, l) + c * lefts(A, l)[0] * lefts(A, l)[1], 3) for c in (1, 2)]
say("K3", all(odd) and not demands(lambda b, A, l: go(b, A, l) + sum(lefts(A, l)), 3), "with three steps to the round, the tick breaks none, and every such rest and bent pull breaks one or more")

# L. Links alone: let clocks' hands, read against the same zeros, pull on the links, and the links on them.
def both(hb, h, b, A, n, s, w, c):
    gap = {l: h[step(l[0], l[1], n)] - h[l[0]] - A[l] for l in A}
    return ({x: 2 * h[x] - hb[x] + c * sum(gap[x, i] - gap[step(x, i, n, -1), i] for i in range(2)) for x in h}, {l: 2 * A[l] - b[l] + s * pull(A, l, 2, n) + w * gap[l] for l in A})
n, s, w, c = 3, F(1, 4), F(1, 10), F(1, 4); hands = lambda f: {x: f(x) for x in itertools.product(range(n), repeat=2)}
hb, h, b, A, z = hands(lambda x: whole()), hands(lambda x: whole()), grid(2, n, whole), grid(2, n, whole), hands(lambda x: whole())
gz = {(x, i): z[step(x, i, n)] - z[x] for x in z for i in range(2)}; moved = lambda p, q: {k: p[k] + q[k] for k in p}
H, L = both(hb, h, b, A, n, s, w, c); H2, L2 = both(moved(hb, z), moved(h, z), moved(b, gz), moved(A, gz), n, s, w, c)
hb = h = hands(lambda x: F(0)); b = A = {l: F(l[1] == 0) for l in A}; seen = []
for _ in range(20): (hb, h), (b, A) = (lambda r: ((h, r[0]), (A, r[1])))(both(hb, h, b, A, n, s, w, c)); seen.append(A[(0, 0), 0])
say("L1", H2 == moved(H, z) and L2 == moved(L, gz) and min(seen) < -F(9, 10) and all(v == 0 for v in h.values()), f"links alone is a condition by itself: with clocks' hands let in, and pulling on the links, new zeros still go unnoticed, and an even turn of 1 swings back, to {float(min(seen)):.2f} within twenty ticks. That is a weight")

pathlib.Path("results.json").write_text(json.dumps({"passed": sum(results.values()), "of": len(results), "results": results}, indent=1) + "\n")
print(f"{sum(results.values())} of {len(results)} pass")
pathlib.Path("checks_output.txt").write_text("\n".join(out) + f"\n{sum(results.values())} of {len(results)} pass\n")
raise SystemExit(0 if all(results.values()) else 1)
